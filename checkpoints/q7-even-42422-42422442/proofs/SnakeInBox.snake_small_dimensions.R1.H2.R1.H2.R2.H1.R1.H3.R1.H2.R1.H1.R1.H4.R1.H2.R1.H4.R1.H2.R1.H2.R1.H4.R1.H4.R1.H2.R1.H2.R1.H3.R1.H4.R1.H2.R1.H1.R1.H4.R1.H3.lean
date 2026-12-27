import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1
import Mathlib
namespace Q7.Orbit003356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit003356
namespace Cert003356
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert003356
namespace Q7.Orbit003356
open Cert003356
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s31343 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 747680004737122326) (lf 57349)) (node (lf 127004935774343) (lf 1135030262339436640) (lf 127004935774343) (lf 127004935774343)) (node (lf 47834057990151) (lf 7896071253637961613364) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638257833) (lf 1062940781927301158) (lf 15638257833) (lf 15638257833))) (node (node (lf 1188989884648439812) (lf 783715955963707422) (lf 8781713118765142343716) (lf 1188989884648439812)) (node (lf 131403384971431) (lf 9298122869240100470812) (lf 131403384971431) (lf 131403384971431)) (node (lf 100949364644900102929465414) (lf 1144019866924728384) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16577880243) (lf 1098992668690514000) (lf 16577880243) (lf 16577880243))) (node (node (lf 7748434236364146507923) (lf 810743601377476654) (lf 8560226106682844512324) (lf 7748434236364146507923)) (node (lf 93696104730989123407757334) (lf 1135001675372658732) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 794709) (lf 698140414741495816) (lf 794709) (lf 794709)) (node (lf 1139548161054703804) (lf 8707745983091911983112) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 85837127663780156267462668) (lf 954868679756505152) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8389107757) (lf 8265006130714777223212) (lf 8389107757) (lf 8389107757)) (node (lf 843877) (lf 698140415546802196) (lf 843877) (lf 843877)) (node (lf 3326245) (lf 9076536752677232869390) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1335435) (lf 3309943) (lf 8560117995003019984918) (lf 1335435)) (node (lf 128104447385737) (lf 954855490448949276) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874311) (lf 8265096207105371308084) (lf 57729796874311) (lf 57729796874311)) (node (lf 139104127639757) (lf 127551604064304) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9887797112474035109892) (lf 1008895937332641822) (lf 8781587019075087368230) (lf 9887797112474035109892)) (node (lf 3691405331) (lf 774706002158518302) (lf 3691405331) (lf 3691405331)) (node (lf 16309199059) (lf 117653516173384) (lf 16309199059) (lf 16309199059)) (node (lf 16443547829) (lf 1108015261108060268) (lf 16443547829) (lf 16443547829))) (node (node (lf 954862087519248530) (lf 954858789453594670) (lf 9076861042636729712710) (lf 954862087519248530)) (node (lf 9076653868811560468630) (lf 918834390816620598) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728715) (lf 1130531058946473992) (lf 1728715) (lf 1728715)) (node (lf 1040449) (lf 9003083039456151584776) (lf 1040449) (lf 1040449))) (node (node (lf 8191210140077751713934) (lf 112163272884296) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592287) (lf 8265105209906579554348) (lf 4362592287) (lf 4362592287)) (node (lf 1925283) (lf 1062934734143586324) (lf 1925283) (lf 1925283)) (node (lf 3244337) (lf 675621311187435540) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074084997) (lf 734173611149213724) (lf 747687701318516772) (lf 11074084997)) (node (lf 26941055131685) (lf 783712101901647900) (lf 26941055131685) (lf 26941055131685)) (node (lf 15772262603) (lf 1008906378532159542) (lf 15772262603) (lf 15772262603)) (node (lf 8523735087) (lf 1130531062167699512) (lf 8523735087) (lf 8523735087))) (node (node (lf 7527046286980775231620) (lf 105564391891008) (lf 936857579513495600) (lf 7527046286980775231620)) (node (lf 64324987297813) (lf 7822284265248361283614) (lf 64324987297813) (lf 64324987297813)) (node (lf 990909030104334484) (lf 9371900864724097204300) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577781975) (lf 675614714117668872) (lf 16577781975) (lf 16577781975))) (node (node (lf 118208171532423) (lf 98966985883700) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953526441) (lf 138549740404808) (lf 12953526441) (lf 12953526441)) (node (lf 8389369885) (lf 85221546786828) (lf 8389369885) (lf 8389369885)) (node (lf 3547567) (lf 882782497342357516) (lf 3547567) (lf 3547567))) (node (node (lf 1368227) (lf 963882476215304259) (lf 1368227) (lf 1368227)) (node (lf 17114325167) (lf 864786790799114286) (lf 17114325167) (lf 17114325167)) (node (lf 15638241477) (lf 1044920335768289302) (lf 15638241477) (lf 15638241477)) (node (lf 3522875) (lf 7674593213570546450452) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4764852231) (lf 918820090991370268) (lf 8560118002699601379364) (lf 4764852231)) (node (lf 1062952877763674252) (lf 9371810766343270563868) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 114912724033677) (lf 918839882200711232) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449944113) (lf 1130537660042870852) (lf 7449944113) (lf 7449944113))) (node (node (lf 1171593) (lf 819749701120606252) (lf 7305793459875714990136) (lf 1171593)) (node (lf 9002857885867424759972) (lf 1144001175227056158) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609976533143) (lf 9371909876321398472788) (lf 122609976533143) (lf 122609976533143)) (node (lf 135256306679992) (lf 828737101985349640) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 172041) (lf 918834384642531382) (lf 172041) (lf 172041)) (node (lf 1466539) (lf 6715398563727063498796) (lf 1466539) (lf 1466539)) (node (lf 8523604055) (lf 747682759824424974) (lf 8523604055) (lf 8523604055)) (node (lf 3391773) (lf 9076861010750892507148) (lf 3391773) (lf 3391773))) (node (node (lf 125905692565637) (lf 1008922871206674499) (lf 125905692565637) (lf 125905692565637)) (node (lf 1613893) (lf 963865983540903982) (lf 1613893) (lf 1613893)) (node (lf 7986798663) (lf 1062939682415673380) (lf 7986798663) (lf 7986798663)) (node (lf 3342663) (lf 7674737328758622568468) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548871) (lf 3309923) (lf 8781397859094644441110) (lf 548871)) (node (lf 8486322024707362447522) (lf 1144037459110920259) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 98531217821735768159698950) (lf 918833285130944564) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449976939) (lf 1130537658029604902) (lf 7449976939) (lf 7449976939))) (node (node (lf 1138699) (lf 819741998096760862) (lf 1044926379994775590) (lf 1138699)) (node (lf 1071961176664260774) (lf 9372080982320913285148) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100949364644899552838074382) (lf 9371900858127027437632) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13724936101522781667380) (lf 1130533264412213352) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 5704491029) (lf 864786796906020910) (lf 8707908145663846449220) (lf 5704491029)) (node (lf 135802102669463) (lf 95668786495534) (lf 135802102669463) (lf 135802102669463)) (node (lf 1007709) (lf 1130494775062216712) (lf 1007709) (lf 1007709)) (node (lf 2089087) (lf 7674737322161552801800) (lf 2089087) (lf 2089087))) (node (node (lf 8117414155484147122316) (lf 1008911876090232867) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559197) (lf 94563235069996) (lf 12953559197) (lf 12953559197)) (node (lf 106994141370981130044981282) (lf 747682760227078164) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260711) (lf 936826793187737614) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1089541) (lf 3219847) (lf 7674728322658879438870) (lf 1089541)) (node (lf 1044928033423917192) (lf 6420241642551826022428) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729259986953) (lf 9371909858729212428340) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104127590573) (lf 130852286480432) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 112710479093899) (lf 1144003926154002462) (lf 891813885987192880) (lf 112710479093899)) (node (lf 16308936883) (lf 7084333437505344225310) (lf 16308936883) (lf 16308936883)) (node (lf 8929188018558074372242) (lf 963886874261880904) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664330421) (lf 1108016360619688046) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1237015) (lf 1135002774548742190) (lf 9076861048134287851600) (lf 1237015)) (node (lf 4362543159) (lf 105564391145536) (lf 4362543159) (lf 4362543159)) (node (lf 1663131) (lf 1130534357481406472) (lf 1663131) (lf 1663131)) (node (lf 8389402689) (lf 666609713886167052) (lf 8389402689) (lf 8389402689))) (node (node (lf 1581215) (lf 116561319460936) (lf 1581215) (lf 1581215)) (node (lf 8523341879) (lf 9372080991117006307372) (lf 8523341879) (lf 8523341879)) (node (lf 1876069) (lf 747682760361295894) (lf 1876069) (lf 1876069)) (node (lf 3506485) (lf 9002686729286012026900) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221601413) (lf 774708756574732316) (lf 7674593222366639472676) (lf 13221601413)) (node (lf 59926672416781) (lf 7527082315773431414812) (lf 59926672416781) (lf 59926672416781)) (node (lf 1679437) (lf 8265060179407863906358) (lf 1679437) (lf 1679437)) (node (lf 140203773452463) (lf 1107986673805738040) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9961593097067773902854) (lf 11275624520) (lf 1098987168514752560) (lf 9961593097067773902854)) (node (lf 93091568007182266614972436) (lf 9371810767442782191646) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1098999269653250196) (lf 9371954907919625748556) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140204310421687) (lf 7674521149379438624776) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 963857191810515078) (lf 963869282075697204) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 516139) (lf 1135019267558703180) (lf 516139) (lf 516139)) (node (lf 14832804045) (lf 891797947766325260) (lf 14832804045) (lf 14832804045)) (node (lf 3293449) (lf 1062926485121531916) (lf 3293449) (lf 3293449))) (node (node (lf 29140078338053) (lf 1135019267223158860) (lf 29140078338053) (lf 29140078338053)) (node (lf 11806208975238779568176) (lf 8265006131814288850990) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906676901) (lf 1130534358420930582) (lf 15906676901) (lf 15906676901)) (node (lf 3440961) (lf 1044916484390125588) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9597689991) (lf 963859940924637212) (lf 8560172045895129923620) (lf 9597689991)) (node (lf 26941189349391) (lf 1134992876326420508) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707854109071898132676) (lf 1008911876090298432) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315726385) (lf 1044943975603830854) (lf 7315726385) (lf 7315726385))) (node (node (lf 14026907785) (lf 107213927022636) (lf 8781532985775163473976) (lf 14026907785)) (node (lf 9002857885867424645268) (lf 8265105202209998159902) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 999917328870719638) (lf 9371954913417183887446) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1040507) (lf 1044909887320358920) (lf 1040507) (lf 1040507))) (node (node (lf 1269787) (lf 1008906383028650038) (lf 1269787) (lf 1269787)) (node (lf 2056363) (lf 8264925065921484406828) (lf 2056363) (lf 2056363)) (node (lf 8523603999) (lf 1130504671069667342) (lf 8523603999) (lf 8523603999)) (node (lf 3522845) (lf 6051207674188580175886) (lf 3522845) (lf 3522845))) (node (node (lf 8412526037914533249156) (lf 1144030864524427348) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115941660810297348) (lf 8265105211006091182126) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577798375) (lf 91269867372582) (lf 16577798375) (lf 16577798375)) (node (lf 3359055) (lf 8560226080294565445652) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1204357) (lf 3309929) (lf 936831191234248726) (lf 1204357)) (node (lf 101716168335525) (lf 1144052856904466556) (lf 101716168335525) (lf 101716168335525)) (node (lf 126457193447558) (lf 1008905279020531764) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040943819) (lf 138001057775664) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476770955) (lf 89620801454110) (lf 7231952430489609371686) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 864783498035593246) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436465229) (lf 9298167925027583557696) (lf 5436465229) (lf 5436465229)) (node (lf 16443662549) (lf 1130537662458789992) (lf 16443662549) (lf 16443662549))) (node (node (lf 117108525670547) (lf 95668450951214) (lf 9076861041537218084932) (lf 117108525670547)) (node (lf 135802505322663) (lf 963865989043896366) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810643) (lf 1130504670667014152) (lf 1810643) (lf 1810643)) (node (lf 1148555360443678910) (lf 9002902895471056437256) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10551960982613777399830) (lf 1135012670153392192) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 16980091061) (lf 7822338316140471222316) (lf 16980091061) (lf 16980091061)) (node (lf 1876163) (lf 828747553519894548) (lf 1876163) (lf 1876163)) (node (lf 3391789) (lf 7674728318260832927758) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630585349) (lf 3539325) (lf 8560181045397803286550) (lf 4630585349)) (node (lf 3154485291) (lf 774704902646890524) (lf 3154485291) (lf 3154485291)) (node (lf 7047028805) (lf 864791188845625398) (lf 7047028805) (lf 7047028805)) (node (lf 1135037413930598572) (lf 135250333057072) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 13758472325) (lf 95668786282531) (lf 1098979471933243440) (lf 13758472325)) (node (lf 8929043885775664726162) (lf 810734799177547806) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5704818709) (lf 1135024762163740744) (lf 5704818709) (lf 5704818709)) (node (lf 13798732086116386390102) (lf 666607514862911496) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 3691241495) (lf 819754099167117364) (lf 9076897092324469669996) (lf 3691241495)) (node (lf 101717107974313) (lf 963875884648546368) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510321741) (lf 698136016963354636) (lf 6510321741) (lf 6510321741)) (node (lf 3195139) (lf 6125057699778824273932) (lf 3195139) (lf 3195139))) (node (node (lf 1843357) (lf 138549404860488) (lf 1843357) (lf 1843357)) (node (lf 12953575607) (lf 7896017207143898185774) (lf 12953575607) (lf 12953575607)) (node (lf 7047258149) (lf 137998776008726) (lf 7047258149) (lf 7047258149)) (node (lf 3506487) (lf 7231862348601457147924) (lf 3506487) (lf 3506487)))) (node (node (node (lf 7231862348606289805445) (lf 810737553593761820) (lf 891802890870849572) (lf 7231862348606289805445)) (node (lf 90673421238059478307651596) (lf 9371765730346996776988) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928820162573) (lf 7896161326730020814902) (lf 59928820162573) (lf 59928820162573)) (node (lf 139654017663150) (lf 936856485035114564) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 11745222795) (lf 117660831776854) (lf 1062977062656868400) (lf 11745222795)) (node (lf 103916265447589) (lf 1008893184392626206) (lf 103916265447589) (lf 103916265447589)) (node (lf 5839052823) (lf 1144030862041055310) (lf 5839052823) (lf 5839052823)) (node (lf 9372058511608756486326) (lf 7231862342004387381256) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 7896026205551422750854) (lf 1135006073083625524) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548467) (lf 963886879764824148) (lf 1548467) (lf 1548467)) (node (lf 14832738461) (lf 1062934733606715404) (lf 14832738461) (lf 14832738461)) (node (lf 3244301) (lf 7305793435686459179020) (lf 3244301) (lf 3244301))) (node (node (lf 88255274414894044026257412) (lf 117658683621454) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 565315) (lf 95662746697774) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 137999715532836) (lf 1892455) (lf 1892455)) (node (lf 3227973) (lf 7231952420594004721684) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10134610055) (lf 1134996726765027356) (lf 8707755005684329529380) (lf 10134610055)) (node (lf 61026184060943) (lf 9298077833243826683932) (lf 61026184060943) (lf 61026184060943)) (node (lf 8707854107422429315212) (lf 7896125303430559924288) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 860241) (lf 1130534361642156102) (lf 860241) (lf 860241))) (node (node (lf 1204243) (lf 107213927071788) (lf 8781541992974418231352) (lf 1204243)) (node (lf 65424767508503) (lf 9372080983420424912926) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798001593970114710) (lf 90170356359204) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2089211) (lf 7231952413996934955016) (lf 2089211) (lf 2089211))) (node (node (lf 1302683) (lf 1144014371850010678) (lf 1302683) (lf 1302683)) (node (lf 4362575925) (lf 9371756731943835041836) (lf 4362575925) (lf 4362575925)) (node (lf 14967038111) (lf 1130517865209397262) (lf 14967038111) (lf 14967038111)) (node (lf 3473695) (lf 6125057700878335901710) (lf 3473695) (lf 3473695))) (node (node (lf 10847144912193109418018) (lf 1008923970718318659) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1026937276964839618) (lf 9371954891426951331886) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16040911047) (lf 882796796832153638) (lf 16040911047) (lf 16040911047)) (node (lf 3375445) (lf 9076861015148939018260) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1204359) (lf 3277173) (lf 1098960780235505686) (lf 1204359)) (node (lf 128105521160359) (lf 8264852999531353325596) (lf 128105521160359) (lf 128105521160359)) (node (lf 4899528773) (lf 8265060178308352278580) (lf 4899528773) (lf 4899528773)) (node (lf 8389501005) (lf 138001997414448) (lf 8389501005) (lf 8389501005))) (node (node (lf 1155085) (lf 954852741804097566) (lf 8560172046994641551398) (lf 1155085)) (node (lf 4362477613) (lf 1134999475678314526) (lf 4362477613) (lf 4362477613)) (node (lf 15034097868) (lf 954875276826345544) (lf 15034097868) (lf 15034097868)) (node (lf 16980549861) (lf 1130534364192292972) (lf 16980549861) (lf 16980549861))) (node (node (lf 117110136348821) (lf 918829986596020270) (lf 8707908146763358076998) (lf 117110136348821)) (node (lf 9076653869361651925158) (lf 954862088324022324) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827027) (lf 1130512367248523272) (lf 1827027) (lf 1827027)) (node (lf 1040509) (lf 8781695088973470040072) (lf 1040509) (lf 1040509))) (node (node (lf 12819095703) (lf 1144019866924638272) (lf 12819095703) (lf 12819095703)) (node (lf 9298023808193998979228) (lf 1008900880974069804) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1892547) (lf 891797948303196180) (lf 1892547) (lf 1892547)) (node (lf 3506479) (lf 8560226076996030562318) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4630683653) (lf 3441023) (lf 8781695096670051434518) (lf 4630683653)) (node (lf 15772000427) (lf 9297933718055750565916) (lf 15772000427) (lf 15772000427)) (node (lf 5436416009) (lf 9298023804341949300790) (lf 5436416009) (lf 5436416009)) (node (lf 1135037413527748780) (lf 891813891691561016) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 95118293049477) (lf 107214464679988) (lf 1044942872669356080) (lf 95118293049477)) (node (lf 31339638464533) (lf 7527091324072197799966) (lf 31339638464533) (lf 31339638464533)) (node (lf 117112149942421) (lf 1144052852273938504) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880247) (lf 7674512142180183867400) (lf 16577880247) (lf 16577880247))) (node (node (lf 47830836371475) (lf 98960878886964) (lf 47830836371475) (lf 47830836371475)) (node (lf 12416639145) (lf 11274928200) (lf 12416639145) (lf 12416639145)) (node (lf 8389369941) (lf 738675560435449868) (lf 8389369941) (lf 8389369941)) (node (lf 3350935) (lf 7674584201973245181964) (lf 3350935) (lf 3350935))) (node (node (lf 303139) (lf 139646433034307) (lf 303139) (lf 303139)) (node (lf 12819292335) (lf 7084369475098456277038) (lf 12819292335) (lf 12819292335)) (node (lf 7852564517) (lf 882790749182656534) (lf 7852564517) (lf 7852564517)) (node (lf 3391803) (lf 8707601874500905631764) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2617319431) (lf 864776894858919964) (lf 1071946878650023972) (lf 2617319431)) (node (lf 130303739076749) (lf 7822284264148849655836) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947084) (lf 9371909859828724056118) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 909421) (lf 1062957274601717828) (lf 909421) (lf 909421))) (node (node (lf 783713206178758790) (lf 139649252352126) (lf 1071986461069115440) (lf 783713206178758790)) (node (lf 134702591025301) (lf 8265060166213724373022) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038389123694614) (lf 1135030259721961550) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16443580601) (lf 8781388844198808289288) (lf 16443580601) (lf 16443580601))) (node (node (lf 3825393673) (lf 864791194952532022) (lf 3825393673) (lf 3825393673)) (node (lf 1564851) (lf 1144031964371599446) (lf 1564851) (lf 1564851)) (node (lf 6510338127) (lf 1107970729880502284) (lf 6510338127) (lf 6510338127)) (node (lf 3244303) (lf 8560181039900245147660) (lf 3244303) (lf 3244303))) (node (node (lf 125906229469349) (lf 138546787237955) (lf 125906229469349) (lf 125906229469349)) (node (lf 1614019) (lf 1135002771931070510) (lf 1614019) (lf 1614019)) (node (lf 7047274535) (lf 1130512369127571492) (lf 7047274535) (lf 7047274535)) (node (lf 3211591) (lf 9076626827968315326484) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13355901063) (lf 92369916772382) (lf 8707800041680603316260) (lf 13355901063)) (node (lf 61026049777679) (lf 7896161312436369653788) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028331806735) (lf 954868679756595264) (lf 61028331806735) (lf 61028331806735)) (node (lf 7986913395) (lf 1130531063778312272) (lf 7986913395) (lf 7986913395))) (node (node (lf 12013707411) (lf 1008900880973979692) (lf 8560181070686570725444) (lf 12013707411)) (node (lf 93694038668630720082395158) (lf 94569274916908) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510272585) (lf 698134917183275016) (lf 6510272585) (lf 6510272585)) (node (lf 8389566573) (lf 8781478916191355863048) (lf 8389566573) (lf 8389566573))) (node (node (lf 10478020865789331144716) (lf 107215269199936) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4094074925) (lf 7527136367765052981292) (lf 4094074925) (lf 4094074925)) (node (lf 794705) (lf 1071941932995690510) (lf 794705) (lf 794705)) (node (lf 3195173) (lf 7305649321597894688782) (lf 3195173) (lf 3195173))) (node (node (lf 100617059377319) (lf 1135024766928781398) (lf 100617059377319) (lf 100617059377319)) (node (lf 8412670172895966150788) (lf 9371765743541136310324) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15503777959) (lf 936839992360697894) (lf 15503777959) (lf 15503777959)) (node (lf 3391835) (lf 7231862349700968775702) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 90117) (lf 3514795) (lf 6789149499130388987926) (lf 90117)) (node (lf 100617059360903) (lf 1135030259721961539) (lf 100617059360903) (lf 100617059360903)) (node (lf 98530627489893313900199942) (lf 8265006135112823734324) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638241449) (lf 1130533259983028262) (lf 15638241449) (lf 15638241449))) (node (node (lf 11342520455) (lf 810737553727979550) (lf 9076861023945032040484) (lf 11342520455)) (node (lf 131403384938639) (lf 9371909845535072895004) (lf 131403384938639) (lf 131403384938639)) (node (lf 100948774286038799349235726) (lf 7896161332227578953792) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9224480056519836713138) (lf 1130537660848177232) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1220629) (lf 810743594935025710) (lf 8707800059272789360708) (lf 1220629)) (node (lf 93696104730988573316399126) (lf 810743601713020974) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 696393) (lf 1130485978969063432) (lf 696393) (lf 696393)) (node (lf 1139548161054572732) (lf 8781532959386884407304) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10537312397) (lf 963875884313002048) (lf 10537312397) (lf 10537312397)) (node (lf 8389107741) (lf 9298023798844391161900) (lf 8389107741) (lf 8389107741)) (node (lf 942181) (lf 675621316220600340) (lf 942181) (lf 942181)) (node (lf 3162407) (lf 7674593210272011567118) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335443) (lf 3342711) (lf 8707691947592964833302) (lf 1335443)) (node (lf 128105521160329) (lf 1008898685977493532) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535120453641) (lf 9371900851529957670964) (lf 44535120453641) (lf 44535120453641)) (node (lf 139104127639725) (lf 138004279394352) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9887797121270128132100) (lf 1008893184392585246) (lf 8781713119864653971494) (lf 9887797121270128132100)) (node (lf 7717969971) (lf 7895981169550786134046) (lf 7717969971) (lf 7717969971)) (node (lf 14295916691) (lf 123151745400904) (lf 14295916691) (lf 14295916691)) (node (lf 16443416757) (lf 1108015258960576620) (lf 16443416757) (lf 16443416757))) (node (node (lf 954862087049461892) (lf 963865988708352046) (lf 8781695128555888640080) (lf 954862087049461892)) (node (lf 1515577) (lf 963870387090407478) (lf 1515577) (lf 1515577)) (node (lf 2056403) (lf 1062934733338279944) (lf 2056403) (lf 2056403)) (node (lf 8523620417) (lf 6051171644292049518604) (lf 8523620417) (lf 8523620417))) (node (node (lf 1302685) (lf 10939383880) (lf 1302685) (lf 1302685)) (node (lf 8523358271) (lf 9298122878036193493036) (lf 8523358271) (lf 8523358271)) (node (lf 1990851) (lf 1071941933398343700) (lf 1990851) (lf 1990851)) (node (lf 3375413) (lf 6789077440436839301140) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221568645) (lf 711654507528044572) (lf 6789149506826970382372) (lf 13221568645)) (node (lf 24741897609229) (lf 8264925057125391384604) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980235) (lf 1135007169977581622) (lf 13758980235) (lf 13758980235)) (node (lf 7449731119) (lf 1071957876786708536) (lf 7449731119) (lf 7449731119))) (node (node (lf 1171471) (lf 105564391104576) (lf 1044943972181000240) (lf 1171471)) (node (lf 93089501971846011145191444) (lf 7896071241543333707806) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1098999269653364884) (lf 8265105227498765598796) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577781943) (lf 6789077433839769534472) (lf 16577781943) (lf 16577781943))) (node (node (lf 118209782210711) (lf 98961281540148) (lf 118209782210711) (lf 118209782210711)) (node (lf 864792845495992488) (lf 139649252048968) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 15101305045) (lf 137998104920076) (lf 15101305045) (lf 15101305045)) (node (lf 3178761) (lf 891789696731316236) (lf 3178761) (lf 3178761))) (node (node (lf 1400995) (lf 963882483530252364) (lf 1400995) (lf 1400995)) (node (lf 17114325151) (lf 864786791201767470) (lf 17114325151) (lf 17114325151)) (node (lf 15638241445) (lf 1130531059885998102) (lf 15638241445) (lf 15638241445)) (node (lf 3350935) (lf 828743699055116308) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617434119) (lf 85767142006812) (lf 8707691955289546227748) (lf 2617434119)) (node (lf 1062952877763625100) (lf 918820090991411228) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130306155323533) (lf 105558351347776) (lf 130306155323533) (lf 130306155323533)) (node (lf 909361) (lf 1107993270875504708) (lf 909361) (lf 909361))) (node (node (lf 14026924169) (lf 864785697394393132) (lf 7674728341350577111096) (lf 14026924169)) (node (lf 9002857885867424759956) (lf 7896161313535881281566) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804653068439) (lf 9298167936022699835476) (lf 135804653068439) (lf 135804653068439)) (node (lf 16510681272) (lf 882780298319101960) (lf 16510681272) (lf 16510681272))) (node (node (lf 466965) (lf 100066497511478) (lf 466965) (lf 466965)) (node (lf 1466523) (lf 783720897994670124) (lf 1466523) (lf 1466523)) (node (lf 6376054815) (lf 85221681004558) (lf 6376054815) (lf 6376054815)) (node (lf 3440925) (lf 6051198666989325418510) (lf 3440925) (lf 3440925))) (node (node (lf 6641602578041397330052) (lf 1008922877850550356) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 46734412161093) (lf 1008901980485697582) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986798631) (lf 1130533259848810532) (lf 7986798631) (lf 7986798631)) (node (lf 3375437) (lf 8560181044298291658772) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342691) (lf 828744798566744086) (lf 77978150488493595035746308)) (node (lf 8486285992611741450374) (lf 1144037463741677664) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023044231) (lf 98961281581108) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040960235) (lf 1107976778201088038) (lf 16040960235) (lf 16040960235))) (node (node (lf 1006739467) (lf 864780749256523806) (lf 1062940778772693030) (lf 1006739467)) (node (lf 1071952929991475342) (lf 774711505488019486) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1712209) (lf 8265105220901695832128) (lf 1712209) (lf 1712209)) (node (lf 13724904574675183108148) (lf 1071984265065775208) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 5704687637) (lf 864786790463569966) (lf 8781695121958818873412) (lf 5704687637)) (node (lf 100617327796375) (lf 918829992770109486) (lf 100617327796375) (lf 100617327796375)) (node (lf 1007711) (lf 85221278351368) (lf 1007711) (lf 1007711)) (node (lf 8523800687) (lf 8560181037701221892104) (lf 8523800687) (lf 8523800687))) (node (node (lf 1302559) (lf 1008911880586788928) (lf 1302559) (lf 1302559)) (node (lf 16980123837) (lf 963864884029227052) (lf 16980123837) (lf 16980123837)) (node (lf 1892581) (lf 1130494775867523092) (lf 1892581) (lf 1892581)) (node (lf 3309863) (lf 1044913185855242254) (lf 3309863) (lf 3309863)))) (node (node (node (lf 872488965) (lf 3391869) (lf 8560172038198548529174) (lf 872488965)) (node (lf 1044936279962468488) (lf 6641602571436743295004) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 5436416069) (lf 9298167918430513791028) (lf 5436416069) (lf 5436416069)) (node (lf 130307497500845) (lf 138004682096688) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112711552835723) (lf 1144001175226966046) (lf 936849882931986480) (lf 112711552835723)) (node (lf 12282388627) (lf 783713201815928862) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 1008922871206674504) (lf 1744981) (lf 1744981)) (node (lf 9298262528114529304756) (lf 7231754255613330292744) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 2080563219) (lf 1135002771931029550) (lf 8781713156148537688168) (lf 2080563219)) (node (lf 4362543157) (lf 918839888374759488) (lf 4362543157) (lf 4362543157)) (node (lf 9224371956932425629850) (lf 1130537656016338952) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 794689) (lf 7231790286609372577804) (lf 794689) (lf 794689))) (node (node (lf 1843359) (lf 123156241842248) (lf 1843359) (lf 1843359)) (node (lf 4228243487) (lf 7084360467899201519662) (lf 4228243487) (lf 4228243487)) (node (lf 7315726437) (lf 82466593529878) (lf 7315726437) (lf 7315726437)) (node (lf 3359031) (lf 6125057704176870785044) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074183301) (lf 783715955829489692) (lf 8560036937906308562980) (lf 11074183301)) (node (lf 59926403915789) (lf 8264952078723155656732) (lf 59926403915789) (lf 59926403915789)) (node (lf 42336231399437) (lf 9371864823832450269238) (lf 42336231399437) (lf 42336231399437)) (node (lf 139654017663206) (lf 891820488761327684) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 9961593105863866925062) (lf 13087604808) (lf 1044949469739221040) (lf 9961593105863866925062)) (node (lf 93091568025198314593222676) (lf 918821190503039006) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1761367) (lf 9372081008709192351820) (lf 1761367) (lf 1761367)) (node (lf 140204310323415) (lf 8707538817509052563464) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 963870386419851410) (lf 1008905283517022260) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 417835) (lf 123156577386574) (lf 417835) (lf 417835)) (node (lf 16980353237) (lf 936833944040112140) (lf 16980353237) (lf 16980353237)) (node (lf 3326217) (lf 1071933684510490636) (lf 3326217) (lf 3326217))) (node (node (lf 10773132750418740527108) (lf 1135019264605519939) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12953575609) (lf 9298023799943902789678) (lf 12953575609) (lf 12953575609)) (node (lf 16443547845) (lf 1107970730551590934) (lf 16443547845) (lf 16443547845)) (node (lf 3547567) (lf 1062930883168043028) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134560903) (lf 963856087936163868) (lf 9076680879959936892964) (lf 10134560903)) (node (lf 34637904994343) (lf 1144000075715379228) (lf 34637904994343) (lf 34637904994343)) (node (lf 8117504253868195217548) (lf 1135012667535720512) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 893009) (lf 1130531063107223622) (lf 893009) (lf 893009))) (node (node (lf 1712269) (lf 918828892922937388) (lf 9002893914660080746552) (lf 1712269)) (node (lf 1499191) (lf 9298122870339612098590) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951382) (lf 9372081014206750490710) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1007731) (lf 1062924286098276360) (lf 1007731) (lf 1007731))) (node (node (lf 237595) (lf 1008906378532118582) (lf 237595) (lf 237595)) (node (lf 2056347) (lf 9297942734051098345516) (lf 2056347) (lf 2056347)) (node (lf 15101321431) (lf 882790748645785614) (lf 15101321431) (lf 15101321431)) (node (lf 3359007) (lf 6124994650483552600078) (lf 3359007) (lf 3359007))) (node (node (lf 8412526040113556504708) (lf 1144030862041055299) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115943859833552900) (lf 9298122879135705120814) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257863) (lf 137999849750566) (lf 15638257863) (lf 15638257863)) (node (lf 3408207) (lf 8781587009179482718228) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1335429) (lf 3342697) (lf 1044917583901753366) (lf 1335429)) (node (lf 92919941079177) (lf 7084261378811794538524) (lf 92919941079177) (lf 92919941079177)) (node (lf 1035945575395639430) (lf 1135006070465953844) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943787) (lf 107762541953072) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624254603) (lf 86866250981406) (lf 7674674288259443916838) (lf 13624254603)) (node (lf 35737416622125) (lf 92369580523550) (lf 35737416622125) (lf 35737416622125)) (node (lf 5436465225) (lf 9371954901322555981888) (lf 5436465225) (lf 5436465225)) (node (lf 16443662517) (lf 1108013062084804712) (lf 16443662517) (lf 16443662517))) (node (node (lf 117110136283283) (lf 95662344003630) (lf 8560226107782356140102) (lf 117110136283283)) (node (lf 135802505322647) (lf 1008901985317683246) (lf 135802505322647) (lf 135802505322647)) (node (lf 1810635) (lf 882790748243132424) (lf 1810635) (lf 1810635)) (node (lf 1148555360443547838) (lf 8560226073697495678984) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10551960982613777399822) (lf 1135012667535679552) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12684992669) (lf 8265060173910305767468) (lf 12684992669) (lf 12684992669)) (node (lf 1876131) (lf 828743703551475732) (lf 1876131) (lf 1876131)) (node (lf 3457325) (lf 8560172033800502018062) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1409392645) (lf 3359103) (lf 8707754997987748134934) (lf 1409392645)) (node (lf 3020251147) (lf 7527046286976412385308) (lf 3020251147) (lf 3020251147)) (node (lf 4899512329) (lf 7527136373262611120182) (lf 4899512329) (lf 4899512329)) (node (lf 1067481769849749676) (lf 138005219033136) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 11611119757) (lf 95668787241006) (lf 1107986671322202160) (lf 11611119757)) (node (lf 1482805) (lf 8264952079822667284510) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 1144031961552699464) (lf 64327135043605) (lf 64327135043605)) (node (lf 13798700558169410289718) (lf 6789068426640514777096) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 5838725143) (lf 864790095440904244) (lf 5838725143) (lf 5838725143)) (node (lf 12416639157) (lf 1008911880922333248) (lf 12416639157) (lf 12416639157)) (node (lf 8389402717) (lf 698139315498287116) (lf 8389402717) (lf 8389402717)) (node (lf 3219847) (lf 738667307924226060) (lf 3219847) (lf 3219847))) (node (node (lf 15101075613) (lf 138546787188803) (lf 15101075613) (lf 15101075613)) (node (lf 12953575599) (lf 8264952088618760306734) (lf 12953575599) (lf 12953575599)) (node (lf 7315693637) (lf 828747553654112278) (lf 7315693637) (lf 7315693637)) (node (lf 3178809) (lf 7305649324896429572116) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1105927) (lf 819744752848519196) (lf 936838887815643172) (lf 1105927)) (node (lf 90673421238059478307602444) (lf 864776895194464284) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928551661581) (lf 9371900852629469298742) (lf 59928551661581) (lf 59928551661581)) (node (lf 139654017630382) (lf 1130517868833275972) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 10671480967) (lf 123156577935456) (lf 1071984262045827120) (lf 10671480967)) (node (lf 103916265447573) (lf 1134993975838048286) (lf 103916265447573) (lf 103916265447573)) (node (lf 7986667543) (lf 1008923970718318670) (lf 7986667543) (lf 7986667543)) (node (lf 16577896681) (lf 7305649318299359805448) (lf 16577896681) (lf 16577896681))) (node (node (lf 1543675913) (lf 1135006070465912884) (lf 1543675913) (lf 1543675913)) (node (lf 1548459) (lf 1008922876038611028) (lf 1548459) (lf 1548459)) (node (lf 16980353181) (lf 1130533258238197772) (lf 16980353181) (lf 16980353181)) (node (lf 3293453) (lf 7674728317161321299980) (lf 3293453) (lf 3293453))) (node (node (lf 99517413531813) (lf 123156241842254) (lf 99517413531813) (lf 99517413531813)) (node (lf 581699) (lf 954858784151896110) (lf 581699) (lf 581699)) (node (lf 7449944167) (lf 828752501791981604) (lf 7449944167) (lf 7449944167)) (node (lf 3293509) (lf 8707691946493453205524) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11208351879) (lf 1134992876326379548) (lf 9002902910864219226148) (lf 11208351879)) (node (lf 25841409253391) (lf 9371864809538799108124) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707854109071898083468) (lf 8265060184905422045248) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 860209) (lf 1098987171132375110) (lf 860209) (lf 860209))) (node (node (lf 1543675923) (lf 954857689941966892) (lf 8560226100085774745656) (lf 1543675923)) (node (lf 30239992635415) (lf 783720904437121068) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510272597) (lf 107762542403652) (lf 6510272597) (lf 6510272597)) (node (lf 2056435) (lf 7305739390291907379208) (lf 2056435) (lf 2056435))) (node (node (lf 1269907) (lf 1144014369366499382) (lf 1269907) (lf 1269907)) (node (lf 4362575917) (lf 819749695013699628) (lf 4362575917) (lf 4362575917)) (node (lf 17114587295) (lf 1044920335231418382) (lf 17114587295) (lf 17114587295)) (node (lf 3490079) (lf 738668407435853838) (lf 3490079) (lf 3490079))) (node (node (lf 10847144907794593103878) (lf 1008923977362178134) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 954875284410613892) (lf 9372080992216517935150) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16040911015) (lf 1130511269750145062) (lf 16040911015) (lf 16040911015)) (node (lf 3391829) (lf 6125057705276382412822) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1335431) (lf 3211639) (lf 1107967979624464406) (lf 1335431)) (node (lf 128104447402121) (lf 783718704608559132) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259987013) (lf 9371864822732938641460) (lf 57729259987013) (lf 57729259987013)) (node (lf 8389500973) (lf 114359611818032) (lf 8389500973) (lf 8389500973))) (node (node (lf 24740957888523) (lf 954849988058832926) (lf 7674737338654227218470) (lf 24740957888523)) (node (lf 1369129474381430828) (lf 1144006674933071902) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1728595) (lf 963882476215304264) (lf 1728595) (lf 1728595)) (node (lf 16980549845) (lf 1099008061853302892) (lf 16980549845) (lf 16980549845))) (node (node (lf 117110136283269) (lf 918841538044854318) (lf 8781695123058330501190) (lf 117110136283269)) (node (lf 9076653869361651925142) (lf 1008905283852566580) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827019) (lf 936833943771676680) (lf 1827019) (lf 1827019)) (node (lf 8523849825) (lf 8781713103371979554824) (lf 8523849825) (lf 8523849825))) (node (node (lf 14966579351) (lf 1144021520621748288) (lf 14966579351) (lf 14966579351)) (node (lf 1564735) (lf 8265096202707324796972) (lf 1564735) (lf 1564735)) (node (lf 1892515) (lf 936833944576983060) (lf 1892515) (lf 1892515)) (node (lf 3522863) (lf 8781587005880947834894) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4630814725) (lf 3506559) (lf 8781713111068560949270) (lf 4630814725)) (node (lf 11745452171) (lf 9371720694350722990108) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874249) (lf 918834384642572342) (lf 57729796874249) (lf 57729796874249)) (node (lf 1957999) (lf 1130512370469748792) (lf 1957999) (lf 1957999))) (node (node (lf 112710479093893) (lf 100066832859171) (lf 1062957271447273520) (lf 112710479093893)) (node (lf 64325255864357) (lf 8264961087021922041886) (lf 64325255864357) (lf 64325255864357)) (node (lf 134705007206597) (lf 1008918473160114252) (lf 134705007206597) (lf 134705007206597)) (node (lf 17114783975) (lf 8559955857719852957704) (lf 17114783975) (lf 17114783975))) (node (node (lf 47832447049751) (lf 107214463893556) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115288703145) (lf 116559507521608) (lf 106115288703145) (lf 106115288703145)) (node (lf 6241820701) (lf 1130493675819008012) (lf 6241820701) (lf 6241820701)) (node (lf 3449251) (lf 9002749775282748817420) (lf 3449251) (lf 3449251))) (node (node (lf 319523) (lf 139651063988296) (lf 319523) (lf 319523)) (node (lf 12819292319) (lf 819750794525327406) (lf 12819292319) (lf 12819292319)) (node (lf 6778560549) (lf 891797948437413910) (lf 6778560549) (lf 6778560549)) (node (lf 3440955) (lf 9002749779680795328532) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4764803079) (lf 89620667236380) (lf 1098968476816900132) (lf 4764803079)) (node (lf 846771849111306380) (lf 7896071240443822080028) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130305886871749) (lf 9298167919530025418806) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449976881) (lf 1071964473856475204) (lf 7449976881) (lf 7449976881))) (node (node (lf 9597722761) (lf 783720904101576748) (lf 1099008059235991600) (lf 9597722761)) (node (lf 134702859460757) (lf 9371864810638310735902) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804116164807) (lf 1144037459110920270) (lf 135804116164807) (lf 135804116164807)) (node (lf 16510779624) (lf 7231871349203642138632) (lf 16510779624) (lf 16510779624))) (node (node (lf 188425) (lf 864791188510081078) (lf 188425) (lf 188425)) (node (lf 1564843) (lf 1135030262674980960) (lf 1564843) (lf 1564843)) (node (lf 8523620447) (lf 698139315632504846) (lf 8523620447) (lf 8523620447)) (node (lf 3424531) (lf 8560226075896518934540) (lf 3424531) (lf 3424531))) (node (node (lf 125905424130181) (lf 963886874261880899) (lf 125905424130181) (lf 125905424130181)) (node (lf 1630403) (lf 1144009971320029230) (lf 1630403) (lf 1630403)) (node (lf 7986864231) (lf 936838892849070116) (lf 7986864231) (lf 7986864231)) (node (lf 3227975) (lf 7305793440084505690132) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13356032135) (lf 107213659291678) (lf 8781587017975575740452) (lf 13356032135)) (node (lf 91276186993368266130636814) (lf 8265096193911231774748) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 43435743043599) (lf 963875879145553984) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577896691) (lf 1062963871671484496) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161191059) (lf 1008913530458210348) (lf 8707755023276515573828) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 954857690277511212) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 794711) (lf 698136016694919176) (lf 794711) (lf 794711)) (node (lf 114852565098911132447113276) (lf 7305793433487435923464) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10478164980977407000588) (lf 918839882200670272) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4094074909) (lf 864785691690139692) (lf 4094074909) (lf 4094074909)) (node (lf 15101321425) (lf 1130534357884059662) (lf 15101321425) (lf 15101321425)) (node (lf 3227941) (lf 7674584203072756809742) (lf 3227941) (lf 3227941))) (node (node (lf 96218610196615) (lf 1144031964036055126) (lf 96218610196615) (lf 96218610196615)) (node (lf 1630279) (lf 864790089333997620) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 1130517866820010022) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440987) (lf 7305649325995941199894) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 286725) (lf 3162467) (lf 7231871356900223533078) (lf 286725)) (node (lf 127005875364007) (lf 1135030264486920288) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217785703672605851654) (lf 9298023803242437673012) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108541542568) (lf 1071947981182058534) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 11342520453) (lf 810734798842003486) (lf 828753594659766310) (lf 11342520453)) (node (lf 131404458745999) (lf 9298167905236374257692) (lf 131404458745999) (lf 131404458745999)) (node (lf 100949364644900102929465358) (lf 8265096213702441074752) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2007157) (lf 1107999867945271376) (lf 2007157) (lf 2007157))) (node (node (lf 46731190509587) (lf 819750800632234030) (lf 8781587035567761784900) (lf 46731190509587)) (node (lf 101717107859607) (lf 819750800967778350) (lf 101717107859607) (lf 101717107859607)) (node (lf 794697) (lf 738675560167014408) (lf 794697) (lf 794697)) (node (lf 1139548160517701820) (lf 9002893888271801679880) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 12684861589) (lf 963875879145463872) (lf 12684861589) (lf 12684861589)) (node (lf 12953559221) (lf 9371810775139363586092) (lf 12953559221) (lf 12953559221)) (node (lf 843843) (lf 1130485979774369812) (lf 843843) (lf 843843)) (node (lf 3211559) (lf 828740400520232974) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597587) (lf 3449251) (lf 8781478923887937257494) (lf 1597587)) (node (lf 828755251310133384) (lf 1134999475544096796) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7047028807) (lf 8265105214304626065460) (lf 7047028807) (lf 7047028807)) (node (lf 130307900154029) (lf 129752774836272) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11610988683) (lf 1134996726899245086) (lf 9076861025044543668262) (lf 11610988683)) (node (lf 12282405043) (lf 8264916051025648255006) (lf 12282405043) (lf 12282405043)) (node (lf 16309215443) (lf 138546787237960) (lf 16309215443) (lf 16309215443)) (node (lf 139104664461525) (lf 1130538762238869612) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7822230220957683957892) (lf 1008901984982138926) (lf 9003056057440805912656) (lf 7822230220957683957892)) (node (lf 35737953558581) (lf 1008906383364194358) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728667) (lf 1130533257969762312) (lf 1728667) (lf 1728667)) (node (lf 1024097) (lf 5534689831825006821388) (lf 1024097) (lf 1024097))) (node (node (lf 12953313437) (lf 5235081283) (lf 12953313437) (lf 12953313437)) (node (lf 4228309039) (lf 9298167914032467279916) (lf 4228309039) (lf 4228309039)) (node (lf 1990819) (lf 1098963531162615828) (lf 1990819) (lf 1990819)) (node (lf 3391797) (lf 7231799298206673846292) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10000375941) (lf 92369916755996) (lf 7231871364596804927524) (lf 10000375941)) (node (lf 26941055082509) (lf 7084360458003596869660) (lf 26941055082509) (lf 26941055082509)) (node (lf 15772246155) (lf 1144014369366540342) (lf 15772246155) (lf 15772246155)) (node (lf 69826438094895) (lf 1130534360702631992) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 43433863667727) (lf 107215269986368) (lf 1062958370958917680) (lf 43433863667727)) (node (lf 93091568025198314593337380) (lf 8265006123018195828766) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098995421161226388) (lf 9298122895628379537484) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577650871) (lf 7231799291609604079624) (lf 16577650871) (lf 16577650871))) (node (node (lf 118209782145159) (lf 954862087988478004) (lf 118209782145159) (lf 118209782145159)) (node (lf 499755) (lf 954875282463555660) (lf 499755) (lf 499755)) (node (lf 15101305037) (lf 828747552983023628) (lf 15101305037) (lf 15101305037)) (node (lf 3211529) (lf 936825693676109836) (lf 3211529) (lf 3211529))) (node (node (lf 1466531) (lf 1008918473160097859) (lf 1466531) (lf 1466531)) (node (lf 1581121) (lf 7822284274044454305838) (lf 1581121) (lf 1581121)) (node (lf 16443613413) (lf 1062934734277804054) (lf 16443613413) (lf 16443613413)) (node (lf 3375425) (lf 882786895388868628) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4764917767) (lf 954852741669879836) (lf 7305793448880598712356) (lf 4764917767)) (node (lf 1433647) (lf 963856087936204828) (lf 1433647) (lf 1433647)) (node (lf 130306960629957) (lf 954868679756546112) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449747505) (lf 936857584546742342) (lf 7449747505) (lf 7449747505))) (node (node (lf 1712271) (lf 864785690951942188) (lf 8560172056890246201400) (lf 1712271)) (node (lf 9002839869819446395028) (lf 8265096195010743402526) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116066455) (lf 9371954912317672259668) (lf 135804116066455) (lf 135804116066455)) (node (lf 16376463544) (lf 891787497708060680) (lf 16376463544) (lf 16376463544))) (node (node (lf 466953) (lf 954863187500105782) (lf 466953) (lf 466953)) (node (lf 2056371) (lf 783720898397323308) (lf 2056371) (lf 2056371)) (node (lf 8523604047) (lf 137998239137806) (lf 8523604047) (lf 8523604047)) (node (lf 3473693) (lf 6789068429939049660430) (lf 3473693) (lf 3473693))) (node (node (lf 8412526040113757855906) (lf 1135023665269669972) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 97926090784102505085681668) (lf 8265096203806836424750) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6912794663) (lf 1071946881670430756) (lf 6912794663) (lf 6912794663)) (node (lf 3391821) (lf 8707754996888236507156) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1106053) (lf 3178857) (lf 882787994900496406) (lf 1106053)) (node (lf 8486322021408760414342) (lf 1144052854756982908) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 126458200121538) (lf 954862082686779444) (lf 126458200121538) (lf 126458200121538)) (node (lf 15906726091) (lf 1130538757541249062) (lf 15906726091) (lf 15906726091))) (node (node (lf 2885804043) (lf 864777994370547742) (lf 1098969576328527910) (lf 2885804043)) (node (lf 1071961176664260750) (lf 783718704742776862) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 44535523156041) (lf 9298122889031309770816) (lf 44535523156041) (lf 44535523156041)) (node (lf 13724936101521842143284) (lf 1130534363923857512) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 46732801187861) (lf 878307492130979886) (lf 9076843027138708570180) (lf 46732801187861)) (node (lf 135801968418983) (lf 95668786544686) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608356753915930) (lf 137997836484616) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 115457101795695841518534718) (lf 8707754990291166740488) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10551816850382935736334) (lf 1008911876090257472) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12685058221) (lf 1135001672419442732) (lf 12685058221) (lf 12685058221)) (node (lf 1925349) (lf 85222083657748) (lf 1925349) (lf 1925349)) (node (lf 3326247) (lf 1062927584633159694) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409359877) (lf 3416479) (lf 8781532967083465801750) (lf 1409359877)) (node (lf 1044936279962452104) (lf 6715389547731715719196) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57729796874309) (lf 9371954894725486215220) (lf 57729796874309) (lf 57729796874309)) (node (lf 139104127393965) (lf 134150821412912) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10537246853) (lf 94569275613228) (lf 1062950674377408560) (lf 10537246853)) (node (lf 16308953267) (lf 8264925058224903012382) (lf 16308953267) (lf 16308953267)) (node (lf 64327135158341) (lf 1144030862041055304) (lf 64327135158341) (lf 64327135158341)) (node (lf 2023543) (lf 7231763262812585050120) (lf 2023543) (lf 2023543))) (node (node (lf 3691175955) (lf 1135014320159031342) (lf 9076861061328427384936) (lf 3691175955)) (node (lf 1405158271937331252) (lf 105564391194688) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1810525) (lf 1107970729612066824) (lf 1810525) (lf 1810525)) (node (lf 3162371) (lf 6051207673089068548108) (lf 3162371) (lf 3162371))) (node (node (lf 15101075615) (lf 123151745351747) (lf 15101075615) (lf 15101075615)) (node (lf 8523341871) (lf 810743595270570030) (lf 8523341871) (lf 8523341871)) (node (lf 7852597349) (lf 85222217875478) (lf 7852597349) (lf 7852597349)) (node (lf 3408183) (lf 738671705970737172) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221666949) (lf 783712101566103580) (lf 828752495148138532) (lf 13221666949)) (node (lf 90673421238059478307651620) (lf 819740898920677404) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 59928820162629) (lf 1008906378532208694) (lf 59928820162629) (lf 59928820162629)) (node (lf 1144045712696983726) (lf 891820486613844036) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 9961593105864873598982) (lf 11275624526) (lf 1062963868517138480) (lf 9961593105864873598982)) (node (lf 101716973740197) (lf 86866653675550) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839151175) (lf 963886874261880910) (lf 5839151175) (lf 5839151175)) (node (lf 140204310323383) (lf 8781325793804024987656) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 963870385950048390) (lf 1008905279020490804) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 94905178124558540946620442) (lf 138549740404814) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 14832803997) (lf 1044920335097200652) (lf 14832803997) (lf 14832803997)) (node (lf 3178765) (lf 1098955282677366796) (lf 3178765) (lf 3178765))) (node (node (lf 10773348923200854310916) (lf 1144026466477916236) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953559225) (lf 9371810776238875213870) (lf 12953559225) (lf 12953559225)) (node (lf 16443547813) (lf 747687708499165220) (lf 16443547813) (lf 16443547813)) (node (lf 3178821) (lf 1071938082557001748) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208302727) (lf 1008895937198424092) (lf 7674737337554715590692) (lf 11208302727)) (node (lf 26941189316623) (lf 7822338307344378200092) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707800064226900869260) (lf 1144019866924679232) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 892977) (lf 1062958374113345606) (lf 892977) (lf 892977))) (node (node (lf 1712265) (lf 918841537910636588) (lf 7674737348549831868472) (lf 1712265)) (node (lf 31339772698647) (lf 9298167906335885885470) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108003719927611542) (lf 9372081019704308629600) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1007723) (lf 1071931485487235080) (lf 1007723) (lf 1007723))) (node (node (lf 253979) (lf 1135007172595253302) (lf 253979) (lf 253979)) (node (lf 9224227824150015983770) (lf 810742495758942252) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17114603743) (lf 891797947900542990) (lf 17114603743) (lf 17114603743)) (node (lf 3408159) (lf 675618012652552206) (lf 3408159) (lf 3408159))) (node (node (lf 1368103) (lf 1144030866671910996) (lf 1368103) (lf 1368103)) (node (lf 125908377247941) (lf 9371909855430677545006) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257831) (lf 828753601303609382) (lf 15638257831) (lf 15638257831)) (node (lf 3457359) (lf 8781695095570539806740) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1062931982679670806) (lf 1597573)) (node (lf 128104447402149) (lf 711654507863588892) (lf 128104447402149) (lf 128104447402149)) (node (lf 1035945575395639430) (lf 1144013269854912564) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9224444023324234301610) (lf 138001863180336) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624270987) (lf 918823944785068062) (lf 7305793449980110340134) (lf 13624270987)) (node (lf 3288719405) (lf 963862689837924382) (lf 3288719405) (lf 3288719405)) (node (lf 5436448841) (lf 9372081002112122585152) (lf 5436448841) (lf 5436448841)) (node (lf 139104664576213) (lf 1130538761970434152) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 99516339626117) (lf 107214061240366) (lf 8707800060372300988486) (lf 99516339626117)) (node (lf 135801968320663) (lf 1135002774884286510) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056413) (lf 1130511267736879112) (lf 2056413) (lf 2056413)) (node (lf 1148555359906676926) (lf 9002947931467330224136) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 86441664369572064459407374) (lf 1135014321366990912) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 16980091053) (lf 9298077842039919706156) (lf 16980091053) (lf 16980091053)) (node (lf 1925351) (lf 1130504671472320532) (lf 1925351) (lf 1925351)) (node (lf 3359023) (lf 7674737325460087685134) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2483134469) (lf 3383707) (lf 8560226081394077073430) (lf 2483134469)) (node (lf 11745468587) (lf 7895981168451274506268) (lf 11745468587) (lf 11745468587)) (node (lf 57729259970569) (lf 864791189248278582) (lf 57729259970569) (lf 57729259970569)) (node (lf 1135037413930401964) (lf 882806692436803640) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 13758603405) (lf 107214062026798) (lf 891820483057057840) (lf 13758603405)) (node (lf 64325255864371) (lf 7084369466302363254814) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762974726246480931749908) (lf 1135030259721961544) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114783987) (lf 7231790284410349322248) (lf 17114783987) (lf 17114783987))) (node (node (lf 5838921751) (lf 864790088998453300) (lf 5838921751) (lf 5838921751)) (node (lf 106115288719529) (lf 1135012670488936512) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510321693) (lf 666609718919331852) (lf 6510321693) (lf 6510321693)) (node (lf 3293443) (lf 6789140486433576091660) (lf 3293443) (lf 3293443))) (node (node (lf 1843393) (lf 138551552344136) (lf 1843393) (lf 1843393)) (node (lf 12953575583) (lf 9297969756748374245422) (lf 12953575583) (lf 12953575583)) (node (lf 7315693605) (lf 828744803063103510) (lf 7315693605) (lf 7315693605)) (node (lf 3277113) (lf 7674584206371291693076) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1006706695) (lf 819740898585133084) (lf 1044925280483147812) (lf 1006706695)) (node (lf 130303739125925) (lf 7527136358968959959068) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114947140) (lf 8265105215404137693238) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1144045712696983726) (lf 1044942876092203076) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 11745222791) (lf 123156577386563) (lf 1099005860212703280) (lf 11745222791)) (node (lf 101716973625493) (lf 1144001175227007006) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426781003847) (lf 1135024762163740750) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577896633) (lf 7674584199774221926408) (lf 16577896633) (lf 16577896633))) (node (node (lf 3825393685) (lf 1144013272338382900) (lf 3825393685) (lf 3825393685)) (node (lf 1548443) (lf 1008923975550238806) (lf 1548443) (lf 1548443)) (node (lf 1826911) (lf 1071941932861472780) (lf 1826911) (lf 1826911)) (node (lf 3162383) (lf 8560172032700990390284) (lf 3162383) (lf 3162383))) (node (node (lf 95119098552453) (lf 123151745400899) (lf 95119098552453) (lf 95119098552453)) (node (lf 614467) (lf 963865983540854830) (lf 614467) (lf 614467)) (node (lf 7986815079) (lf 882795697320525860) (lf 7986815079) (lf 7986815079)) (node (lf 3342661) (lf 8781478922788425629716) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13355835527) (lf 1144003926019784732) (lf 9076689887159191650340) (lf 13355835527)) (node (lf 61026049810471) (lf 1008892084881047580) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028331806791) (lf 9298077853035035983936) (lf 61028331806791) (lf 61028331806791)) (node (lf 7047094321) (lf 1107994370387132486) (lf 7047094321) (lf 7047094321))) (node (node (lf 82814444134824463330082835) (lf 963864889196724268) (lf 9076861034940148318264) (lf 82814444134824463330082835)) (node (lf 65424633258007) (lf 94569274867756) (lf 65424633258007) (lf 65424633258007)) (node (lf 5839167561) (lf 129752774959212) (lf 5839167561) (lf 5839167561)) (node (lf 2056427) (lf 7674674271766769500168) (lf 2056427) (lf 2056427))) (node (node (lf 1269899) (lf 105564055601216) (lf 1269899) (lf 1269899)) (node (lf 4362575901) (lf 8264961094718503436332) (lf 4362575901) (lf 4362575901)) (node (lf 1843297) (lf 1130531059349127182) (lf 1843297) (lf 1843297)) (node (lf 3522847) (lf 6789140487533087719438) (lf 3522847) (lf 3522847))) (node (node (lf 10847144912192639614982) (lf 1135024764781297750) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1026932878448541828) (lf 7527091336166825705524) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577781959) (lf 891803996086911014) (lf 16577781959) (lf 16577781959)) (node (lf 3424599) (lf 738672805482364950) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597575) (lf 3252619) (lf 7305739397988488773654) (lf 1597575)) (node (lf 101716168319113) (lf 810740302372831260) (lf 101716168319113) (lf 101716168319113)) (node (lf 40136939708425) (lf 1008905279020580916) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315497005) (lf 138002668585008) (lf 7315497005) (lf 7315497005))) (node (node (lf 24740957888517) (lf 963859941058854942) (lf 8560181054193896308774) (lf 24740957888517)) (node (lf 1466419) (lf 6420241643651337650206) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 1135019264605519944) (lf 5839167571) (lf 5839167571)) (node (lf 16980549813) (lf 1130537662727225452) (lf 16980549813) (lf 16980549813))) (node (node (lf 810733704834072708) (lf 95668451000366) (lf 8781713137456840015942) (lf 810733704834072708)) (node (lf 9076626847213796245654) (lf 1144013272673927220) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056415) (lf 1130517864806744072) (lf 2056415) (lf 2056415)) (node (lf 8523849793) (lf 9003074032256896827400) (lf 8523849793) (lf 8523849793))) (node (node (lf 12819095695) (lf 112155286896675) (lf 12819095695) (lf 12819095695)) (node (lf 4362592311) (lf 9298113870836938735660) (lf 4362592311) (lf 4362592311)) (node (lf 1990891) (lf 1044920335634071572) (lf 1990891) (lf 1990891)) (node (lf 3178801) (lf 9076861011850404134926) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9463472261) (lf 3539327) (lf 9076861016248450646038) (lf 9463472261)) (node (lf 15772016811) (lf 6715398554930970476572) (lf 15772016811) (lf 15772016811)) (node (lf 7047028745) (lf 100060793208886) (lf 7047028745) (lf 7047028745)) (node (lf 7449960527) (lf 936849887965347896) (lf 7449960527) (lf 7449960527))) (node (node (lf 112711552835717) (lf 100066833752118) (lf 1071964470836232240) (lf 112711552835717)) (node (lf 64325255864341) (lf 864777994706092062) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470204565) (lf 1144026463994495052) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783959) (lf 8781316786604770230280) (lf 17114783959) (lf 17114783959))) (node (node (lf 118208171532435) (lf 918833290969448500) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953526453) (lf 117659019165768) (lf 12953526453) (lf 12953526453)) (node (lf 8389369933) (lf 747682759690207244) (lf 8389369933) (lf 8389369933)) (node (lf 3482023) (lf 9076536751577721241612) (lf 3482023) (lf 3482023))) (node (node (lf 417827) (lf 954875282128011340) (lf 417827) (lf 417827)) (node (lf 17114325175) (lf 819750794927980590) (lf 17114325175) (lf 17114325175)) (node (lf 15906709733) (lf 936833944711200790) (lf 15906709733) (lf 15906709733)) (node (lf 3473723) (lf 6789149498030877360148) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1543626759) (lf 85766739353628) (lf 7305739405685070168100) (lf 1543626759)) (node (lf 1062952877763674276) (lf 8265006121918684200988) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130305886871693) (lf 9371954895824997842998) (lf 130305886871693) (lf 130305886871693)) (node (lf 909417) (lf 1130534361507938372) (lf 909417) (lf 909417))) (node (node (lf 1171597) (lf 878297596391964716) (lf 1108015258624950320) (lf 1171597)) (node (lf 134702322458773) (lf 963857187447881758) (lf 134702322458773) (lf 134702322458773)) (node (lf 118211661586583) (lf 8265105231896812109908) (lf 118211661586583) (lf 118211661586583)) (node (lf 135256306679992) (lf 7674593206973476683784) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 466967) (lf 100066497462326) (lf 466967) (lf 466967)) (node (lf 1564827) (lf 1144037461929738336) (lf 1564827) (lf 1564827)) (node (lf 6510338079) (lf 698140415144149006) (lf 6510338079) (lf 6510338079)) (node (lf 3424537) (lf 8707800028486463782924) (lf 3424537) (lf 3424537))) (node (node (lf 99517413499013) (lf 963886881576763476) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663171) (lf 7822338317239982850094) (lf 1663171) (lf 1663171)) (node (lf 7449927751) (lf 1130517866685792292) (lf 7449927751) (lf 7449927751)) (node (lf 3260743) (lf 7674728321559367811092) (lf 3260743) (lf 3260743)))) (node (node (node (lf 7305658333200028598407) (lf 774708756708950046) (lf 9002947946860493013028) (lf 7305658333200028598407)) (node (lf 91277957943850287122169894) (lf 9371900838335818137628) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 52232104501263) (lf 1008911876090347584) (lf 52232104501263) (lf 52232104501263)) (node (lf 16443662547) (lf 1071971070926241872) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013723795) (lf 1135001675037114412) (lf 8781541999571487998020) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 963864889532268588) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 712777) (lf 1130481580922486792) (lf 712777) (lf 712777)) (node (lf 139104664527037) (lf 7674728314962298044424) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10478164998020038606868) (lf 105558351306816) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8389107765) (lf 7822284272944942678060) (lf 8389107765) (lf 8389107765)) (node (lf 15101305041) (lf 1098963530759962638) (lf 15101305041) (lf 15101305041)) (node (lf 3260709) (lf 8560027918612425900046) (lf 3260709) (lf 3260709))) (node (node (lf 100616656707719) (lf 1144031961552699459) (lf 100616656707719) (lf 100616656707719)) (node (lf 47834058006599) (lf 7527136372163099492404) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908841) (lf 1044926383417786406) (lf 1908841) (lf 1908841)) (node (lf 3473755) (lf 7674584207470803320854) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 548869) (lf 3195235) (lf 7674593214670058078230) (lf 548869)) (node (lf 127005338427527) (lf 1144037461594194016) (lf 127005338427527) (lf 127005338427527)) (node (lf 98531217821732469624815622) (lf 9371810779537410097204) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925227) (lf 1130534359494672422) (lf 1925227) (lf 1925227))) (node (node (lf 92368171745412) (lf 819744752982736926) (lf 936839987327270950) (lf 92368171745412)) (node (lf 855780147877691534) (lf 9371954881531346681884) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100949364644900102929432590) (lf 9298113881832055013440) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727329169461) (lf 1062977065811017832) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3557007381) (lf 819750794189783086) (lf 9002947964452679057476) (lf 3557007381)) (node (lf 135802102669479) (lf 864786797241565230) (lf 135802102669479) (lf 135802102669479)) (node (lf 778333) (lf 747682759421771784) (lf 778333) (lf 778333)) (node (lf 9335178535360133824700) (lf 9076680864566774104072) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14832345237) (lf 963877535526600768) (lf 14832345237) (lf 14832345237)) (node (lf 12953559213) (lf 918828887084433452) (lf 12953559213) (lf 12953559213)) (node (lf 843811) (lf 738675560972320788) (lf 843811) (lf 843811)) (node (lf 3227943) (lf 882783596853985294) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 7305793441184017317910) (lf 7158066364012550996100)) (node (lf 1044936279962468516) (lf 1144006674798854172) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 4899528713) (lf 9298122882434240004148) (lf 4899528713) (lf 4899528713)) (node (lf 139104127590605) (lf 138004547862576) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13758472331) (lf 1134993975838007326) (lf 882806686598234160) (lf 13758472331)) (node (lf 12148170899) (lf 6715398556030482104350) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 139646433083464) (lf 14430134419) (lf 14430134419)) (node (lf 139104664461493) (lf 1099009161364930670) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 954862087519248516) (lf 1008901980485607470) (lf 9076843033735778336848) (lf 954862087519248516)) (node (lf 3825655861) (lf 1144014372185554998) (lf 3825655861) (lf 3825655861)) (node (lf 2056395) (lf 1071941932593037320) (lf 2056395) (lf 2056395)) (node (lf 1024065) (lf 6051198665889813790732) (lf 1024065) (lf 1024065))) (node (node (lf 15100797085) (lf 116559171977288) (lf 15100797085) (lf 15100797085)) (node (lf 4228309023) (lf 9371954890327439704108) (lf 4228309023) (lf 4228309023)) (node (lf 8929278100447367282850) (lf 738675561106538518) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424565) (lf 7674521155976508391444) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074117765) (lf 107213659275292) (lf 7305658340891777351716) (lf 11074117765)) (node (lf 59926672416805) (lf 810733699665920028) (lf 59926672416805) (lf 59926672416805)) (node (lf 1053954476615417994) (lf 7896125297933001785398) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 140203773485231) (lf 1098979474550980664) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 9961448981879698046982) (lf 11274879011) (lf 1071965570347876400) (lf 9961448981879698046982)) (node (lf 93091568025198314593337364) (lf 9298023791147809767454) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002017000365523092) (lf 9298167931624653324364) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204310421719) (lf 7305586267904576503816) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 819742003734659206) (lf 963869287243235380) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 516147) (lf 1008918477992099916) (lf 516147) (lf 516147)) (node (lf 16980386013) (lf 882790748511567884) (lf 16980386013) (lf 16980386013)) (node (lf 3227913) (lf 1044912086343614476) (lf 3227913) (lf 3227913))) (node (node (lf 1351717) (lf 1008918479804039244) (lf 1351717) (lf 1351717)) (node (lf 4362543153) (lf 7896071250339426730030) (lf 4362543153) (lf 4362543153)) (node (lf 15906676933) (lf 1071941933532561430) (lf 15906676933) (lf 15906676933)) (node (lf 3408193) (lf 936830091722620948) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4765048839) (lf 954848888547205148) (lf 7674728330355460833316) (lf 4765048839)) (node (lf 26941189349415) (lf 1008892084880998428) (lf 26941189349415) (lf 26941189349415)) (node (lf 130305886822541) (lf 963875879145504832) (lf 130305886822541) (lf 130305886822541)) (node (lf 893033) (lf 1130517868967493702) (lf 893033) (lf 893033))) (node (node (lf 1155209) (lf 94568939323436) (lf 8707746009480191049784) (lf 1155209)) (node (lf 9002857884217955877012) (lf 9371900839435329765406) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568553951430) (lf 9298167937122211463254) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1024123) (lf 936823494652854280) (lf 1024123) (lf 1024123))) (node (node (lf 1261038683465875464) (lf 963870386754863158) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1400987) (lf 7895990184446622285868) (lf 1400987) (lf 1400987)) (node (lf 6375989279) (lf 828747553117241358) (lf 6375989279) (lf 6375989279)) (node (lf 3490077) (lf 7674512145478718750734) (lf 3490077) (lf 3490077))) (node (node (lf 8412490009117514285188) (lf 1135023662652096579) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681079912863791333380) (lf 9298113871936450363438) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040927463) (lf 1107975678689460260) (lf 16040927463) (lf 16040927463)) (node (lf 3457357) (lf 8781541973183208931348) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1138821) (lf 3211625) (lf 891795194289455126) (lf 1138821)) (node (lf 8486322024707295297670) (lf 1144052852273938499) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117661100425350) (lf 963869282075738164) (lf 117661100425350) (lf 117661100425350)) (node (lf 15906726059) (lf 101165472088112) (lf 15906726059) (lf 15906726059))) (node (node (lf 9597722763) (lf 86866250719262) (lf 1107976775717486630) (lf 9597722763)) (node (lf 1071961176664227982) (lf 819747501761806366) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750412365) (lf 9371909865326282195008) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980549875) (lf 1099005862830047336) (lf 16980549875) (lf 16980549875))) (node (node (lf 99516339626131) (lf 95662343831587) (lf 8781713136357328388164) (lf 99516339626131)) (node (lf 135801968418967) (lf 954858789789138990) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827037) (lf 828747552714588168) (lf 1827037) (lf 1827037)) (node (lf 1148555360443678942) (lf 8781541966586139164680) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10551960965571011592206) (lf 1008913531800387648) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12685058205) (lf 1144008871808401452) (lf 12685058205) (lf 12685058205)) (node (lf 1990885) (lf 137998641790996) (lf 1990885) (lf 1990885)) (node (lf 3375405) (lf 7305793436785970806798) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2483101701) (lf 3506557) (lf 7674737329858134196246) (lf 2483101701)) (node (lf 1400875) (lf 7084324429206577840156) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 9372080995515052818484) (lf 44535120437257) (lf 44535120437257)) (node (lf 1135037413930598604) (lf 138005084799024) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 11610988677) (lf 107213927809068) (lf 1071957873766367280) (lf 11610988677)) (node (lf 16308920467) (lf 9371729702649489375262) (lf 16308920467) (lf 16308920467)) (node (lf 7852433477) (lf 1008923970718318664) (lf 7852433477) (lf 7852433477)) (node (lf 69826975031351) (lf 5534689829625983565832) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 2080563207) (lf 1144009973803499566) (lf 9076870070726705397868) (lf 2080563207)) (node (lf 106115288719541) (lf 954868685393788992) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510321749) (lf 1130538755527983112) (lf 6510321749) (lf 6510321749)) (node (lf 3187075) (lf 6789077436038792790028) (lf 3187075) (lf 3187075))) (node (node (lf 1581213) (lf 123158389325896) (lf 1581213) (lf 1581213)) (node (lf 8523341855) (lf 7822230230848925761582) (lf 8523341855) (lf 8523341855)) (node (lf 7047258181) (lf 82471626866710) (lf 7047258181) (lf 7047258181)) (node (lf 3424567) (lf 6789140490831622602772) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221798021) (lf 878297595318222876) (lf 882795691481890852) (lf 13221798021)) (node (lf 90673421184014633310388236) (lf 8264961085922410414108) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535388872717) (lf 1144014369366589494) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407344877742) (lf 1130512371275055172) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10671480971) (lf 116559508168788) (lf 1071971067906097200) (lf 10671480971)) (node (lf 101716973740181) (lf 963857187447832606) (lf 101716973740181) (lf 101716973740181)) (node (lf 7986667591) (lf 1135023662652096590) (lf 7986667591) (lf 7986667591)) (node (lf 140204310192311) (lf 738665108900970504) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 963870386419851398) (lf 1008913530995081268) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1564861) (lf 139649252048974) (lf 1564861) (lf 1564861)) (node (lf 16980353229) (lf 1130531059214909452) (lf 16980353229) (lf 16980353229)) (node (lf 3195149) (lf 8707691942095406694412) (lf 3195149) (lf 3195149))) (node (node (lf 10773348927598900822020) (lf 1144026463994478659) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 106115624304824) (lf 918829986596061230) (lf 106115624304824) (lf 106115624304824)) (node (lf 15369543845) (lf 90170355744804) (lf 15369543845) (lf 15369543845)) (node (lf 3195205) (lf 1098959680723877908) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355786375) (lf 1008892084880957468) (lf 8560181053094384680996) (lf 13355786375)) (node (lf 61026184060967) (lf 8265060165114212745244) (lf 61026184060967) (lf 61026184060967)) (node (lf 8707854109071898132620) (lf 7822338327135587500096) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315529777) (lf 1071965573368102982) (lf 7315529777) (lf 7315529777))) (node (node (lf 114358739894408) (lf 94568939372588) (lf 8707755016679445807160) (lf 114358739894408)) (node (lf 65424767508519) (lf 9371954882630858309662) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108007568553853078) (lf 85221547401228) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2072827) (lf 1098953083654111240) (lf 2072827) (lf 2072827))) (node (node (lf 1286299) (lf 1135007169977540662) (lf 1286299) (lf 1286299)) (node (lf 1548349) (lf 8264952087519248678956) (lf 1548349) (lf 1548349)) (node (lf 17114587351) (lf 936833944174329870) (lf 17114587351) (lf 17114587351)) (node (lf 3440927) (lf 8781325797102559870990) (lf 3440927) (lf 3440927))) (node (node (lf 10846928735012479320070) (lf 1008923975214694486) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 117111747289221) (lf 9298167915131978907694) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577847527) (lf 1130504672680280102) (lf 16577847527) (lf 16577847527)) (node (lf 3539279) (lf 9003074038853966594068) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 1071939182068629526) (lf 1138823)) (node (lf 101716168335497) (lf 7895918118056491204636) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535120453701) (lf 7822338320538517733428) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941613) (lf 108862053597232) (lf 1941613) (lf 1941613))) (node (node (lf 7453250302387237781643) (lf 918821190502998046) (lf 7674728331454972461094) (lf 7453250302387237781643)) (node (lf 4362477615) (lf 1008898686111711262) (lf 4362477615) (lf 4362477615)) (node (lf 15101206733) (lf 112155421147208) (lf 15101206733) (lf 15101206733)) (node (lf 139104664576181) (lf 1071986464089030764) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 117108525670533) (lf 918829992434565166) (lf 8781587036667273412678) (lf 117108525670533)) (node (lf 7010591510958326464662) (lf 1144009974139043886) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810587) (lf 891797947497889800) (lf 1810587) (lf 1810587)) (node (lf 9408965512754617893054) (lf 8707908112678497615880) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10671546511) (lf 1144019869408149568) (lf 10671546511) (lf 10671546511)) (node (lf 16980091037) (lf 963864884029276204) (lf 16980091037) (lf 16980091037)) (node (lf 1990887) (lf 882790749048438804) (lf 1990887) (lf 1990887)) (node (lf 3457327) (lf 8560181040999756775438) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4630618117) (lf 3408255) (lf 8707908120375079010326) (lf 4630618117)) (node (lf 11611234443) (lf 8264916049926136627228) (lf 11611234443) (lf 11611234443)) (node (lf 7047094345) (lf 8265006136212335362102) (lf 7047094345) (lf 7047094345)) (node (lf 9298226494919463764140) (lf 1130511270958104632) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 13758734477) (lf 98967322124340) (lf 936856480001851440) (lf 13758734477)) (node (lf 64324987412517) (lf 819741998432305182) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704470319301) (lf 1144037459110920264) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880279) (lf 7305577260705321746440) (lf 16577880279) (lf 16577880279))) (node (node (lf 30238650327059) (lf 98966985834548) (lf 30238650327059) (lf 30238650327059)) (node (lf 12953526455) (lf 1144019869743693888) (lf 12953526455) (lf 12953526455)) (node (lf 6241820749) (lf 698140415009931276) (lf 6241820749) (lf 6241820749)) (node (lf 3326211) (lf 7305649320498383061004) (lf 3326211) (lf 3326211))) (node (node (lf 123158188507292) (lf 139648916504648) (lf 123158188507292) (lf 123158188507292)) (node (lf 17114341567) (lf 9371756733043346669614) (lf 17114341567) (lf 17114341567)) (node (lf 7852564549) (lf 1130504671606538262) (lf 7852564549) (lf 7852564549)) (node (lf 3359035) (lf 8560027921910960783380) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1543577607) (lf 864780749122306076) (lf 1062939679261065252) (lf 1543577607)) (node (lf 130304812884133) (lf 864776895597117468) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344237589254090412032012) (lf 9298122883533751631926) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449976937) (lf 1130531062973005892) (lf 7449976937) (lf 7449976937))) (node (node (lf 11745353871) (lf 138549740724348) (lf 1108013059601662000) (lf 11745353871)) (node (lf 134702591025317) (lf 7896125284738862252062) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426780905495) (lf 1144031961552699470) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577798329) (lf 8707601867903835865096) (lf 16577798329) (lf 16577798329))) (node (node (lf 188437) (lf 1144013269854871604) (lf 188437) (lf 188437)) (node (lf 2056381) (lf 1135024765116842070) (lf 2056381) (lf 2056381)) (node (lf 6510338135) (lf 1130537656284774412) (lf 6510338135) (lf 6510338135)) (node (lf 3211535) (lf 7674737324360576057356) (lf 3211535) (lf 3211535))) (node (node (lf 125905692598437) (lf 123158389325902) (lf 125905692598437) (lf 125905692598437)) (node (lf 680003) (lf 1008901980485648430) (lf 680003) (lf 680003)) (node (lf 7047274567) (lf 891802896575283236) (lf 7047274567) (lf 7047274567)) (node (lf 3162439) (lf 9002839851673342902292) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11208417415) (lf 1144000075715338268) (lf 8560226089090658467876) (lf 11208417415)) (node (lf 34637770711055) (lf 1134992876326469660) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535523106831) (lf 9371864829330008408128) (lf 44535523106831) (lf 44535523106831)) (node (lf 663601) (lf 1044949473161969744) (lf 663601) (lf 663601))) (node (node (lf 10134659219) (lf 1008900885470511148) (lf 7674737355146901635140) (lf 10134659219)) (node (lf 65424633159703) (lf 918828893258481708) (lf 65424633159703) (lf 65424633159703)) (node (lf 712789) (lf 130852286586990) (lf 712789) (lf 712789)) (node (lf 2072701) (lf 8707691939896383438856) (lf 2072701) (lf 2072701))) (node (node (lf 1286173) (lf 105557948653632) (lf 1286173) (lf 1286173)) (node (lf 8389140541) (lf 864785691287486508) (lf 8389140541) (lf 8389140541)) (node (lf 794717) (lf 1062934733740933134) (lf 794717) (lf 794717)) (node (lf 3178789) (lf 7231862345302922264590) (lf 3178789) (lf 3178789))) (node (node (lf 88859811120685952352403462) (lf 1135024762163740739) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1026937276495052932) (lf 8264961099116549947444) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577781927) (lf 1130512369261789222) (lf 16577781927) (lf 16577781927)) (node (lf 3359067) (lf 6789140491931134230550) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204363) (lf 3277175) (lf 7674674279463350894614) (lf 1204363)) (node (lf 128105521160357) (lf 92369446305820) (lf 128105521160357) (lf 128105521160357)) (node (lf 5436416071) (lf 7896161325630509187124) (lf 5436416071) (lf 5436416071)) (node (lf 68726792233005) (lf 127553751547952) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 42334217805837) (lf 963857187447791646) (lf 8560226090190170095654) (lf 42334217805837)) (node (lf 3691421747) (lf 7084324430306089467934) (lf 3691421747) (lf 3691421747)) (node (lf 14430150867) (lf 1144026463994478664) (lf 14430150867) (lf 14430150867)) (node (lf 16443547861) (lf 1108015258624950299) (lf 16443547861) (lf 16443547861))) (node (node (lf 954848892909928580) (lf 107214061289518) (lf 9003074066341757288518) (lf 954848892909928580)) (node (lf 9076653869361651826838) (lf 864791195288076342) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826971) (lf 1044920334828765192) (lf 1826971) (lf 1826971)) (node (lf 1040481) (lf 9076861008551869251592) (lf 1040481) (lf 1040481))) (node (node (lf 105014031999119) (lf 112155286896707) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362592303) (lf 9371900847131911159852) (lf 4362592303) (lf 4362592303)) (node (lf 1925315) (lf 1130531059751780372) (lf 1925315) (lf 1925315)) (node (lf 3211569) (lf 6124994653782087483412) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10000343173) (lf 10939334723) (lf 9003083047152732979222) (lf 10000343173)) (node (lf 1417261) (lf 7084333436405832597532) (lf 1417261) (lf 1417261)) (node (lf 5302231115) (lf 963870381587365942) (lf 5302231115) (lf 5302231115)) (node (lf 8523735119) (lf 1044936279022436408) (lf 8523735119) (lf 8523735119))) (node (node (lf 112711552966797) (lf 107214598897718) (lf 1098986069003108400) (lf 112711552966797)) (node (lf 33538661720085) (lf 864777995108745246) (lf 33538661720085) (lf 33538661720085)) (node (lf 1098999269653364932) (lf 8265096220299510841420) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17114783927) (lf 9002677715489687502856) (lf 17114783927) (lf 17114783927))) (node (node (lf 118209782145171) (lf 918833285130903604) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416622761) (lf 123156577386568) (lf 12416622761) (lf 12416622761)) (node (lf 6241755165) (lf 1130494775330652172) (lf 6241755165) (lf 6241755165)) (node (lf 3514795) (lf 828739301008605196) (lf 3514795) (lf 3514795))) (node (node (lf 1351843) (lf 954875276826345539) (lf 1351843) (lf 1351843)) (node (lf 12819226783) (lf 8264961095818015064110) (lf 12819226783) (lf 12819226783)) (node (lf 16443580645) (lf 1130517865746268182) (lf 16443580645) (lf 16443580645)) (node (lf 3506491) (lf 7231871355800711905300) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2617368583) (lf 107212853280796) (lf 7674674287159932289060) (lf 2617368583)) (node (lf 1062944631225090188) (lf 9298023790048298139676) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306155323589) (lf 9372080996614564446262) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449944145) (lf 1098986071620747332) (lf 7449944145) (lf 7449944145))) (node (node (lf 14026924173) (lf 810742501865848876) (lf 1099009158747635760) (lf 14026924173)) (node (lf 6936804533563976614036) (lf 1008893184392675358) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804653068487) (lf 9298122900026426048596) (lf 135804653068487) (lf 135804653068487)) (node (lf 16510779576) (lf 8707610875103090622472) (lf 16510779576) (lf 16510779576))) (node (node (lf 3825377289) (lf 918834390481076278) (lf 3825377289) (lf 3825377289)) (node (lf 2056383) (lf 1144052855092527228) (lf 2056383) (lf 2056383)) (node (lf 6376054863) (lf 738675560569667598) (lf 6376054863) (lf 6376054863)) (node (lf 3375389) (lf 8781713105571002810380) (lf 3375389) (lf 3375389))) (node (node (lf 125906229502117) (lf 1008922875703066708) (lf 125906229502117) (lf 125906229502117)) (node (lf 1728707) (lf 8265060175009817395246) (lf 1728707) (lf 1728707)) (node (lf 7449927719) (lf 1044925283906158628) (lf 7449927719) (lf 7449927719)) (node (lf 3293511) (lf 8560172037099036901396) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1122313) (lf 878296495940796446) (lf 9076734923155465437220) (lf 1122313)) (node (lf 91277957943850287122169870) (lf 8265105201110486532124) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 61028197523471) (lf 1135012667535769664) (lf 61028197523471) (lf 61028197523471)) (node (lf 16577880275) (lf 1130534362313244752) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161207443) (lf 1144008874291871788) (lf 9002902928456405270596) (lf 14161207443)) (node (lf 93696104703966975552176150) (lf 1008900885806055468) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510256201) (lf 698139315229851656) (lf 6510256201) (lf 6510256201)) (node (lf 1139548161054703836) (lf 8560172030501967134728) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10478164998020038606860) (lf 954868685058244672) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4094009373) (lf 7896071249239915102252) (lf 4094009373) (lf 4094009373)) (node (lf 123709958095056) (lf 1130538755930636302) (lf 123709958095056) (lf 123709958095056)) (node (lf 3309861) (lf 9002749776382260445198) (lf 3309861) (lf 3309861))) (node (node (lf 127005875314855) (lf 1144031966183538774) (lf 127005875314855) (lf 127005875314855)) (node (lf 56630687948871) (lf 7822284277342989189172) (lf 56630687948871) (lf 56630687948871)) (node (lf 1621353597059760200) (lf 1130531060959739942) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3539291) (lf 8560027923010472411158) (lf 3539291) (lf 3539291)))))))
set_option maxRecDepth 524288 in
private def p31343 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf6493a52698fbe49a4359527fa48616ac905419b8a86066c2bf520b8376482a93ec5990b36009a93dc3d305ee0b3c93cd2530b5716ac3ef527787b616f493ac04908ce0fd226dc4db0a5549ce0cb814aa4e3192c937c6b50b4d0c4602d9242861b0c34188836ca4db02040b2815b02c200a4919905f1ffa3ed40c182d90c7149ae3e18822a4d32004410420d83820832933c26d20a5482e2f1920aa4cb182c3195263860e0832930c3d100620fa292fc60b0c9d49762f3864ea4b70f1c14d5247a0ee467492352598ec21db292bc03109dd49560dd85e305ee07d2923d24720ed494e0dd85e503e947062f691c0a49f0f642e083f6a49709b40f95247a48e492c82486d7249d494613280d8a49f41b42f281bb00b641fc92187df0fae2004413878b0e8607d404082eb05ee0584014803124663ff47da9067030603dc8bf91dd029a066c25c84e6a49b1f7c2d581f2a49717b492391c12493056c7fe524782ca417a922c183008a4772921c3d30bc2133c20352418cf21aca91fd16b0fb116ae400878a88d3146c23440078b5617fa002c5ef0da2167432a400180ee412403c906d0bca01c47bd800300020014003826d245607cc0c5878d0f861f8420384cb099e052c184907ea47b09bc0f944ef87a216dc25783e889db13b428c84eea47701ec8c25239893e13aa91bc67b0b96169a91ac4b107d120161ec8804a44b0bdc9125233805e00ac79c42cf8bc2135c2034091808a007c04882cf06d948c60cd9214a45f20043a4431f80d6021a18ec31d06b20c7a912c1bb24491ac6410878b0376160c35881f30e1248b61328650a45706ec13681f3018e20763c38759903a1d62914c011001a051a913c00d029148962ec806303e910361ed840c903701d420842e98d7a1afc0a542e585d20d4417247ed80f61fb2403c5890d62201c414881a829f145428783bd0e25052e0a780190295488e35f84ba8c7303dc08e46358c72163431a4793902e1e4a910c5d70bfd487e118827ea43b173c0f5521b862a0c2411352198c16193290bc3b9062d485607b8148a4271f0c409483d8b8e458a0e6c1b9006a092c0e6420f838217dc10747c1907a0d343e587c090730bf441c87af904a1eba908c4a10d05483e08e84c2859f0b3c08e520d838608dc01351f580b647d2905c2ef03e9482600d85a6a40f1794202c3d3080948161e98067080d480e3be8819902a2062900c35506ce096a8ffc04d023d47f60e085f30b4d47ee3298742a3f302043bcc77910521d123d0c81d0f4147de329880c8f3b209c3ce51f587a610148f9c0810fae209c3a151f18876108468c51ef87b2010c1fb467f8b4e1bcc33f852a87cf0f441f351ed904e1f5a8f5c5170a5211aa8f4c1b90399479e143864ea3c71bcc8f151e587a216bc21683e6a3c719f429551e18b5e10c42ff51df8d521c0a8eec0f7023d1c562b983c30e291b3e378856f0d9e1c4a8edc16d074e04c40c851d982da0eac06281928d4b1bc435a87128d2b1a9434a85a68e0b1bc41db856d0e2617bc1c585470e0a182c09351d78ada474a8eac6ef0a961a6c38351d38de20edc38a51d1a3a2324c38c8c90a3a31c843938ceca39f153c38241278dde1c0c382867b0b8a169a090c1210022049a8e6c1bf0082173416b821d03d11cce00587330e61472e3088446a38f01e48e351c98de21ad438985190d051d76412875ca38f0f6c27285f5082947162e083f0a387170c10a8604a38307041828219041946fe2d881cc89770ef438844b7896e12ec29551bd8bda08328ddc5f70dc5466635985830bfd00260048001233146e6156836ca36f152423746e18d461b82209c3db0bd6104a8dac2a5063146ce02684bd024546c600f8148a35f209c40651ad81ee053238bc6f10e2d1ed640a87b4a3570f640df804f004d46a624f852aa34f08d412d51a59af635e429551a38b9e013c1fa47d390021f4a8d0c5f10829467e4148778a33b17ac8cb519b81f20db23c0c04b05ba048a39cc7390f01025e0ba8096a33316bc2ff916507d1103e1ed840ea32f0f6c20851958bf20a228c2c3db2309464e2ae8567173146461d983ce8907120c8c7c73d0ee146362e48632a3171bc438a51898c16192a8c3c725158d46162fc8410a30717dc10651818382083a8bfc0f7028d45f608b8111004d45ee11a828ca2f31524260517787b610528bac3db22e717e420a5171838217e4107516f8fa21d4640e87508fd320d43f4516d8dde1c128b5c8290f9d1fb62fc820c8e7b1cf43f64791905a1e4239dc73b0fe945a63e988010efd459e3d388250ec51c463788710a2cb1f3c414880ea2c7182c31851618bde192a315c2350c56075c12e515f8b2e1674325515d8b161634325429186420d84148515b838607141b65159846a09828abc4430a55455637783950c5a1c1a89ec39d2279454e3e38761905a1d828a8c1d3071a096a8a7c2c7229b1f1c3d2c82d0f49452e1ee83df0a5545261ed85f1228f01e420851458c3609428a1c2a5228308d41c6836ca27f05ac2a0817ca27b0a7c17e48058b960fda3cdc7770ca7209c3c146518ca2165432947418e821e6a397c72f100a16223cbc8170f2d1e5641a8794a27703dc0135139893e130a415c82d105544de3e2876b906a1daa3b9c8030ee520ce41a8832a26b0d4418c5133871a097239fc73f0ecd) (ReplayFast.packedGroup 6 0x7a60df81e883cb06fc0f241e7837e079a1f9c3d907e50fe61ec83f88c2b1bd430a47038dde1c0a380c6ef0e011bfe37786fe8563071415844a987be12a20f1c1bf03c506860b881a08e0f1bbc38343f587b20fd21f8c3d907e12cee03b8b3aa0fb01dc8e046cf877a1b3a38ac6f10e2941ee03d9170a0f30f648d1506d8a9e4552833c06100ce3dc282fc46107e937761b0835b0631376e24f84e684c710c46ee41f58bb206ec6ed81f484bf097c1a98262a0a701bc8cb48138072204a824c06f1ffb17c48cb4fb58c1618ba189c3130332051a7bdc5d71ef646bc91047d78b8e49d23c1c1bb0bae0f4c910880d104e1e0c3eb929503e9200e1dc91428ecf1d9c1a688030f7d3b5607b8ed48f1b1f0c3c64f7b83760f4c3c187d703ea101c17584cb02993b5618a814c9bbb00e48f0916510250006000867320a5376e8fb85fe9677070418a9182860f070418385f70411208e0e090788fe720b43f9481387a216bc91a47fba2a60f223aac3d325311ac68f1852b01fe12a2048c09120a50fa61e883e8882b06ec0fa42d383761764940419b837649ac13c924c81233b54000843d0336132c20a906d251a02443fd82d3209217640ad8ffd00f2139483f86b102c23ed43a482eb22fe062c0cb8f7b2456000c04047498bb206ec0fa878d0f86204c41191988d6300042ec874b0e921f0c40088130bfe1984358907a85a71fb49244091a51a3b540cd84cb082a41b41ed8001087a17f46ee8ddb0452070403d815b1ffa1394182907f22e2175413281611f6a03dc8bf818b0332065c7bd80550eaa02040149233004e060c04882d30c711d56000874b0e861f0c41388130eaa47840639067011201340134415800210f41e985d700b6101c3ef87d71002209c4088743228e49b483e419b80023b5421e819b20be2cec3fd815b1ffa1fb482485d9082a1e343e1881302c23ed407b91e10bfe419c2d6907d05b246ca3f6c1c10fd9105600085d907b6499c94884149677066c1ed80010bfa2cec114505f83363b5482f81591ffa01e41ed80010cc2468259dc07b22e5066e0008ed50bfa41b4946929d0452000421e8b3d099e41fc2688ffd0612052c27d84f7167e066c59d529da53a05847da529d82b63ff403b830523594a662688406a52317e42f8904920f648f60dd923ca343468483d5267800201ec03a904924c63dea3fdc05924ce070482447f58a1a1fd441287faa4cf016402b90491ffa1fb618287eca4c71764925521380ea45da8a3c5ad244141e62fb9262a0ef18342954b958062204426fc8010e920202208c07b22e90fde909874a8003000483b85eb07b62e541fb8063082241dc36b907f0bc606ec17b86d920fa19e426986b3103e20543c481f489b7137c26d480b8f1a16243e1880a972b451c7fe43f7a0ee00042f583db07ee41223d9c5490985104600090770bd60f6c3d9806f08211ece82f80011daa1ecc03c8b948f6700048ce9076897317ac1ed83f780f61042000d07720da0fdc02980011daa01ac03680691ffa41247bd81bb0bca12e482f86d70db241fc83e84d105ee19e4359881f102a1e2493381f68973000425c8ed489c74a143024001a0da109c00044b987ee01ac0ae8ffc87ef41b4000907707ee109c20c8ed520ce088c94c43f7a0da41dc000841920ce109c76a804307ee180404343f78002106483383d920ee17042138ed500860fdc82f929d2092019c2f284b920fe133c177920b0f1a1f0c41186b30cf241f425e92908973417c83b80010832419c2e083d9084e3b5402183f507ee4a74824815d1ffa1524369929f0972106483380f720a60f1c6ee8ddb0f660bac0a684e30d7a14ac220845b0c9641e432d907a8f67109c76a80670832419c0218ddd24a61e0c41387b3065a14141598639035e068c0c281b105d21c0c8e8529fa522417a94ec0432537086c04352998086021a94bc8270ea94a4e0dd925303e60bac132814724f3007c06c5269807e021a3dbc1970291132641a87b706990006264800100f201bc7fe815b1da92e560ac8ffc80031324029907720da49e4000806b00da3ff482485e50dae1b6483f907d09a2490c33c82f724d1208637c8b94800341dc264927920da3b5494990490bca1b5c36c907f20fa0c4426786790fbe200441086b305ee3ff482980711ef6014c9258783104e1d0c0008080a49706ec9255295826a101a949ced500ee492293cd06d07a6014c82f928d00d601b47fe90490bca134493c528da0be059476a51bd89a246f2935c5dd08fe1012923c0c523e946f61e985e524f1132683b919d09911f660e087ec8f9f207406547318d6649ac3c644c9a48e3b5483b906d0e62088c36b86d920fe41f4267867909923ff48e0904900ce490c3ec88290f9e021c014804309de419a264c5e107a6019416787df1002208435982eb05ee41240e091bc898b131428884c88e6341b4946905f25261cc4824527f80ce49fa949c21b010e00fc948c1631f6949e61769278a51f0e1c12d528d9ffa057482f528b87b20fda944c405250f032c3ac87da8e63039c39852858b1a193a79cc5210a36139a398cf3920a64a142f2806703760f4c136808b03e648ac3c2878d031620a43e187310fc2101c265921502923ed40788033001549e693c8406a50b03847bd479d8f3a1e0a941c353050d4a0617681f4a4eb)) (q (ReplayFast.packedGroup 6 0x2a4e59e8133152505560aa8f749bb30d3c1904ca38116134a416c0430eaf17041fa47378cee4142269c26d235d03c600080f109a6328c798841f1ef103c6078804300da45d4043821b1059134e00080f1008600cc3ab8f3d105a1cdc903841f03ef1b5c02e904704da376483a84d305ee07dc3c487f702ae3ecc7d5924120e537662f186d720e91d5e0008033237e1cdc3ab920701ce376420f808b00ba411c176826d03de1e1c3ac8493019546fe078804300de104c8df80869fe7018490d8ff29fff3ffc33a8ff4a43b3fcc02f8ffb2437470c7fa521185da205a903c41f20a147de5f0813b1779477e28c857ea3970aac08051c58b020f9a89ec0370bae3eb491f84069943134465044d389a2134c83a40f1a27a01bc20980f0a3831dd4286506b84361812822c5ad03e93eae25e88049e7b01bc2074f3180de104a6ecc41f1e6d287e2b981a08fc315b42bf4757883e417239bc41f1ff50cb622180968523375c6ec852a819b0ee414840c9882a1cd43c54033800201ac01980110052010c01e803f065a3eac0a4814d03160bac3f08737034603247918f771ec6113c06690671ee2179450f841502121e148b583e4819b3d8c83e81631ee9032623b8061103a032459d85ed0416099406687570eb245ac3ed84050b0217848358f3d0e93113c1f340c980c211dc79890450e92022c06491718eae1d648b587db07ce160420247378fc200cc008806b0292062c0a68fab065a104c01f803d008600a40008f791e6e41947d9808b089e414439b85ed09620f943e8875101460924838905f8b7a181239bc2eb0e6e3de27d5c06b065a104c01980431ee744f400047379e6e411c828808b00be09b48e2432d80021cdc1968f331e6b3df433a8f729e6711dc82f432d8fc200cc0008043065a2ce240ec06123461f6c3ac80c9019a022c1368f32865b01ac19647e1810a00ca3a4cf31089e411239bc06b081d0cb620791cb20de10b483240f1886e10ac834403380d60004196840f0066021c10d8223209a410c7ba905d0bca017c136847701e100ce035808700d6103c19680010e6e039c019821720c219d482640338066417c23b8f711efa419c11385790fc206ac0a582eb06123e0426787488fc3089c65784cf1f02486c19f91ad029630447d581a3020e299a39bc06b081e20b400040f183e61e1c3ac80cb0116039c79a4033a38203c48208033102e3eac17591ac81e3207433a8f7c8067419c1e98f7320823ccc0dd9171102e022c01987e105d61cdc078814ca3af175c202513580be498a76ac5d903e5207682f86752096179440e8ed5102d328e21b8f7c903b017c13681f3103a033240bd1710b56460a3dad135079d0cb6000881700d6103c04380e70436477c8eb8ca308ee3dcc7b881631f5603dc90a814d03460bac31c918305661e243da83c70659328e65084fb02c6328c7d581ab2429475e20791d6a3bf000420f91d79ef2411c8288f3700be09b404591d701ee48540a6818b05d64716063881d03dd47067bc8f370116411c828826d00be470406580f70eb205343c382eb03dd205e0358817010d3eb622791e4902f4714035840f0646089c7d691df242a205c0d191dd0dc218e28efd1d708ee058c7b151d98dca19ec3714fad99423eb490a81ab09f6328a8ebc1631f65473e1948bf6a397108420b9068a38b01ac207882ca3871794136878d8f1a45c27dbc5c707e93eb67d6867502c63eda7d6c1631f5947068288f79208e3ecc79b81bb04da017c019808b01961d5c3ac878703de07cc1758585029a03c439951bf844e45d44164faba0ce3eb47b18fab237b468c2f2826d0f1946ce2f39188a35f032c40e81f28f1b1f843c681f2a28b17cc105513d8856107c832505fa0a219d48374ed5831620d6175814a905b10dc20f906e8d63452c358482980be48aa0cdc5dd0335209e03391bc904b0e048a2481f87b2417a40bc0771da92056212914690270154931480980b2492a400c3d9246d1ffe033927a859f0f4c16747fd837246fa3fcc6ef23bd1c1638291d682fb05ac0be418d82da06320c9c16d03251bee37386fa83a306e40e841cb8372072a0e7c1b9039d05fe0b5817e830305ac0c0417982d605e20bdc16b02f50f961e883e487d70f441f547cb864a44f20cac16d032906460b68190831f05b40c741f7837607da0f7c1bb03dd101e1e9840683e706ec0f941f1837607c2386c6e90e19100e1e9840288130f4c20447c38862204a3bac7cb0ee91da63e587688e6f1f0c39b474b8f861d2a39ac8010e691f7e40087de8ea720043a947e7902e1f9a07ac82501e91e9e41287a68f7720b43dd472d905a1cb23f2c82d0fc91ef641a87bc8f5720d43d547f7902a207a3a7c8290e9d002e413800a8b1320242c4450d8ffe14323dfc7fd0a191ef63fb850c8f771fe4286434d8f7e0d323dcc7bb06991d6e3de834c8e5b1ee41a640f58eb603d2005c72d00151cd639a800a8e6f1cdc00551a38bca019c23b8404a34317c4206519980c249aa8c1c06724a50c46213831090370f6c40d5173837e48722dac6f3242107362da81cca2e3019c903516587ba472a8aac6ef239d454e2b391d8a2870f648e2507f8bda470a080c17302011a0e37986828e1f1bc438747138de21c4a105c1c1041508260e08208888f0f74223418982de06220f5c1bf03d5) (ReplayFast.packedGroup 6 0x1140c192450c7212ac159904107d1481e3ac8f1f02a6481a94ec2791da94a660c180f725230b5408e528d8b5e4a1a91ec5cf103d3eb62e0881e8197032c3ac8f1f247a44847d6913d88464a327d6d12f247a44842ee87591e3e016c86e9291222217047d690a504de3ddc0f991290f1648bc40f808100563d827d6d291222244bc91e91210bba1d6478f805b01963a9475080731f5a420c94c802f227a44a27d6c04f1f594a662e0881f1ec243743ac8f1f210600bc0408745233e097c122906103962bd42dc8219226243d415c8ff1252b01347d5481f8092207a948d12f247a44842ee87591e3e032c01891f508ea4a360729128a50f0fa41f38537093a4a0622c87e70f7d494e2dc9060a47b470c0654fad842a3eb283ac5df2479032e86e912f0eb23c7c7ce805504e241d43299297249a429492980cb01163d840758665225149ee0a98ff0a4eb132c8bb525388fe494a83ad24921ea49b43ac8f1f21ba01543a1874d010241947b0808b20ea498e8398ff0a0eb41947b087591e3e41d493685c1009a49ac1fa90830892091405150658eb23c7c8398ff1008a419488884390b82498a832c7591e3e10bc832526d8eb23c7c014802f005a420c7f8926b843e170c933c2d503d1498e40f9128a4a712e4890524d8bbe2022919c2bb246549263ac81651e3d49060ac903ca47f01e48ce5237889248d62dd83e6a2e3177c0159170a46716e40e747498b761d22915c5dd005644f290ec4410c29486e898874b8b6e12cc1f487d50e9602027ddc7591e3e3eec20e8049222148463ac84391e3d481e0cb903ca38701d48ce51bf8b8244428dec5df00b245c613c916f810247ec0f951458bba44f623a91f4a0eb10cc88850738eb2058478f506f8eb23c7c0ac815321ea0b547f84fbb8eb23c7c211841d1f75419607591289947017c6515061806a09148f44fff80720ae40e74ff380c60bb420a4fb38b9a07a2796c06d0082084c04347db8a1e13aa3acc75900de1f6c79690831ef3010404347dba1ba1d640378f2d210608847f9912c8eb33cb484191210eb244b421280e70fb6084c8528f7921ba03cc7ff47db9f663cb484180411ec241840f4838d0fb541868908759225a10942eb8f2d210601042e785cd222244c401b84ef0f9a47b4032831f20791f6e7d9915922421d6489684251e5a420c02090dd20c242943ed8f78a0c301b404347db84da2c223accfb322423cb4841804121ba3a9475082210b8607a41c69065214a179403390610832107c888912920f2038c07484971f3a3d848ac860504da022c2f3912f08fe032c5f1875909f21f6c20450619ef23ffc79690830442170c89080e720c14196110804100da3eb2830c47721ba3d840458061225e41762f38604a0971a8c2da4fb39e5a420c02090dd01da44a433a912d0442170c0f34f7981c23e72796c0e11ffe3cb481e8f9d00d63ecc23b84791ef244827d9c06b21ba412c896919d2242107c0798fb31671412e33a90dca08f039c2374f2d81ce03b479681c721ba3d8412f82452252411c037804321ba057487a8087044619d489650478252448427684d1083e2e2a796d111007616ec86e80e101da039c7ce91291ec210ac122844f01163cb2821c03b0b763fec15c90418faa1ce40e74fff81da44a27fdc4b107d13fe625581229fe719847bc4fbba25244442e0881e9f67086c8524faf8cea44a27d6c5ed0b86083410581e91006079a7c0c5cf03d13dfe1ad82609efb173c0f34f799ffa44ba289c06f233911ce3d682fc88db11b428984729eef1794033826f08ea1e3261fc039187d1d56141914480cb01943aa4f758d1e169a7b8c3b1079d0186030919904e24a1a7b4c2ad0b693d8e11e85a69e6f12f41fc4f358b2a18ba799c6a3097d3cb6051916f07cd3c8e2ba81b6987f12c41f248c78a8e1bfa169c06305a5207616c84be83ef1ef43af41558a861302079c05f237903c630588008067000401980f103ee01b48ba80f31ed23de440e8087008600f401f8f771e463d8c0aa88c71ef90556032913d09ae3e044118154903b086c79a40f383ee01b48ba80f100660004079821b0bda021c1058029008600f401f8265103a30fc23b81571f6530fe07881f701e6086c59c48c7918e30fc36c84c509a2055c65484af1f7530fe0ae81571f5d20767fd8ff91e5a11dc030808b089e45c406540f383ee01b48ba80f1006600047ff881d010e00a4021803d007e30fc07948c782ae3ec2079c05d20de419479b8fb307a21cdc04580f30f9a231c005481d800200cc0fb8fff042e20740ae867520c120760ae904c8227044c08047dd8b5a17fa39bc0371f5907de0788033103a3cc40fb8f691ee23de439b86d91efe179403184d1080e1f743fb86d71f020bdc92047379ed205747ba41f7903a03c401980010e6e07dc61fc47716712cf62db83e883ef00cc078881d1e623fec823905100ba06ec13680e71e6e022c0ae815720ba3ecc36c803f20e607dc83283d1006e13bc3e69297001604ac063473784461cdc23b8ff3167a05748214b3d80c2470c908904c8e6f3cc439b4acf967a2b3c0988c3e967b04d40998ab6903b000440e8f348b5710542d58406903b3cf4078803300023ccc59e805d01ce41d440e904b0cea410240ec8170262207283ad06f208e414479b85d919452cf67fd84772439))) (q (q (ReplayFast.packedGroup 6 0x4a662e29264a527080c90b5279815e49e293dc23507820a3293cc0a5004d49b634d9240a4d7146c2375263846a0362924c5c7251549061ca921b8a8e1c0a908c43f08a9481e3d7876ea3c3172c1fa513d8be6082289dc073051944c610180d5050d44b62b380c5032944a62e481e8a243074c1705111893e13a287ac43f09091e0e03980268b1f163c3c150dd843a3de2852c0b704c1420e03c917ea0e7463c24247c18dd21abc14f87c0a0df17d42065065820e05f2822c36104b940f624f84be9fe30d6c12e47c18f821c327ddc2b7099106061bc8537013e04340c04faf81ae0a323f7d15d20b91d063a087ee9f5b1f9c3b24f9d888e14aa7b0c25b047218ba78fc4c31d4312fc413c04d1f6d1e0e2ce862e8eb307e414347558b8607920cfc5bb20c103d601d923322d213ba065c0f50eb23c7c75080cb104e1d540cf878321b91d568398ff1033e16ec2dc9111252a44c2065c0cb01ea0b448908759227a3c7a0cfd0830eaa067c10f924921e9209e06580f505a244843aa819f0eb23c7c014802f006200b4015926d210644447f88f6121ea06fc10a83d9011e3eec8528827207a3dee038913a9d4b17940f94ea3a3f241823adc4cb0eb53a8606580f50eb23c7c02d82d122411d6e0cb807124f205423aad0dd225a03d40728fae8c2700bc8fc92ac8b5709fc3cb875a859b0f0c2b98712833f0b340cf90830c2644b42d5912921ba1d542dc91310db243d41e385790f732ca40da8b3e8eab032c86e80f50eaa42943ac8f1f00b20b340cf9083005e1e0e0408745233e418406e8f608b57032c2f386050b5216aa3a5c56d0e25184e30986712251184e0cf90830b6216ae16687591e3e067c841802f019603d43aa90a500b2020406f874521ba3d848cf9060859b03d406587591e3e0b448908429059a44b2168c0751ff90b3606585e72549067e06587591e3e1ee40cf8ffd224210a489682858bce170c302419f8f72032c0cf8ffd2241067e3dc80cb01ea1d5485287591e3e1e0c89685c30b563fc40168ea3033e0a1481e82cd05ae0b44898861303ce1d2c59e911107b246ac906808f04c11d2e3ac8f1f0bca016407a87cd0ca647b48c1840705d6132c90381508c271d6478f802d00b2013c3a59110859b3a8c3ac8f1f0b563fc40168783225a170c06580f50eaa429402c81e9009e444436c921a850b1d6478f85ab24f5067e75187591e3e16ac7f88783225a170c06585e701ea1ee40df8ea51d4200440f482cd05ae0b449508025003e03fc34185a70c260db4142819f01b13a8e3ac8f1f0b564adc7f84b3d89662cf22d5c783225a032c3dc80f50eaa4294025926b1d4603dc2f287591e3e016407a81970f6e45fc26582eb0b551e0e3dc87591e3e032c07a8755214a01643c190f51d46057c7f892b3032e45fc89882eb20891e0e06580f50eaa42942f287b90eb23c7c02c878320de0b5481e8ff1240e4a4c3ac8f1f005a032c07a8755214a016426fc4df0f151e0e3ac8f1f0f0640f47bd81611fe13dee3dc87591e3e032c07a8755214a016402580f703d216a47bd47838eb23c7c06580f50eaa429402c81531fe2012c3c147b98eb23c7c06580f50eaa429402c800d00ea01c4890903d0f7244b4214906f0f0707a42d487828f7303d4038903d001a170c83781e88eab01cc3aa40f58f721d6478f8f9d00aa03d4888803101021d0c3299065214a4a8c7d687b90eb23c7c7ce805501ea444401880810e8a467c8b5926320ca42942c085d907d244b425592bb2106073c159812121ba41840c18f609f5b41948528ea3255e1ee43ac8f1f1f3a015407a9111006202043a1865320ca4a8c8524fab8bb24782751d0f50eb2490478f4e9f811607bc06381370e651ee607a91110eb210cc78f44cd87821c4a13bc5b1005e176402a87450e86467c32987fd039e204c76a8415053e0de4139827709921e3c12840f581ea3d843dc912d1f5a44a490884cc8f731d6478f843d099b133407a8f6124c601343ac8f1f1f3a0154040815b02ca00bc81e90f52532420a266d065214a1d6478f8f9d0e86194c266912d10264372266c74323da03d47b09065214a3e743ac8f1f1f5a44a490891a3257a448207ad263009a41948528f9d0eb23c7c07a912d0bb23eac89885ad087a44bc1fbc3f70bfd03d693187591e3e4afc890842720ca42942f283d30b823e74045802b009a040c0dd80551d3e3a8c1fa8449225e1d143a1874f0e66194c8f680a3014207cc8c18065080e0dfc13982770542133407a87b8a57f1d6478f92bda33a01e40ad903ca55f17942ec9121247e44b2951d24b21b9072e15c81caa37f173c95150658eb23c7c957912d249243d483e903d24f64abc896924921ea086406585f32576420c83291bea577012c9355065a55e44b492490f524da1d6478f8f9d00aa41943bf922f08660202832d2af225a492487a86d9226216e493687591e3e3e7486e805520c2073c7b082b320ca02040c18745024245ac25583e8a57308540f452b782be43d295ac077060a0832959c04b0b9a0b740f452b180920fca957c67321b913862709176a55b16c483052ab8b9e013c1fc52a981264592952c7591e3e10748dfd1bf0c0944be01580550101032e065912d254a44ba3f6c2110fd94a9e0158080a54b198486e52a3809e4a2a950c15320794a7e22483e6a083) (ReplayFast.packedGroup 6 0x11c472c8da11a4601048b7887f1cda2e246bb80e31cf6113c20b8b86971303b47368e7b082e11dc5c4487f9ffa19b474b919d10fd4c360768e7a9b4319b4226930b1cb200a46a8930d1bc2012c6d0530d833e1dfc917930d1d0e4674736805b083a0202986c19f0efe48bc21a912f010219846bb80591d2e33d41418e00a617010c0268d231b4305846d05309821228ca983c08b01454c162f288f0a60710d45c35301a3f644ba97dc43b05a239a26d2c427087239925c8c687021a3692259c4b3172149460ba817105060362476c0e105191e7e8cf879e91d70c14914484f82ca351230fc0d9234911462f6820a889b0d541b382610a5205cc1ae851702ea113430f81bf038e46ac24288ed004e11c41ed8451109e09249808d551a8e352469e92ff051209bc6a6822119f2107448a484f8a2e14a4238836702de0d746a88e9711d60a24700826f1236027c42748eb842a21fe3308e8688a30d541b382610c3e05d40b985170a5246ac23888ed089a0d74228887f1aa23a5c72c844f1cf623ac97e88ef81ca0a32475c27111d303946bb487f86aa0d9c13085170a5205d40b9861f235611c40df802711da071c226835d26020a2443f461f889a0d541b3826102e60d740ba88ef0c3e45bc2289251051a0a240e0802707b223ac8b78d5111d23782928d16f02e605d497e925110fe3a5c6f0826f1c020704474802690ff4bf40ba817101b205cc0ba8e9b0382009c1ec887ea4a34bf40ba81711aaa09c406c8d30a2df45bc97d8d508c3f23bc226835506ce0984294817306ba145c0ba847107b2009c0e0828919ea3a6c97e916f0c3e35428b7c2450492378274dce9b04e209b47024e9b8a52147c28b85251ac209bc8d24cf582ea05c406c48ef889a0d541b382610a5205cc1ae851702ea05c47128d411c52373c67a824b08e20f6401381c1051237a497e827901b2358a226c35506ce098429481730a2e05d40b8844d1c4a35044768dcf049633d423883d9004e07042cd887d1bd2465c0e68e170eee1794033865303e6099406c88ef018a358a67acdcf049605cc0ba845108a6384c1ec80270b260fd2476cd411c4a0d541b382610a5205cc28b8175037e46ac242802708e2384c1ed84531c2e268420d841d1c3e088468548dd9be209b46b5461f9a7a34c469c826d048e4bf2242c17302ea23b2226c48506aa0d9c13093030a5205cc28b817511ba091c1248d39037e46ac01384711a8e0f6c6a4861f089a352c496c4171341187e12483db1a9205d40b982471a7246ac6a385170a5211c469e836706ba33d41438d31125a09b430f891a99eb019c2f280e319f200c420e88f0925b34f41b3835506ba145c1438d3104da45b449648f182ea05c406c826522dd23b60f381bf0b22009a46ec35506ce0984981848511ba145c294847111e21144475c0e5089911460b9817511d623b4013444d99ea11442268d4699eb352c2298e5091e30d9c0b9835d02ea05c414392fd10fe009c477887d19ea23aa43fc17111e223b443f8cf5818a35ac2298d3091bb0d541b3826102ea05cc1ec80270b264c0c294851707ea237423748f58d7a139a46ec17502e60f6401385a10b360d9c1ae864f0fd70394143448586aa0d9c13081730a3e0d740ba8d51090a009c0df859b0b42378412291971cda23bc47383fd11ea192c35e8712890b0d541b38261260638046a8863b02ea05c41ec83db1cb239b401b85e500ce12146f082450b7647a43f58776890b38041ed8e6d00ce17941ec8e59006e16440ba817103ce07ac2428e870442348c20e80810e861fae329924b03e649446bb44859c020f6c73680670bca0f6472c803719ea0d9c0b4816f06ba106c2d78e9b260a1f4c3ef83e907ce1cdc20284070a6e112c24e855f0f761fac24280c304da0a1c427809f11b94c163c591350cea35dc0718e7a9d370f6472c83db1cda106c2fe8e0100ce00dc691822b05aa0b5c0408da11d361d148b58b3ca60705cc0ba81c1004e16443368d51260637840f382150ce63a1a981c24511d323a474383d91cb216ec122803707b639b4457821b1a46107498148e987b639b41ec8e59083623a2981c05b1d454c062c883db07b24c0412488ed08a6375472581e7042608546898e55085223a2980cd3903ce08543348d4ca5ff35543308d40a5fb05cc0ba88dd11b6009a97dc2471a711fe62a583910ff1079616b81e4a5f3027c0bf52e9891e14c404f817f1f5a4ba297bc5c70b8a12fa97ac7af0f914bce37a86110a554bc60e181c1050d4bbe29a9064a5db156c374816b0a6a1eea975c2dd25bd4ba629884588d2f1a5c35385a6868b062494a846c8177172c94a928b01760622129c5210a3613aa127c253068a093a973d0a708663b82972c54d0d364b82971c60d088d4b861cb8702a55f154c95752df8b9a07aa96ec3c1051f1af42b7871285170a3c1ad828aa5b707e418e52d98d5a1c4a96bc1f925ab377414452d38ada4b461e0918a841317dc10452cf8d0e0b1a966c38b22d94b2e28884ea84ff08c4062827ea59317240f34741818a09fc3a084848f1f13243c7824ca58f1a7417052c5a57e09fa961c6bf0e254b0639687ad05f14afe3b98798a57b17342e48706a56f08c414a8250a55f0e5c8b652a38f221e9495152a5869609041624459887e1162951c25106960b1a950c69d0e05)) (q (ReplayFast.packedGroup 6 0x30fe0e883550a2e18d461f87029afb39cc75391991af947ce6a28e391c6a374c02d8ea98b763a8a6f3cd591cc6067c6f34c3f83a218d40ba81730b7a18cc2cf85a1004e00a4226816f0da61a7434d8c3f0eaa04840284c3f83a2113441f85b7019203943318ea91c0a35e42f1882780aa20243c5922f233a4c24040444d8b7a145c292845f104e0fc42268634907f16dc693866301911d561aa83630bda08543aa8485041a1a74025833305c519ee3318d268b6f0744305867b107e16da5c8c02f005634e242fd2c30c9520fe2de86310bce0d5428f835d0a2e192c38186d30e2516de0e8867b103a1f540648d4d1a3e395401585b71bbe067c2dd877f245e20fc751912f00b235cc9288dfc907f10747fe8e688b6f347c985883f0b6e01549288d728b6f17249328449103a3954040874522d60f9c2db8e8f10be30fc6ce485f80964baa41fcdfd00b23ff40408e690e8603942f287478ca620246b946978d2e1c0a33dc1d10faa03241b3835504b64c3c42f8d4d047e182c2e4930b02ea05cc8d58e55005606fc1b3835d107e17bc5c88e6900b6497c3a380810e8a03948b5828709de3a3c33d85a7119608441e38e3e972317bc1ed91770b4e1b1c325483f8c16147c1ae8e93127639a42f8883e9277016c8f983108e8f016c015808124be1d1c13287a10535217e42f81d10a3e179c305835d107d217e2f381d10c160d541b3825b0b924c2c0ba8173235606fc28b85250da612fc3819311004e217c8a8860490bf05cc0b78125135226d449d8b9110bd4c462f381bf002a49c2987c0c90faa07441aa836704b617249858d1f0bce06fc1b3817306ba05d4302907f03aa341c072802719f60a1c1368914a61705d40b991ab1ffa4c2468b84191a254c2621984271c954c0e3308e6ea32b0d9c1ae817502e203648ca881aa4af3ff472551eb9a8e20762e3881ca0d746141144fff84ca33d274bc0e51a35382e045847f00c120fe389864a9043013431c481d88be49923eac67301910fae1f585f30bde382a1f5cea90bee3812182c05b080d07d630591fc81930324707882107d6387c06481d103ea0c140df81c1044e2322182c3eb1c3e032470781d103ea0c140b98175004e0f6470983eb1c3e07440fa8d410a52145c0768e1b08d61f52182c043008200fc7098dcf208636320fac43123d64c0a064c3eb1c3e07440b98171019205240a382eb060a0c246f48e31103a495c6d081f5171201644078d0b22d63a5a40ec5250a3e139c1ed817302ea4c0c01381bf1b9e16c40fa805900be342c0708d62819305cc0ba8dad1ffe20741ec80c9004e07046f4481da0d605cc0b785170a4a047c40e811c819336b41f58e1f0bb207447ff93031a820d9c0b9835502ea0f648d5802704b6373c01a8063037605bc0b8883f10b6239c448809b025604c40645303886210dc93ece13125a386a92bc43d0862342c8f5c0431c253ffe6d68fff007e41ae0ab8d8c9fff36b40ad8d0a9d2f010c01f8e130f8636326d0c5af0b62384c0278dce971317542ff4b4583ba096a496c5c710ff117c1fa47d5889e26821f5cd410a5205cc28b817507d61f5401383d907b6384c70b887f1c3611ac227892c90ff35040ba817307d61f5401383d91c2600dc1ed8e170b3e16cc0e885bd06ce0d5420c887f04b6373c31985bb08920f9c3e691ed01da342c18881651c621b5c7074a3387b6385c1ec8e130a3e145c29286d90dae38b425f8e3109ce12bc26789dc90ff181410f82211c1e20860b28d0a8fab0fac0e881c11bd206fc6e7835506ce096c2d085bd02e605bc1ae851706c618c438186d90da61a6c34e8e0f063238c409282ef1b1a0ae449847398d361c0a2d9c17302ea49f2258c4330e8a1d0c8b591ed24ae0c4471686d31c6111c614480d887d711c4709802903a216f41b383550b66182c2f388211a16010401f825b1b9e363431985bb096211241f587d50c0a1ce41118fff1c1d20862d985e703a216f400980150c16169c2388e131a8210cc8ce8e171042058443f8d8c9043016c21987450e8645ac8f69257248638b433d8e308b6711c470985b31a1610cc71480291a8205bc28f835d1042012c6e785bb10fe1d148b5919f24ae0f9c8f48e2d013e462c3698e310e1629aa43fc1730a3e14940b8912f1ac605940ad91c31c1e36b43db917f0612139a410c5b303ca342a2d9c4711c2607442de85170a4a00fc6c684c1096216cc41085ed20d52086714836706ba37a414480e31ac609e40428b0e8b6711c4709803f1b1a12c429285170982350470d91eb089e02145a2444d8d36130a0e8c44d10fe074470984718086342c02681e582c236320e8c87f1a82389422685290a2e14941f0845308e207441258dcf0082012c6858d8d098210cc2588c9883a3145c29483e108e221fc6a08e2508a611341aa836704c20744020804b1a1636340f284b382be383a0f2c4b30b9a079410f93031c3d12ce6c683e10a2e149471684c70965074628b852907c211c443f8d411c4a114c2d9844d00520d541b382611b9e07440288b8914660b6438388211c592e266858dcf08a616cc0e68af70efe08b43e983e7083a467470b4a3388a616cc0b7812109560fac3ea8739039907466e7816f146600a401f8d8d020e05bc0e8877f0fa64c241f5487f889a0d541b382610a52145c3368d512616) (ReplayFast.packedGroup 6 0x7441ae828714c616dc74d88af161600d41228b3b255a1dec3bf87510fa6247439b88dc923b171c02183f508924c1c6b6804312392cee6b9826d1bf92c2e6e6826d1abd22be305925c8b6f0324531835d06ce0a1c4138355107e096c2db859b11b609148cb8dd68b6f11341ae8367050e209c082852902e6145c0ba8b0308d616dc4578026960705cc0ba83d90086009a531c35d06ce0a1c413844d020a03246a48d3d1a6209b4457891d8b66465a457c5290a2e010c2358085161a2c242468b0a904f113408280c906ce05cc1ae8175115e1fb414388271a7a34c423b826d161a24744cec085004d209e1ae83670fda0a1c29488af06aa20fc12d844d020a032428b841f14c611ac4ce844f104e37348338d5f0bca11dc045826d2511298e20f817302ea010c01388e71346091423b8d5e933b37546b58df1048a11dc1368b64923f0d9c1ae8cf4923709146ea48af8b3e0d541b3883f04b607442c885290a2e0f642358632907f113408280c903a214a41b3817306ba145c0ba81bf2356010423585b3004e16dc3f68287107e22bc92f8e9a915f246c48f844f08ee35aa41fcd3d1a6211dc136891e8fdb038408245b787b604140648d491c96113c07083db1bea0d9c1ae82871ada09b448d444d820a05cc0ba844d1cca0f6c2db81bf0082009a2dbcdf91a960414064836706aa0d7412d8001048a03841438d6f04da2bcc04292fc889b37e4082844d1a96041406485b703a11f560b98175115a22bc01345b78bca019c0ba817101b235bc045924b09a61e1423f919f1cfa182c32785e70b6639dc0208471a55a0002226c36706ba072e0708286820b0d9c1ae817502e211345318471089a1fb468d85b71cca016c4ce80c91a961f54082836702e60d540ba81c1107e096c0008b3b043238f458181cb004e0f64728841d1d51072e02d81cb009a10747284b3b8002091473281c102e6147c2928175115e009c59d907d104613c46de8e8509ae2bf259dc0011cca016c71e8da5039709140408ea30e8a16ec8cf8e51039639ca41fc0c9089a1f542db81050fda346c732899d0bda298c73e85dd00b605cc0ba91ab042a3944106841d01021d0c8f68305099648ac41f8b3b00ca36f241fc17306ba0d8c0b8883ea45741f44118dbd059e3a12531ca6303a2182c06487d5089a16dc08285e70c9e1fb468d8e6500b626741b3835d24560a1c9828df8a457074430580c90faa11342db81050bce193c14180ee94c711342db87ed1b4a346a4d0ce4b00b611d423b8e5b1ad6182c2f3864f05064c146f847498e9235224cec17302ea2e448d58c3e8fdb19dc064447188e203ba3a4c4751aa9187e29483670a3e0d7428b852502ea05c4144861e87cb38e40af8d98820b14a40b9816f0a2e05d46a68d1f1cee39a4015842307a6016c3a487ed048a377c0df91ab08d63954531899d1342026c013804b1b3a04143a28080820b45ac399810507c91fb66a68d1f1cee39a43a484230a5205cc0b7851702ea1fb46ef81bf235611ac5318b871342009c02581dd1b3a041c60447ed8e92016c211802b02ea05c491580811d463a2c3a285810e9e4c1c6b988f101b20a0c6fe474980b6108c015817302ea113c72a91ab1bbe3a8c2c0849123e916de3ea85b7233a347c3a4817502e60f6c0e08027009a05846ce474981921f54226919d1cee347c6a6817502e60f6c2db81c1004e00a472a87491bbe012c6ce87ed02a637023f6c17502e60f6c0e080270052353473b87491bbe012c6ce87ed02be38fa3a4c42f0e92067a8fdc1c11ffd45e621984391ca141ae0b28e349fff16f41b185250c16169c36c86d70d053a9e04091fb20e939ce0268d9a9607366c0af8e3c91df1a3c3814749a2d21d22413c245170d16de8ce83fb089a1f54064817302ea353468f8e771bfa00ac02c86651d1616dc72a91ab1bbe03bc97d8ea30b0223c22dbc0590056113c21780810e8a1d0c8b5865307ce160440481f31ffe35ca226c8270faa11340648d4d0b6e3a2c1b3817306aa0d740ba9195051a35cc13888ef2356096c6ef824520d62bca477c7d5089a347c41385b7232a35346b98e8b1caa23bc8c28dfc91df01542199170904f1f5422685b706ce0d7473488ef104d286e0b9816f00964a42413c7d5089a347c2db8e8b019235340ba8171084e382c06c8d72889b16dc064867b1d4e032407283670b6e0d74146817502e60d54226825b235630fc294851f0a2e149450d85d10bda17ac2f48e9b261e45e438b8827162e2c3431f91a494373a9c06480e506ce16dc1ae828d02ea05cc1aa844d04b646ac61f81bf03a216f40b785170a4a39cc8bc820b1d364c2c01381dd00961304987805914362c0c0408b0f0e8604343298da3249a356a987cd3d1c0a37d47058d60a6173a6c45a51798b6e039475380c906ce0d74146817502e60d54226825b037e075410a80271d362452739c1bf02e605d41ed8e729d4f05d40b9835506ce113412d91ab037e07442de930907b617ac739c02703aa181267ac28919e930fe01580311a8d11362db836706ba23bc7538cf50b6e032461f8e9b089930fe1aa835d1ce520fe0a4831a889b0744226883f187e125c8ce917926122c241a08224a2f305cc2928175037e4c2448a8bd7004e012c8bc92eb8a022f4a753cc3f02de05c424b81b69ce717b41058219079d)))) (q (q (q (ReplayFast.packedGroup 6 0x47d43a2874308fa11ec8b591ed250e0c12096c99d025a100c6bb807500d204da201c12d133a100c6e2806b00f204da201c403133a020c0ad8d228807030c2018e0114c639644ce800d120e39ec1b3835506ba3894143826d01d609847be916f15e5100e096899d00f601b409bce6d084e348a096ca631cb22674029800d120e39ec1b3835502e228f469188e900e601ec03b8d771cda37141e980eb1c4a09846a8802b225e022c3a2874323da100c0fe8137111e2adc096873288072bd47be916e826f0f4c02981fd03f604dc3998587248e243a09bc13702722eec062840291d3241c73d88e91c0228f4691899d15f6371403c8e6d0bca241c73d80eb1c4a3544980880895f7380451e8d23133a014c4838e7b01d638946a8826d005644bc0458aa78b0a1d0a531c99d154e01b469180311c4a01ec7368a6300a600341b3835502de05d4040874522d6467c57d85810bae0f9c743844920fe378412e91e9018245ba57dc99d154e01ec7368a6300da348c018805301021d0c8f6807700ca3712553ce2514c626740298e01147a348c0188afb1cda179455389071cf604a4072807c95f738947008a3d1a4600c4531899d00a6241c73d807500f235dc6e2826d01021d0c075858501163542553cdc500e235dc26f880894c728f42198d22947b241c986479b8f3647a24cec9071cf624760758104923705cc0ba81c100f6009a483c6771c4923b62dd803b11bb47e48f448cb84f2177c23c91ae8b0b06ec94b865303e607bc0638585026e002a43fc0d50209217e2b48192904f108c97d47ed9c3639f483a8df88fab056c6e347d39c3611d470b47a182761abc6e5467b9c3e10a470b466f840e11e423b8e6e89a71f1c1e442078a52147c28b85251ade469423a8d6c813b027467d8d0b040e0394691866f1a35081e685867b040e041404e8cfb0bce182c06a864e840f027467d8d0b1a3e19d474b409d9a1604141b3835d0186081c68b807b050e1f4c6858105040e345c03d807906ba030c1b382871a0e09b404e87ed1a0233e400683550f42134c57987d504b51fb66808d0706ba0d8c687831705da2c123ead2bb02ae33fa3d0c09d1a1604141038d1700f6341c136835d01860d9c1438cf906aa0984691824915e5027604e87d5040e345c685810500f6341c13680791a020d740618367050e014c1aa87a11a1e087c36b833904b634b417b8b608f4309b468082ed03de1e1c3d0925a813b1f541038d171a16041403d8d0704da06ec03c8d0106ba030c1b3828719f2022c029816f06c605c41228d05043e343c18b82ed120e2a9c51e81ef013a1e2c09587348fab04141038d171a1601ec1ae80c306ce0a1c3e9cd1f0cd2348c3308d270fa317c492f477ba0f2117c13047499516031457c44d3847e1f42103c0c301de04142698d0700ee3404268851f0a4a0fec2748cf91a160d9c1aa8171040e09941388d270e9209846918249154603145cb47498be6497a103c10509a6341c03b8d010a3e14941fd84e90e9207ec10384d119f2342c1b3835504c2348c1248afc840f0d9c061835d051a04140fd807719f2342c00682070ef61f4612292c91a091dee40e8d1308323404268851f0a4a0fec2748b8a840f0d9c061835d051a182c082820703f601dc68084d119f2014c00d800d003a0d5428b823f04b617240f4877b0d2f1a5c317477b8892117c689803708324c1c3a6875123da1f448e284068e93041403b8d0109a2147c29283fb09d21d24693847f17c11d2628f852507f6041403b84e91a0213445f08d0109a2147c29283fb09d21d245ea44d3818604140f6835d06ce0a1c685826d0bca33e404580532496134c3c5847f0fbe349c3a492431a5a17bc92f866d1a451d261fd8cf91a160d9c1aa851f0a4a10941fe8d1f0bce194492f82611a46092447a8b668b6705cc0b7802d17224a446994485878e25e2226c05f09a507462e3804310fd041606480ed0209032608281d1089a12142f985b3019239dc10d87488193041422681c1160616cc728817302ea1f4c0648041004e0f6c732841b119503262d980c9089a12143e9810503822c0c72881d10c1614a428b846b06ce0d54292825b0ef61f5457b803f15ea0f8c3198afb0b8a131a3e9c105089a070458181d1090a182c294851708d60d9c0b9835502ea084c12d8085004e164431945b3820a11340e08b03019205cc0ba85b30fa6086c10987ed07b626723f6c6751caa377c734844f006e09142dd91e9082e45a41f347d383a2113424285f30e9308342f9860b0a3e0d7442f45b3889a12142f981d10c16147c1ae85b310be08322d9c105089a032410d86751a9912162948105089a145c0e08b0308d612141aa83670426096c0e88085104d12163f680c9090a39f43308e76890b0414226836706ba121402085b30fa512160648105089a1fb424281c116060d9c1aa825b230a14a428b846b15f21d2446e844f170e105c2168e6891bb392c23a8e5a904f05cc0ba80270b22167c3194485847e1214413877a890b0104242482783822c0c39b8827085a20fe6a682451bbd209e41391850b6d209e1fd88270e922ce2413c2450cca37923f6c105089a0d9c1ae821b0bda1f4e476820a8ef7352c12280008e6f246c6a3444d8fda11322dbc5290a3e145c2928d49048a0a42226c82706ce20fc22681050192) (ReplayFast.packedGroup 6 0x37a2051c10500fa01cc032812d0d2e028c1f5847b00564bfa23dc5d9020a014c04087430ca63b5423d826f1c2e190c8fa447b820a01c43ea43eb820a014c70f8d4d1bfa3a2c0158ea681470414006867b01462be473440a38852028a032c07d01ca04b4305810500fa01c4039869708f621fc0328e691bfa37043ff85871d25019634b807d08f60414038805307d61e2c91787df010200ac6a48d370bae01921f5c69700fa11ec43f812d0c16041403880730b0e0fac6fa8dbb244a39d21f5c10500fa01c4039805307d600ac040874323da0b3c33a8df91b7a1ffc74242cf9b5a0b3c718447b904e39dc2148e6487d7353469b8d3d1ab210a43ff40f1a30604d4203407d8d2e01f40788e6884030d5428b8139824e147c1ae871281e319cc70b40a38876399421a8b031c9501f60788697020a014c00680a30852175c03e8077027200ac04091f50e8648bc8f6881107d6358c10086611af1080603b8d5d1ac618ec33a820087d7041403b847708fe08043398dac8403014c09685c900360b3c100847b03da0fac0968e511cfa3a143058801228e3a0223dc1ed07d6003400e812d125a396c731860b0c961ad48fe42018b5e488209cc5d7085204b40b48cef1a6204e43a2874322d647b4202840708f611f423b8d4b125a30fc9468d46827334dc2d981591a8901f62148105001a04b403e8c3f005635046988d3d01e624b46a5407d80fe041403e85d70852014c0b880810e86194c8f68407099604e41008d60827310a42eb810500a602043a191ed080e132c329835d06ce0a1c03f807d02e204e46f48201906a460a09cc429025a147c1ae9135261e182c44741378b5e0f9a051c10500a600340968e1f1a9a35cc0158af901021d0c32980a31b8201dc6fe85e51011028e70f8d731a9a0414078869700fe04a403e812d001a2be47058e8b0be6182c02985c900360074051823f03ce07ec32740a3825a182c045802b06aa145c04087450e861d3c8f680a3059e112474981270c5d03c634b810500a604b41b3835d02e248045c8867b01021d143a1919f23da08041e980f104ca0a1c101828d00ee07ec09b8e1f1bbe35346b98dc103723a8c122808b0e6616045458139080d04de1e9810500a62e440408743252e47b490085d7080e04dc6af8d391b4e022c0638139027622ec0054137820a014c040874323da175c20383d3252e1d140dc81371ac635046d6808b0e6604e406341378b62175c09681690c2619d46778d31026e47ac6a542019cd2385c2db87fd1bad03c6082873700fe08a41008053172204b434b867b01021d0c8f680f10e922c1c2e986130cc235523a4d25f025903c6082807f0452080403b8053172204b434b867b01021d0c8f68745233e006c70f8ddf1a9a35cc6e0819f1d46382c1678e550b723a2c74980f11d1d19ee9008105001a19ec3a4842915f32cec2118e768e9339a421d84351cca392c40e93028e6f2e449008697020a003403f812d02e203bc39b85d315f22cec2db8d6d0e922bca59dc429083a24b472a4af98d2e2e4439b85d30a52147c900810500a6145c29280810e8647b457c8b0916762c1c1484b3b820a014c5c880810e8a467c2e98643052a1ff47454b079abe46646f24af995f20a5458645d38cf6385c6b18e1f1c52174c41fc47f23e91cde03f869701de2e44900810500a604b4305881d0e6e19ec70f8e13010216bc3a2916b07ce193c224858b24c91cde03f869701de04b4900881d107e2bcc2db8737083a2c2241fc10500a60a543398e691bbe395420e88ec8d2f041403f807501de01fc082807b0d2e08a41ae807506ce0a1c029800d025a1f44496883f1bfa37346f48d3d160e37c241fc10500a620fc7148e8b1bca355472d8b07886a184a41fcb91240204140298b050f1648bc0408b0704f22bcc59d8737086a20fa59dce1f086a384a582c5df20ea07cc50dc2791ac51a5e1ae810500ea0d9c03d828700f2014c006807f025a1a5c1158b050fa22c0c50d8e291c2637a46b18e1f1a8210d48b84a1b94362cec6bc86611ae52cee2d987430ca62c54409924d1d152c566fe8aa78cc2381250dc12d16062a9c21a8db91436054c6cb4aa7954e3702583cd73086a35aa582c07f020a2bf603a80ee954f286c0a98d9c8f4335bc6de8d4b1bf216cc015808b04da2a9a2d9c081225e16ca34bc10500ea01fc34b8e1f01de350408280751ac601ec6f48053025a1e848b88afd1c511e8621a8b031c251a5e082800d025a17240f381e906ba01d41b3807b050e01e403f851f06c605c457e8e9b151a03bc59d8b07162a188c34b840b0bea2c441908717160a1e8458b4b078e4a2c4c0da8727160d1a5e00d801d025a0d5428b8696967718b424b8b150e4a2c4a581c45f20f12bf61ae810500ea0d9c03d82870fa204b257dc5f10c9d2bd66fc826d1add28ce305927093ff4c3c6f444d7808e2bd2183c36706ba0c1c89d882289730d7428f8a33231638a483e8dad037217b40e085bd06c6149471884b90db2176c3858e1709e238b434183d309ae19e42dc89fe946717b40e08a331ffd27fe40389ff0c0e169a57ac5c904b2079a531c0db020928f613c847f133b47dc555490786aa145c31a86330b8a1c0a474c17302ea167c2d08026819303b407380c8911f194438985878bde193a201c333028d04de02d80310102)) (q (ReplayFast.packedGroup 6 0x208c25c4065801a0414022802900ae0d9c1ae80650b6617b42db86130cf60a34105821907ca1bac0af800d020a01140148da30d2e356a375ce431ace1a5e2ee883e880b1d143a1919f23da10142c085dd23d2379233dc00d0c3f03740824613801a041402493088b6f015c2d985ed001a041409680b18b7a182c05845b38b6601940068105025a015c2de8307001a04140248df11bea10740148e05123e177441f8d608b67019400681050092015c09681ed00b24c242d9891f1d3616dc3a1865320ea07cc2f28e6e8b6f00a404045b3801a04142de83078c16179c058c30701610fae2f2878c860f182c009801502730d5428b81390c9504de02c81ed01021d0c32991ed20ea1fb48d18e6e816318bc05e863080f7149400685eb002a04b428f821920fa47ec18384eb22e90196006919d00af015c21e805700ca04b43eb8e55085e03ac73b405780ca01ec70f86131caa00c402b8dfd026e39a405885e500b202041f587470e8502c603d80571bfa016403286131caa00c403f812d016202046ef87450b92135c12c81eb22d608ac16a82d71b3a2cf4747413780f6015c6fe805900ca387c3098e55006204b40b78175026e003403a80b11ae602046ef87450e8609648b586530182492c13bc449238904de1ed807b00ca05cc0ba81371bbe06fc0238026826f019402b807b1bfa01643098e55006202043a2919f22d616ec05883e9039e01140858d9c80af01ec032817104ee0f6c48d80451b3a057c09b8e3f00ae23ac6e0413780f601943098e5504ee0f6c48d80471bbe16ec02281371b3909de3098e55006204b40b781751cd2016c13b8ddf04b2011c060844908c6020473b874522d60f9c06e85811ae6101e23b91f484ef016c3098e55016201146ce85bb00b604de01880810e8a45ac7fd40b18c26395403ec5bb006205bc0ba808111da1d1411f916b253e030203dc06500fe04b40b7817500fa0f6c09b807b005200c4017802d1236174c05880c10b660964048407b826e01f4032812d080e01ec13b867b00f60f6c1fd891b0092495a13bc06500fa101c1ed82771236012470986611cb509de0328137080e04b413b85b31cfa198470d42779c2637c42db805904ee02022d9c5c7103d09de7098e9b0c3d01ee09685d3013205a40b78175001a014c03d807501821a5c12c892d1baa02046798df104ee35aa203c13700fa0194096836702de0d740ba85b3080e00340298075050e1a5c23187d1018208fc12c808111da373c585861e8d2f386c34b8df8880f16cc09b807d00ca04b4203867b8dd637e402c867a8dd70d9c1ae87d101be0a1a33dc5d90cf51a5e6b784df102519ee096836706ba1f444788286880f16cc09b807d07b6019403f836706ba0a242038de91c3638a402c867b008e08a48ca8a1b161119ee096846302e605bc0ba8027018206fc11f88ed1b9d101e2db8e9b080e0154040861f8e86194c76a8b148b6f030c203c661080d16ce032807d07b6246c023804500f604dc09681611b1a361c6cd866108c6368c30592511ab60154476823f120d101e294851f0a2e14948d280df1cf904de33a8065026e101c0248047008a373c7098da11b1a03746b1805501021d148b5919f07d2042c0e7440780ca04dc203807d07b6246c2d9812d0e8a45ac33a85b6880f01f41ed891b026e01940b78175018208fc20387fd0efe48bc2d9c08100b2015406e8d60880f04b40ba816f0182096433a8dce826f0194096867508f502c66ea8d970b92135c12c81eb05aa08aa03ec065025a01f430585b3016200a4018802f0cea01fc096816f02ea174c06082590cf60242058c675016204b430f805b01021d148b58407089204dc2e9440780b602043a2919f22d604b404c816f02ea030411f82590ffa101c000867b925a375230fc12d02de05d4732846301be03046b6823f04b201546eb80810ef21ff2309c7d7025902c6096860b015e02c40238045009202640b886130e8a020402d805900ae36646fa8dbb02be23ac71c4613825a467c3098d971baa16c40e786330582171472f4613a2d6101c3e18d98880f16bc1e8816900b6175c04091f50e8647b420386130dd61bb467881b90e5d16ce0968e1700b611ec040874522d6467c2d989070b6f112423184671c36479470945b3825a08fc12c87fd1b9d11ee0b7817508f501f6032807d0b6e4c0c04c812d02d205bc0ba805b0bae47d404087450e8645ac8cf91ed080e198467b861f0c26396c2d984670ffa08fc06046138abe16bc33a861307cd187e67b855f013205a402480471cb637942d792350cea184e21f92868ba7118c2338e508b6f04b40148031005e19842d9c16f02ea396c2d98de4814705bc0ba8d6b0b66357a03ec07d00ca04b40b781751c2e38a42eb80a30ba611ee01485b68147385c0e08073014611ec8fa40a382e605d40148031004e0f64709407d80ca04b40b7817500fa01642ec80a31c2e38a40cd8d6307d611ec8fa85b7806200bc7098dcf0b67119c23ec259018111ee06f87d287d70164006802911e1028e03e805900ca02640b4866119ee028c0068029008e02046f282770c3d028e3308cf700b20264096816902de05d405184630182037c12c8d791bca00bc13b80808147198473785290a3e145c2928e7d01e603748d2407d954e37a2032c10500fa01cc03280a3162a) (ReplayFast.packedGroup 6 0x16476a4065809a3cda030c06b2359015e006919680a7192c35e906e808b01c406c4003825a0d9c1ae800300a60274685805719f6018468d80650146345c2f592771a2610ac0228d07050e09b45e8847924be349a022c00300a6018468d8065013a04b40518d1724ee344c21583db123604e40228d0519fe410c03d8d0e81470194029800300c2346c02b8cfb1a1602740968477083e03cc68381391a0a028c3eb8d128147346c20f83fb0a3e14942dd803b16720864687904319fe410468084e919410196029800300c2346c68586751a3d0186029806480af000c02b805380a601a4531405381460324036808300d601bc076851f0a4a13a41ae8367050e04b406387d700a639940308dbd09a22c42029c053025a107c21b8d6d1a9237d4734808b0162232c73740c7818e39942158e4a818f106420f8e50814703241b3851f06ba14940b8806f00da01ac041828709d22c245498dad1b5209b46ae4091816e18ba03ec06707d501ce033819a80cb000c075809c80c32bd470d405781ba027202ac0e7044900a60b98175116622d40134003825a00a40018055261224b46d2405580fe0154082807501de015c001802900aa041403c812d125a17ac28f852500c21b5c275840c80c310cc8354055800604b43eb80eb22f1000e0328029025a015c1b3817306ba05d403080f100060f6c48d91c3050e1f4474d8911004e014c03c80eb06ba0d9c1438e9b121e244c04087450e86194c94b86630a52147c28b85251aaa38148d28e9f1b8d000e096805700520184078892d000601942de8e4b00aa041400e801b00a602043a2874322d6194c03e80731bea41d4737860b0bce192c327820104ca18bc13b81f280fb147c00185170a5214940968057005201844968e4b00aa352403280f1020a014c0408745233e067c1488743252e194c1e8836706ba35b40f2808b1cde0a3458282711bea031c10a8077116236ec095873280ab04b40b7817508c6037c0608d6d04b2015403e8dd680c3019400180610cee3992030c06101ba0f6c014891b0122016402a8d6081230d741ed802912360d9c143806502ea05cc0518027037e23a40308057025a49dc2f5864f0121028e0308057025a49dc1ed8029123601941b3835d00a601e403a82870146024426b821f026e00c404087430ca619dc3f641379b72056471a40a38bd6497a048c0910cca39443f6803109bd02460b781751bca396c01788ed010208fc3a280c122d648da030c02900ca000c082806100a60074732891b00f201d46de87a102b238f2030c10500fe2bf4082800300ca015c09680b10cca39ba001c057012200ac0168003172234cc95d884e800704b402b8029012203c40178031000601942de8137000237541ec846701ba028c079847700c237346f281c10bda182c32582010c5d04de096805700520244018806502de05d412c81390182119c2e98df101e603746b540f1805e00c40b78175125a30fc6ea846308f9024602d8029025a05bc0ba80f1012204dc496846301be030411f825901021d0c8f68b0711da35ac8cc8e5a826f0244078805b07f601940148057025a04dc09c80dd01021d0c8f68b0702be081c33791991cf9057e02d80810e8a45ac096816f02ea47d420285dd047e03042248467246a396a09cc21509ad04de06e815f07f647d4103866f026e37e2048c0f1025a015c2de860b012218bc05b86308123015c2f3812d0c1603c402d8065005216f403f836702de0d740ba8139059e02043a2916b0c9e037414391fd060e03043aa844908c60d8c91a83e71abe02442c0840686c70f6433b8e50860f04b4078823f04b203ac1ec806500ae01fc183867701210c1e02d80810e8a467c1fd812d23d223b42c08e51134247d2167c01d241104e62f3860b0b46169409c42018c1608020f2c5e70c160d9c1ae91e7020a006c2de85e7003a182c2d383630a4a079434186930d1e4ae4900863083cb006c2de85e7003a28ca0afc5dd0bca3812078c05b01021d0c329810500ae01fc09680b102be03bc03980710fda45148f6865300b638146e385e501e1057e0968057020a02c402d80810e86194c03280290b7a24b4072815f0bda016c040874323da41fc5838745233e0fec302821923e648cc6be86d31276379a0afc3fb13fe3a6c75240b1803600742de860b0bce169c325851f06ba1a92032c02900ae04b40328e170162079470d83e5060e38a40af810508260b3a0afc12d00ae00a40328e1701621f5c0af4307825a0f940f2802900ca385c05885dd060d104e2f4801b003a386c2de83550a3e0d7428b860b0b4e049c2bf86d70d6a15e41e791d087cb00ac23d8d40860f1f4c8fa42cf9c62178402d808123ea1d0c23b91ed1ac601c416741e5825a00a40328e170162015c496815f9c2600c402d84b1010102c620e842324f90196032807902b636b2032c05707b600a448d817502e6009c096810524ee384c21981bf1b9e16ec23d807f08262324112806520820792032c51f0a4a1b5c2754029801a041402480651c2610cc0068105008a01946c680471b9e015c096802907ca12ca014c06502be385c00681050052015c0968de9016238a48de80dd1ac502c62f5800d016204120afc00d020a01140328d8d008e373c09680570b7a016c0af8e0f07ca0c1c6f48e29123e066c6b143e58432))) (q (q (ReplayFast.packedGroup 6 0x21fa6d4c3a7075e31726d2c23106f21cb243fc29f064e21fa6d1c37d0df508b62c585c90459368619382c6856f1e4439682b7049928ce36286de84f71db43b8872d0f2e0a74519827a817b075405e48ef872a23ba6cec3250bc1366e1ca836c9b331c9c5994d9786720c62680c3251a01363613984c89b0f096c30585c90c5d35761bd8d5d19f535f604a84468f870f0c378817122b61f0c8b64d798d7a48e26bbd25909610bf619382fc8f87188c3e14d738132096a3d4c37b02d61e8c3d484c90e7e14242584d6fa2ce12c23b3c29f0ecd02f605e825a9adb0edc6a64d0786f633ec8b38d0690730ab418c456187521584357813510712c2e1df859b0b42192c59d42af8de60abc1b645618ac22c2a13ac2750e1935ae30b86850df50b1614f83250589359e0858a7a9ac715c491c4139872a04e26b0c1bf0382089a6afc337079d1ce62a587389abb04346504d5b8c7e2f8a6acc39d074631726aacd49025935463908cc89a93153c6a44d4d86820f3a6a5c38b0e05352631386990dfd351e2a791550e0618843138f749a8b2bbc3908ac49a830ec419a83ce9a7b17ac2d34d3986a20c6a69bc69b0dfd1e0e3908c2c82870eec0a143e5a56e1e0c1f24d2d853e1d9c1f24809875e15a41d981f9066a34b43b9883b079e0d441a9831910120a22696c335075e15a442f8191018604a469682068f6b0ec435f87b49a67454c5cc4d31874e1eac3b582f9031a07b406182869a5b0d841804d27864a3172691c721150d090612084c88f830e9432085610f8107a62e481e886170c2c1434d1f85560db268dc6910b6907a602081e89a1f170c12f4d0b8d0a1b7a680cd010f95341e08692ce8d3f1a7c34885d69a0b16fc3554d01a5ea0f2267fc69f0dc933ee1bd853b021a05f267cc03f023914e61d3853899ef30dc67ac72118b933ce0278f8099e304ec2b182fd240e0642162c3c9229a0b12677c7a70edd32868b382c6920f1a7c2d3468d8a820e0c48381588d130f7c1ec84be8b071a342c186888baf191c2eb4c3f801a047a5eac2e300960b820f3c1e70e012f462b483af03212e5e1c886a90a961c1a42fc3af10bd275e505863f13ad20fe41f8b32972314640d040a9847602a41964b65873a0f225b0c4fd19152cf609a813115d12cee0e181c105112ce6856904d04963cfa58ad20705f12c462e4863096171abc3864529854a1a84349852896130e148c84b0787224a82582c54923512bf68ad855302de4abc3e1860b0e292be62a791550c421f0a447c3bb111d2bd61de92c2954f0b7c2e682e28b670a942d94a938462286a3aec53d0c321bea0f3c2e10b92079a0b3c76f0eba059a116c227045a01b48c04a63807e047a128c78304a128ce0f68318943f15c40d041438ae2050c0d04a1b8c861b324ffc1ed0449241e3b489068f2705ac3b3424f8eca1e4c127493b8a7624ea4d0c53b06ea24ee084817c8f871bbc16687150ae617bc3e1491f9fe20f3a48dc3f92556012412d49138b32167c32546a7871a1a9c3148700921f0e0c89f4747894a1adc349874686770cec1e7490790621bea478ceef0df23baa476c06b028d23ae1b0825a91d31eac3af48cb854a1afc18c48c983be057a45dd13d04121c4245ac06d04191bae1e086ea91631afc166488f8d8a050c18d487f82620bf208cc54d0231213e2b491da907f0ca4592468ba4061a2a41ac1290321209e1ba8373146d208e3fd8178902717bc36848098d5a18ec38647fd83a6097a375c6490c8e1baa3f6c6bf029e1c0a3eac69d07d1076635081d905c91f4e8a98cda8f87452c09347b7838a1bb23d0c12906351a96287926a85f70e340ef86a105c102fe05f86a484eb0d2c13a82fa8f1b05cc15391408f071e4c3b2420b818603c208ac0770415043e0878115004d1de62b391da8403127410047598b164a123aac36106a60d9c34b474f86c20d4c170474998aa04cc55d474785521a0a0f3c2e105c6012c0f3473791ee23ec2d3473385521a4c8e4472f8a7a150453746ed854e009a375c38d2282456c15485a68d9b454c1d592c48d4b15440c445d38d9a174a34bd15b1ec60db233dc3a1073a2aea337c39f073a2efa309c13b0319178689b83c88bbb01241fc4119823206222ebc6490b4d174e36485a68b6f1f141e445b387760db229cc13b0ac6064229bc1d9045914a62d384df040a0c62270c2a508f9137e35c86c30b4d0d162a883448147106c05144d780be232a268c37f25d112e6213893a89670de495240bb8b9602ea258c37b20c911f61c6912088f701c43db446580b24a72231c05f2495116e1bf83e483cb0e440f2415987060562209c0671d4900e601c8b3c880f17c4270440580d6485206fc5c901bd01962e5806487d7013c7be43e98aa64b821f3c04f22e50f9629f92f886c714fc3fd92f8868f41e43eb825a860f045c0c443058a7204241c1817c860307e490b42ff8ada0ef438940bb87e2154405d42cf8d46130a148c35b069e097213bc56302660642103c3b90eb1080621f85370a19079634e870083370a24146808f0f05057e1c6904505c105662a0817e827318b48aa41378ace1c4c387839b0c7641cc0c9412d8d7649ba078c3c3143d037e023825903d5031e22d84650a5502c62e281f48147175c2d792210062203c406916b23da0fa427b8304813b0c041a382fe80f7) (ReplayFast.packedGroup 6 0x9bc74685ef0ca9182637a86f3037e0f642e785a681b708841098dff043a1bd41b4852706d614741af85150a4606fc1ed8f371cae182474a85f50b9a12fc74884af09de00dc6a780db050e35d41368bd28c130884109821d1e6e395c1e883db1bfe390437a86f306be1bc41b281bf0d5a178c17783191e42169c2d485c90b9a3a2474886790c123a34359878984ca1952359cdff05de178c03781f10f121fdc93a86b28c1309bc304880a9e4337fc177836906be17c47904f3787b637fc72086f506d2149c379836b0a3a0d7c28a8365037e173c2fa85a71d2a0c642f882ef1e430a24746826f177501f6137807c9def3bdc3308d7a9def47b432991351c0e46646fb4ed99cd6395c20e8d209cc316bc2d68e609da7172c74f4ed1867a4642754c5af0836488259fc5e70be608a2598c5d90bfd2ca61d08371053e0f2470587c486170d841854a93818a2a4a375c6f10dd520661c8854725411fd603592688f0f00d412293070ea21d4c2c0877f20c11d4623193070ea21e1a3ecc8bd11820c9445b477d805e02022c1c059010111a63fa84d8839b17949024053a1da1064871403b80a62ca423486030b8216f42e186d70da61f640e6803b21f6107c0769102807710648779071223e43141e3803b0e3213f459b86bd166107363ec8053165217042e186d70da619ac3368f63103242dc82790bf0df20aec0e685830ef9073682781cd167d206620c905121921be401d47d98bd2414c029cb2908d2180c2e085bd0b8616342d486d70da617a43ec8ef71eba206420c8ea91da200ec79b80531da53b46768865900a63b62754cf110cb2014c790403b807612bc15d8ea9246520662f486d30dae16a42c685c30b82180c2348b290b7a1f6477b8f5d0cda3b8a2c1c8190a06160a7aec4270866059432c90e100a643a277bcef7086605948734ef79dee3c7476b8f01095e0aec01d85832406073a3eccf751eba3bdc78087190e4e106459b8f0d0d7e471c58f87d91d960bb476f4f5d886605947ae4f759eea109c21987190e4e1be459b90ff0d7a10327bac7190e4e1be459b8f050d7a10648378f109ec74b9c85384190a2642a27a0d0e108663bca59fc0e91e812ca6234860316523d8c30185bd0da62d0437f85470e562cfa7b1c4690c061c9c5944f5da1d61be48734f379dee196477c4ee19dc610647724ed39de210647794ed19da210647694ed58ad6444275fc54323be12fa751c549097d11a630185c10b7a3a8c75f84691da930fe00c8c3e923f0e1c48f4ed58c063a8c38c8725167e2d7435e84fd16a93afe0da8ebf0c321c643928b3f16ba125435e8b55093241bc5a583fd22293afe3928b469d471b4c2de8603036a3a8c5a08b5b09f22d5c35e871f16bd2c0630e8b009d53480c2c14ea5870a397c1e74469892e1514234857e9d470e2c3804e9f8a8644e274dd2f70c5e1bd483b4e97921e49640c84e938962496413b4d559a6e0b343108d549d1f0f043884e8b8bd61032743c6212439286e0628a1a9d0b0dec0be4195875e0652734ce69086a10a485a48cb8666232a6f2c3951bc9184e1d386128e5f14cc3974b3b86f64bba203c079080d16161b380030c2e0d54130419b9676066a02ec05d0b093a061bc92a286c70dfc1b14e7d8a0a140463242af82e60aba464c5bf119139ee36284e69cef14142808ca89ceb0dfc0bf49dd89f213fc4ee4e738b960fe2737c3a104ed39b603c91768bbb119c2ee4e69a17210748614e659dd23b8c20d8ee49cc70dfc0be4e5f86b20d3c1704e5b81f6047a725c1bf1c9539662a9870682330e3c08c41138946044a0a8c4a302a13956154904a8b6705c42d94e5186ea05fa725c1c304b9390e30b80029c7f091c1228f5c9c7b16fc2e182e094fb140453e4c838a0213ec6414cdf8a0213ec66f4e398a6a14c42978a6c9c5306fc7144e3587ea004c2d34e318a72260a089c2a7022538b683c8e2c94e314cc29a853114e138b626082dd097d1c5e1a787169c5307041124a8b8b8e0fc22eec5c70bb920e65458a908d930ef436488389c4b1dac8ed46eda2b61bb41b64a8d8a0a2f62545ca8d05262a2a70fcee102c23f0a70dd2590a71382e1d5816d1c15241e348890695f30f0c57c4d378a9634da127c09f0c3a093c22d43a387460e8457743e5813e18741f24e17835e292a158c17105620682709c3e925324aba707c5c50c6533be14f837b020e213c67782c2962b0ebc0988b15109d382e3b587ab0992063413982f89c0b0a7c6d24b3d8b7a171436e4749967a1d2243fc3a710fd38062de91629bfb0ce40fc8ddd040d37e62e686aa9beb17240f54df18c021b8a158c2b106d9076619f81d89bd315342604afd878605bc378839715f90c3e1e188b1051e0532158c30f056134061ce8d009bcf1a1c0868ebe9bcb18a434c87009bc30aec15c8fce95f305c4378915b15f10ac607e82b08d03308427b8c2485631a041584ddf853e33c61d38cf09baf05ac0b68a189a63152c25f47c184621f0205fc393017d0c1e0988d30817315341c980b9060d37560c492b304b5373e3428d5c9acf041c6b3416782ce06426e5c6c50291371e1c58d5f8762357a6e2c29f1ab937061c587389b7b0dc41634dbb8096096a405c1bb101607c26d6cdad190936e677484251dc936b608582c68cff099c17c45f58bea19fa43fc76f0f5e)) (q (ReplayFast.packedGroup 6 0x23c214819700b24a9c334800500fa48842d6867508ce076c741408f80f6194c406878522d6001403e80f305a2023c30440f381e60b4612c8e61087a2cc212cc6f30dde0b5c2e686ab095607bc3398e1483df16bc21a926081e703cc0cbc67304b103ce58185cf06d20d5c28a8523237e207c261826101e5023e0478675032d023e70e8e670be207ba03dc059000a01f403d843b086a10a419f808f1c2a076c70e408fa26a41d404781db1c9e00e472e41db809e0f9a047ce7f1cce0b446b8404f809e0da41ab808e80f7001403d86730bb2016470a85af172a17fa03dc00500fa182403d81db0be2197471541db83b638648a38e2f04b3173c37986ef05ae1aac25e81611b1d076e30485d900b21054175880d102247b491781db1c5617c42f78e191c66475c9128db104b2359423b912f1c3a48f46a141db88ca3594408922f00b2020401580dd1a8501ee02c800520ea076c03d86751cfd119e2e786f50dde0b5c0e98e9d1aae119c31b407b800a01ec13286f10ca1076e02c90750c12013c002807d043e19a40ed85ef125a3a620edc66900b241d430484750be2076a23acb031d31076e304807b04ca1bc432885fa81e70b541f340398dea0da41af86f10be20b441438654800b01f410f80050072370a047d23d125a098201cc21f000e056c690400580fa0ce419f821f1bfe001c6908e23011e395c01880050866160c1ed80071a42016437a86f3037e1d143a1916b0ca641d474685f10b4e00e42d481db1b3e498407b8ff8800b348472b80311bfe39ac76c80f30bca00c402c86f10b061d0c32991ed03e6073413284cb000a0c4474a40f39bfe01647118ea71d19023e711860907ce023c2f786631d19023e6ff81cb1cd6182402780591c460da41ab85fb011e353c130892d1cf2108c95380f30e8635d412cd1ed039a132c939408f839639ac30485d1009e0f640df80eb00b2388c3788e79084603cc6ba8071011e009c07b8d9f005a02043a18653245a07ca0e5c6091c4617c474681cb1a9e09643c441cb8c1217c47468e2306d20d5c04c82611606199473c407d800e08ac30081bf0b8610240e5807d000e1bd437986090b4e11e403984751c3111e623c841d0dde1bc44da8719137511e670a835706be0f3c03984848397072c03e8007037e34842e186010c12102437a86f30b4e01cc686847586ae0d7c1e7848488131bd437983db1a790b4e2f5822a80fb01f471b860903961804720407d800e08ac0038d1105a638ec20e8def06d20d7c37881bf0b86384420485e705123914137807d0c7e2f6a204ce111bde1bd41b486f306be169c20482891c8a09bc48a44098de2244a169c6f50de606fc1ed81cb1c82170c69e41cb800e17f4115407380e634542138e4e80e710642198d18800f072c0038073086210dc0768e528397072c30485f1000e01cc21b80ed042738740f7c6611cfd072e039800701da109421b8e6680e7001c10e8213044239046ff8e2300e639ac03385e5039607bc17582ef1d2a0b4c2c585ef1d1a41d43c587df081201841b483570a2a148c20c841f1cae39e48df81d1103e130c13086a307cd1026265840908ea1aca169c6090832395a0f7ce6b06be0d940f783190d86182472b84170d6507be7358e231bfe0da41af80ed1cf203841438d7504da11dc5de41cb8442388c10e8e41078e08841098dff043a39046e182ed06be0da41b2831701c20a1c7118d7504da0d5c1e78bb880e7088471182131bfe08740e5807301c237fc7208dc305da0d941af831706d20a1c06d80ed03dd036e37a86f101b5072e11082131bfe087472086f506d20d7c3788365238e3a5418c82ef0396038414380ed01b607be73c8d751d1a11e45de41cb8442388c1098dff00e709bc1368e8d05a235d2003c22100e6001c0f78e6a800f01cc11080070ca6084c6ff8e2323da1bc403385e50826460c0e6907508c6099417581cb0996001474641ef80e608840038653043a39041098dff1c4613946e186f30de2177c6ba826d00be118c0f7920b0ba20bac1698e948bbf0884109821d00e6388c1ed80070ca639046ff86f50a4e0dac28e8515037e0b4474685df04de07c43e682ef0bea3a523e6ce8d1c4617243c4c65b1d11139637a86f100c63fcc17690750ba207bc3c48e8c85a7139436841cb843a072c0708d688397001c329920b01c235fa039c213043a001c339807281b717c432a40738ca60d7c1b28deb1c22176403983191c660bbc905918303e2017c70c8d650de20b446228e2b0c8a30f2039c6531c220b4c6d891ed00e6471c70c40738de2104c8c181cd04ca0bac26580051c5601cc0708d64800f08741098221037e203406d8e231bd638440e58e330bb21f7471786f51f56385400388011c4e17bc0e88e2b0cbe38720e5c5d90bfe001c2d78e271c2a18240e88e1d24fe065e32f8e190be238aa06dc7cd043a084c110835f06ca19cc7208dff01b639ac03381cb0d5a1ffc177920b0632370c40b878b0fbe0734265814b032e35d423b86b381da39e201cc6f50de606fc30485a71cae173401c8e9083970884109821d0ce61f3406d8e6b037e3a54359880b0bde1fdc0e5480b9bfe3a340398f771aea038c73c41cb8dea1bcc2d38e4106d20d5c1af83cf078e072c48647f7844219cc2e4866d1d111ace1108e95042637fc37a86f104ca) (q (ReplayFast.packedGroup 6 0xf6c1ec82eb21f210dc87b42eb884a107c880405387b60f64029841f21c10b562b5857e84b303b403942158f3e0a6a0e6c073003a0054043418787b60f647b9407380e60f641ed8427030e05947a0418787b20f6c03982130b22166430282150dae0d0412c84fd0a0607340c389e284b31cac27c82d48427109c21e843321f1072e20c84251dfd061e34d8310811f0e1c8c840738396061c10a83d907b601cc2cf859907ba0f7c20c8259011e0d7c34d854f05d614ac2b782130c9613fc4eb8f0e86bf0f6c0e58187083210c478586d3042a13f428281cc85a31c7c3928a1105a227e20e6c3db07be27cc50284e70e3215bc505408f86be023a0e5c187042a167c2c883db039a132c20c84f905d6072c18889c70c5e281430c8f0c86bf085424c431187b20f7c698421393c61c7c4f641cd830e08542cf859107b60f641ef8419039a0bac0e584bf0a9618bc1888f0c839b16441ed818708323c4410a859f07b20f7c10981cb097e143c2a581cd0c5e3c3437c8a050e3e2842109c187095e0854109418787b2061c77142eb93ba27cc27a89e2830f0bac1ec83db1df6109477f8215030e1b4c78384cf06be27cc4ee8dc10e4a27e21afc3d90b3e16641ed83df09ce15bc32586631e05061e28181868623270c30c89f8830f08540c382138a0a278a0c3c2eb0b2216641ec83db1df6109477f8605011e08542cf8025002a0f7c6e081cb098a12fc31781871e0203ac08e8eab05660924282821285d70f64771808f042a14144c787270532281447d813909310b564c3871f13360b462b781cc842b0f641ed8073011e085420c84271a2607c2167c4311e1509661ed83d92612345a10ac08f07b20f6c03982151a2e07c210ac08f07b20f6c039930903e30f741ef857d0af614aa047c08f07b60f640f842138b3e16642c885a30e6e1ff44a741f183e23bec20f8efc83e310ac20c8f08811f10cc04741ef870e35b20edc3851da107361ed83df11e9072e2a48688832f040c48740f38fce115206dc6f10ada452a051c6850c2e0264346408f87b60f6421c842721ed01f62c585950c6501ee0858107144101a658c81091439016e02d802f11b9019e7348e6480cb13048f084c2809f1a8c171402d805a1eca01cd23b0071001e37a85e70de2192a002c007000a1bbc3788b4116861c6c38e87b8805b012c933402b8c86190465340098dea1bbc31740078012001c01591bf00e500ae0048007005a00ac00285c30c0a179c02780651a52198c6864065883a39743318e14809f39c43318e18805b00b4015800525764acc30485e90dbd00b60048007000a00b46798072805b145429182ce805700ac00480071db234847358423009e39e2015c007001247c401584290836019468a402b800e00248f88d191cce10d40278e4e8013001c076800901da00b400380050c120d7c1b4806900da0a1c03586f10ca200ac7338e190cca39c2015c35f06d20a1c37886510056019c6d88dbf0cca3722033c51d06be0da414386f10ca206841b2852300ce388c6b28deb1c5617a419084f11479019e378865100ce37ec3328e0680cf1474378865106be06840338d710cca35ea033c6f10ca214741af83650a4609b40338e8d1cfe17a423b832109e22672033c26d08fe2c32015c42104250026004842b0832399a004ce4f083e394a003c00700ce001400440078056001c21e8e57000e00140e583ea80cf00ac68a80071a4210dc032cd1d009f001402783ea805b00147bc402b8862001400384331a4200260378f78800f06fc2e18408800b001491d80070012001410881651c75001e0048005000e48ec68c4009800a085410880090b9a1b92004c0070012001410a8211005606fc6888d0d0dea1bcc1ab835f079e0f1c4bc91bb0b4d00ae0028215000e00242128d208013001410a8009042205947204009800a08440b286731c2100160048005000e34240158df300fa37ac01680a31bed00b61ed86f50a4e0dac28e8515037e00b470685f50b9219a4701402d886a16bc01886f30dde17545c48263101e362c8b582d503de13bc2558df91c1100ae0048deb000a00ac6fb86090be2019a015c0091bd6001401586751bf500ae00480051bd6001c684842907f6182403d802b005a34fc6c5846100ca382440a880d23da0c4470685ef01ca3bda03dc009000a37ac0038d090c1212e470685ef00cf19847034009800a01f4003807b067e00240cb8d1500ce47c40ed8d1c80cf01ec0038005011e20343298d0d0012346403390751a52104c13280db0bde34bc9128d030bb244d467e80f305d647b43ad81cc832f01ec0038d0d000a023c40686530012346403390751a52104c13280db0bde34bc8f6841b2485036e37a86f10ca9002603d8007000a023c40686530bb21bd437981bf07b6065c0f885f101b618242d382651a2a17340f98009095e34aa0f8c07b000e34a468686610009065e03d800700fa001419f836906ae10c421b8d151a3a173c40f877b07cd03ce0f8918304ca09bc68c80db1a51023e03d8007011e345468680050cea19a468e8b031a49023e003807b1a1a00147548d190cc200e4694407b800a01f403d878522d603cc12c800501e63984002807b0ca620340478429244103ce002808f085201ec329880d00fa065c07991471c5d03ce03e800500f61e2c9178653101a) (ReplayFast.packedGroup 6 0x245408e82c10382070c0e2816305da0db41cd8327065224cc1d983b5076e24044418955026215a44278f9f0ee60bbc41d8fa104de1c32176cd8b05da3612160c0130036008c0b8816f122a047418b8147123a253c1608883026236cc0b18d808583008c00d8171062e051c0e081bf12f237b46e98db31b220bdc1608e491c8e1b4c6b04979838206fc4bc82b91b4e0bb46e649799b120bb46c0494f80460c5c009816f122a04741ae88531262041c6c8832b079e256248ec023002605bc08e8845116e22f408383271b210c5e1ae81710382006c01181c5062d24560098023038a06fc17082df0d46047a489c1c5037e4b1c498490d82de1bbc1cb915a920f465c27648fb91be041c42448dd8e3a2362468c55d0ad2159c66d48cb8e461c745004317862e23166e58318917f2544195899085fb0a7c17e48b9864a377a25dc5d3097522d61928dc490f7124487a484783f246d230fc17302ea009c30f92f090430a340fa8286902f072c77d4815854a4a4a243c3fd090d204624f8787229213aa407c23d1d0d1e7635d86491d1d1b2e3ce87128d8f1b2c36385a681b708d406d480d846a45ec06dc28722b2036c12d44bf8986208425f480b8ade1c3a3ffc553255e0fa43cf8e0e8f37151c2b5857f1a6e1a6c74f903d009a24b220ac56d0a8e1c4c3ce918a84af00bc02c879b0829095612a825706d91fde2a18ebf0afe146441084c28fbf1f7c38c872116691f7e5af8727166d1f762b6865085e30bc4176908e8f9b406c17790008a2f1c0c28785170e26456c09647b78f6e1ee6395872516691ede6cc8b5a83cf1a740f3479f872a23bc6f2916d0c46169a3cec5ef22da182c09342ff8d7e0bfa03ac075081d1e2e30585f10b4d1e263c48f5f0cda3d2a3c4c6590cc63d223c3c56b1bb518362e58706812718340498446802b00547bd477d802a35523bdc0151c691d6e00a87b68ddb0054376410f802a043a3aac015120d1cde00a8d468a53005429445d7802a175a34fc0150d3d1bae00a86ea8d2f005434b4711802a1d522e9c0150ba5066e00a819a825b005409641f5802a07d2058c0150161137e00a84de8e0b00548be46cd802a49e2359c01524191a5600a91fc8d1b005434a4689802a1c12093c015024d169e00a85a6804f00540134675a33a00343ab46658ade1af43874661a33e4ab231bc04307e5119600284651ba2350c1258e268c1317b410d88b48bff01643be45fb9b4a1f1a2c8d17f066218e2232c0050b2211946f14591848e09146a94465849234ea0bdc17b0c8618fc5f6417b99ae19045f0407b821205ea034c07b00d10d961b28b5309f62d421b2c501030f13dc5aa41859906007206dc0150b9207d2029c011244d009606b81b6803b321427b8c8a802b014c00e81ab034600541b2401d804a00742c8402580a6009406d8365036e11940c28739030d014e06d80528beb042473145e5877e3eba00ac01d004a00540c345e18ada1c3a2efc3b707b51746059825a80a7014c1b245cf86fe24ea2d6c3af04ed168e1c58d4c8b3f0edc3884025836a0d9438f80248b33092c12290cc8b23036c1b2405380a614044d44583867a1a74752444f9e4a113c7d245818aa61a6c293c1230311148e2f08e6e8a2b43cc871841b21d913fe86590b708364302204c3850811061e0c38a110e52266a0c3c723030d0f961bf83e487b70e2c1e742d18c3a1342012c0db06ca014c4dd801d85a20f0c14782d111620b441e185730b3e1664012801d029a068438a80d70c9d0b4600e802509fe051c1ed82d10e5613ec4c344ff85a2167c2cc8025003a0ef435f828f0e22052432783df0e5623121efc33925b50f6e1ed83df0ade1af427844af8faa06da168c3b7099e0edc25783cf071613ec16844af876e009400e828f029213a40d7834111a221ec45f884711720e9c29a8e9287b30f140db4015804a00541ec83df0a961a6c25744f9872a45b227ac63b090113be1e1828e89d30ef419b86bf1a72357a272c385076e12f2267c385097b0cf41e744af8ff204742634499852608c4242c0c50d9911662488458823302d408c447f8ff2047a23cc3b7051d11d60988fa2809f0f3c1ac804e88cf154405a818888cb0f641ef8de888c7154c0758461872e0622204c32f1ee10d7e1c2835e87d7153c58343dd8d3a0dae1c882e286cb014c4d7435f854a0cbc17142eb87620c5a14dc33f03a60b920c7c0c3031d07c61de88ca81b7014c06d81b512f1036e029829b003a24742be81f101b61bbc4dd871d13690a6e02987270e4226d44dd82598a8e1f8210ac56b09d10736862905104963d0a0c3c71b132901ce1ad825a80a709641ed805305d61064218842b2225014e02980730536106421581cd0442061c2dd83db2182086c84d80e101ce3e5410a8f56853707341af83d907b60a6c03990b504364254110818721ee03840738f8f1ea2328c246878686bf0f641ed829b00e642d410d90950442061c029858107b60f6407080e71f1e3d4410ac26d048a0854830429b80e60f6420f81cd0436425c2f283d9083e01cc0e690b70436425c110818707b2014c03980e101ce3e447a9826d08c609143ce829a80a709640294311a18610c485a405380e60f6c0298419086210ac88981cd044643b41e390c080a701cc0e682eb07b60f641118053078e42d420f90b685d7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd5c25e40c986de23f2014c0130386006c0e2802100520e2c486836d0006041430b9155018100a601480c9049223f41c2808d06df1c9447b42498052092406442eb8c3618744e440c98386006c0e280c906d909261c2836f011a186c42d42478c3625b20b4c1690496092482d41699e76091c7a6402985d6004c0e1801b038a0db41e781050c3e02640b4816f02e2004c00d8341066e0cf443c884511ae22b401488bd116e0dfc373815904620eac3b3436f80060dbc8ad43cd81ae0a1a1c4d063215a09147a7436f87120e141b783cd0d5e1a1404688690ef61a1c438477b90b6150437d882f0e7e12c2357c6af0b42164c04686310ef621a64a887251295216e50087cb8a0a26c23bdc013004606fc08e81070e3b3f4c7f782bb1f711abe43881b50d0f1c9443642eb838206fc34388d7071221142a08385116e0f340d481b510f2234c258855d0ebe1dac8ed82eb11791a1e1e6822489a7070c0e283871c96390c1b644ab876a0e2c8ad447592661c844aa444d93221c644cb42eb8382006c01181c50762231417544238d5e33c2175c1c1038a0baa179c59b0036465a046c08d036206d4211810705e5108e0ce885705db1c9c438408d836206d40d5808d0046004c08e82ed10ca108c43484fd10b50bb60d881b5035602340118013023a0674226899112fe222c487875f0ed6108c176898305fe09dc1d78996889b1c9c4f2842313ea13f44d844238a8616842cd85930b4a15ac24f857f0982125c3bd441d8a8615fa179c19d12661c9c4a8408d833a008c009811d0b36006c046885710e213dc38e886910ea0bfc35e8147120d02360468933110626843af876b05e624c48ed856712810bce0ce895105fe1c744aa408d8b2616940ce84ab0d560dec67d875f0ec21cfc3b587ab0f8e0bcc34388bf132222941d08e6f079227d404686c50dbe0ce446b408d914a0e841bd816b0382006c011814712da04c414f91db0f96360c7cf818d069a159c2f1808d08990bce2c985a5033a12ac355801b00460bcc0a38fa9083a04c445a888a883b06744ac872712d90bce67d84f70ebe1dac009801b05fe0bcc4c889831116265c3628bd10dbe056c19c80871bcd0bce1958fd706720b0646e88d684eb09d41608fe1085e3f6a160c41d08463f7213aceb71d6a105c75c419d83620672133c16d0ace099a0cec19d0026008c08e82f308ea134c44881b512fe11d4083832b058211d44d385930026125c1fc80ed04ea3f442198eb2858309641604275838206fc13a80ed0db208a446748918a0613dc1bd893b0ebe1dac0da889d04ea039434289a312ea22d48a9895d1122244244ec5470afe09642aa856b13f6476c4b389d110be454c061892311230ee497844d38046004c08e847509a6219223ac54708e9134e281885a85e7008c009811d0356151c179889908eb1a6c261827523bd0bce281889085db38c44ac42c18e4227a215fc323126206641c5831684cf10fc940419d8a8e004c01182bf0afe14640ce89450d364b94907419d833a099a15fc19d128e09d434d84f7128906762a38013004615ac2bf8275033a1a6c09142758a8e16842c986ff2482125c31942738d3644e2133c4f7128d0676009819d128a140c49b419d8a8e34dc34d84c5098624b48ef4199858224541338273126606648ad86f10dde0afc4aa419984ea099c48a8273126621441768023002604741e189550dd20efc480839d06ea05ac0e08199033a11d44a2810913423ef47d18f650ebe0bcc6c644758e720afe38e895084eb245413382ed0046004c08e81c3003606fc0a3888302623e8c7fb81611d86039c805825b1e5e091447d4273922a099c42882ed0046004c08e82c10386006c0e2827306da0ed41db8147110625540988fa30212251439c871912a109ce13986ef12a21bc448e895484e7006c0118147110604c46db426785da008c0098915023a0b04139827510ae099c8ad86f10dde21d4438871b036a21b2133c29f0382006c01181bf07360ed41d983b7028e2104425887502da04c442786e91f46400c7fb876d057e1cb4133900a84eb09cc17680230582070c00d81c504ea0db4390887507860f040a38841109604c46da8297165109d637886ef10ea1c74438427383860b040e280230026245408e82ed020e36541b681c11f7a0dec0b5829f003609d423a8273028e3e8c098813505ee22a44a7889c84e70e6c0e08fbd1b260efc1e1819d125e3d94139826d0e5a134a23ac475076a0f0c4cb44758036008c0a38fa3026222a41db888a84eb041c0118013122a047417681c3058207146ca836d0736364c1bd816b053e166c2d287090e4209d423a8d07121e1c6c3af87630ed613243d3884f058e1a144c3889911423a7c36886de930f07044c78fbc84eb0bb40118013122a04740838d9303823ef40e182c1038a36541b6872107360dec0b5829f0e72261c34287030a5a151c258875f0ed620cc3d584c9109e09d44c7c3b5077e067448482731ec909d61cd81c11f7a006c0118147111622847d183b30ab60bdc13a8880930f0dec083829f058e35743d1897f0ed60ed4427889888eb006c0118991076a051c23a88a492f315bc6bc494f8d7a3f62176c023122a0b0400d82ed028e0c5c1da915b0dde1bc418b832712aa254448ec1ad0e36252a18bc327065224ca176c0230026) (ReplayFast.packedGroup 6 0x1dac29c81f112d905fe4e4853f06ea070c0df8d7302fd091e0b4838d038606fc05b825a83330cc44234169819223f414c89f50036008c17f814d12da0ca409a900b024b0cfc46b40c98e420492014c593038216940df8029033205a40d181b1067e0ce436c822901ce092435580c9048e008428289748193008c00d81470042262c4d588cb140e25e40644249872e0922175c55d23b5067614983c882d305a40cc868500520c8c010833f06721a6c0ce8857126625646e2897e833b00840cc8029067e1b5404681b7059a0bac0ce850313550bae01481990daa008419f808d036e0b340b4869b033a277a0b4c029067e008401481990d0a0bac1cc808d036e06040b442eb8646238c42b8991067e0ce41bf8541126625642588107053e32820c0c171030109061498362836709e41389086833300a4010833f0672023412088e3126625644c58379053e06cc44581a310ae05ac59d873f05b6242411883a5069a1ba40cc899685b707040e183bf079906ce4c5818b036e0fa40d94241804200a419f808d048206dc1f48247057f1c9c50042478e521f2a120c029067e02340cc819d039b1c84503419d8e4614144db41998382006c01181bf061e0b3407886d701c208a20c0c6f10786456a07ac55308c1032628284fd13dd00a66b08e29004207040e181bf01c2032407a8029050e0efc72f83c1011a06dc1f4844d02d3232c092c727141903d66b08e290192039c07080ed0b42164c0e081c301ea421479f90ab1f0a022c26b90af024a18c4319854f0e060d3c14388ae824b19ac85640f59ac238a406480e101da00842d085930382004c01181c5037e03d4318863307d2153c3818b07069e043408e8d970d7e1b140198de108e9043618b824081eb358471480c901c203b407380210dbe03d447181990d7e1c8447f40f59ac238a42c98013037e03d4289882d251607342a4846f0a3615fc08690cd1f1a15e423b89d2821b34dc08682470652186c4c8410d837e38a42d0859b03862bd451982070c9a00cc125878881eb38a40e281bf08da03d40b482eb03ca06741f4810d036e22c44478033057611d2086c181057d03d686d90572176433421580f48193038407680e7004216842c981c10026070c0e281bf0da6043406489150d3a1a8c16d834f0c624a2c143831908da00a4092819905d63f2c82b90bb219a10ac821419991c60ca44704125837e2ce485390ab0856239a064c01b020a00842d0859b0382071404681b7059a2c2c014864d01921bbc0cc834f0dfa0c6409282f1030219648564181862e0602178c1bf11be0afc59c41258046004c08e81bf215e049415f41998b42166c585864d0046004c08e81c3038a06fc1b683bb033224c448289710c820492064c5a11616008401485930c620e64064801b020a070c0e281bf1672119418b836d07760906498818186562562086c0e101da039c01085a10b2607040e1801b004607140df81b1034604341a78397071e0a1c18c86310052051c0c0893111c225641958b38821b043412482410191092600980230b01090601085a10b2606fc318834505d60e2443488bf06561c944c5410d804216842c981c5037e0b7c34e92950c620d14064810d131606ce3928990821b0bac14c90bb219a1cac393842b196900a601488db05322422014c295052e238a010c021067a0434014834f076209020c0c18103661f3480541b385ee0bc48424181a1660bc480d410d805200841d883b712e20acc1a7833d122625b438d896903662452010c10d00520ed40c083b3110221f40108883076221e4011801b028e0a541da83b1110e0c9c0e083cb210a358480590b105ee1b4c8594181830200a41db83b112e20d3c1e58241835e06620c0c02100520ecc0c088db07620ecc48289010dd205b41da801b0046051c09882410eda2f42120c3b107662414193829f06f20e6c3d2872d09660f2c805418183021d84374816d00520ec41cd8241049223f47028950849302343b08dc1035e09244a5886d19f6277a124c7610dd205b4014839b097a09247028944849314bc34385f510a109064b689311b82259467d81af10a5060601483b10eda454c30f8962824b41647e682b9215d008601483b307620edc1da839b0042043447e8a0d12a222944b6868712510436086802907660ec41db839b0dce04940b6855d0302255447f8971125e0df4118829f0e5a1db48ed41818e360432092c10d00520edc1da871b11510436046802907660ec41db83b5073623dc50388a112d22494343894a8183150425840218d0a0fa4009802100520d3c381854f018214b40118dc1024a0ecc1d883b7076a0e6c25e824112aa25c4454892f139a21d44f48379053e05b41188181013e04343af8d35099109060118013024a09044418931127a214404f82491ce9090637483790482225444c8887110221040c0829f04621e4a120c3790dd205b41208865124225944de82311a5909060b683790dd206fc120890512be214c1188181013e04343af8fbb1e4d09060b683790dd206fc14f86871096245c67d810d013e1d7c79382411e511a1e14f816d0dd2369430fc76d109d12f601483b1076e0ed447f88df10fa2384479884906af33ec124c75f0ed6213a014c02906ae0d04124808d0dde1bc446b836f91b21c6c469435780520d5c1e742498052)) (q (ReplayFast.packedGroup 6 0x1ca44cc40d38e521c6c44682cd1331033e06980cf00451b1e39589808d73279c38d89ea8d5f21646e088728d570914161462d808649221b5c33306d511560d7898c81e7115407981b509eb25dc27e898488ab03cc1e983d5036a11544cc862d035622344be85670d3e242c36792d312b618ec27a469f8756120a34ac6cf12b518b60da80f308af25dc249897c88ab03cc0da89770c5a25ec24a81b501e618b44bd86e907a20f5c1ea81b103562164446816b0a7e15a43df87bd0fce1d7c22a845708b612c430b809911ca24d43fe88c28c5b15142b584cd892e15fa16ac441004d07de487854103ed03ce07981b105aa06ac266862d0fc21a544e7462d81e618b2266c49709991a5624b82d51372140c27e89eb09a627f216ac0f305aa18b62a18545133e140c4df42d58e1218b416a87090d2a13f439089fc8d2b1c844dc462d81e6125c3164693a2be4bcc34a44cd81e6133444b468b881a103c2c5800d07e91a1e2b487bc81e706c407944f58902463c8ed40f381e6112426640f3835603cc0d8884281e71a1c0d58727114e224c24a881905fe2214444839d01e51336393872109ea272c43089cf0a8e15b440c82ff127e2584192829f099a2704147834f0e721c0c6e789be899b0bb445c82970d5a133448c44f58e420e8427a8a0f10ee26e424a881901e6255a27ac3a10ada13d434589b3092a0bfc4b789d907a60f542b3848312560f04968828f0c7627dc240918f0a711a2e29f868b0d261a7c40c890312720f0414784fd12911a7e1d080f38a7e0f441ea84b10d1a1d9433680f28d270e8414b84830d1a20644a1468d86ea0cac3fd84b08907031424144f58742217424a82ff10aa15b41e983d510c604c42b38483032203143b8884d0e7a13d4968468b892a12444d246898782070a343c1ab0e4222aa326c13508ed18b639089ce8beb151c2bf45d7872e070a241c3d307aa159c24181928ba705b41eb83d50a1a1dd40c845a787221a743f6425785ee095a0c1c1831b76048a1b5c2a506d50bf625888e905f916061ea83d70f75137e1dc92d68977188401344ab94be1c6453044759c7e12aa226c06f044649a20afc60103a644cc23a815f04721a4c013441588be2a2a1e6c3b9066a4b5a16dc3b70716153c16d43cb879632dc3928cb887971c7c38c8cb486df06ac56a433181ae0a2a18bc68b039d004e00985f48407004c101430f8026160216dc01307950b0600983cc857f004c2264293802612ea12ac0130f1507c600986c6839b004c3cf41c580261ffa0e1c0130829005600980148383004c3be410f8026043a0dfc0130ea906b60098736834f004c12a41818026175a0b4c0130d3d04b600985d2824f004c096410d8026137a064c0130e09024600986cc811b004c400406380261a3202ac0130d1100a60098126804f004c2d340238026009a010c06324a9006e0ab81611d81004e01180130052070c0df80210036096c1ca82be8037008402a802301ba006c0e64055802600a40e181bf0689008e0f8808d002600a41c680908043004c0e081bf062e0d0402a4013804223040648013004605a446b81ab03460b044228181072a0e4445882db116e0d0c086811d020e3f0a0b4c0211182032437b8729034e234a010c0c9004205a41c388d7030206b41b740c981921bbc0e288c106620edc0da88d90e3e234a0e2c1c5061e1cac46941c590f20e841e280c9038606fc4868345115a0dcc0d882c107820ef445987d505261f641e487c50ed6454c46640c991ae071446080c90e5206c446940c9838a230446b80c90e52234a0e2c8d7038606fc010838704ba185c00181c5036a0dba16dc8ad11820a4c16d88b2862f070c0df928f00410c3e0f880c88037006c011830f036d0bb61b88316839b0bb40e6898a85830b0446942bf8c5a0afc4c5430f861e03c2316c7250e5626420d3c1a70191187e1df83888beb1d542a687052271082689e82090e1d07760ee875a808308ac02082268ba301743bb42ad8d720ab418d45a5807633fa2d0c3971cb1166e10b80868b330b5c7d94593802200340a6402da39a0874016458182e61b342c2452d95321c9c5484203877208d414382030dde0e5429686cd02e6347a296c3950dde0ee411a858523722032255c5991e890b161b882c484ab0ccc2554005800a095203dc53b00f5072e21381ca86170d641854529852a2a4a269c54305a909ce2a5827288bb150c81e40098b7a00220cac56903290da61ad83688127117404942b786f20ada25ec3790f810b161ce82c489670e4c6ea44ab877214a2254c32719dd11de1b88d00845b16f411644758b7a2322232c3950f85118619b87b486d30da4388444d8ade1b1c38943cd8ade0e2c1db83cb8d96474a1dac3950c5a42920e2c1c3038a1bc41db836c87131bbc6cd434d87820db21a2c3930ba102462d08593038606fc12d80911c950cc62698020862f0e846ce853885e70c9414f8dbc85e30c941b142ed8e561c7c4cb42c18e462362124c4a91f39091e1dc832083e32064046416982e21bbc255412586ea14fc0be40c9824a03240468915069e1c9c1478721141904960b480c9024a0234199833f11ba006c01184ef028e0bcc2764125824a02320bfd2cb0afd05a6064808d067e1af416040c98e4e02344fa80c905da07040b4838d03022294123817f0ebe) (ReplayFast.packedGroup 6 0x10fc06281368f871cac3e0c71f0e4a32523dfc49f1e650f7634e83dd17aa47723dad22923b91e7e32281e48f27127c2738079247109ce24f854b072a1a6c13991d520da3a823c5c49f0ade1af44bc878990161df68a484e68a5f14d42978a588ef7358c0dfc6c1037d1dde6328a5319f62fea30fc2350c3d0f4e0218fb6865b0e5434c83d281570cb405580228b7708e4130434d8de208d41a642578bc616ec12b45878c2235f20a2c587231504fe0a2813f00451d9e28887da865b0cb4011475b8db60b643714253812e094c222832e8a4f144425385268eab14142808cac8e7f0ca41958bf8837f127c0df832f07da3a8a196c6b306591a0e19c8224894b1294341473d803e129c7ce473795921c6c56347358e3e1c94578472d80320034091471182de08d40c180f907111c1638f8ce08dfb1a141794247840a091a37bc62102191b46195810710451b3634292408b6f1dac1b8832b0b6d1b2e1ca87388d8f14fc34646b99bca049a35bc1271d1d1abe15580228d2b0e5c1f48d49035a1a3c34a469f9bca0734477869583021aec74746878a5231ea33fc6b5030119163148623004d17de3908ce88ba71cac2e944e186721a7427045d38e3e323a2d0c5f70da116062d281268ab315742ac45778aee16022c4c71f150515662ac8adc81771c7c5ac400b8176002a2c0c0bb0b1115de05d87348ab702ec40345338ace123a286c1311d2d13d61c38d5e891f0e9c098848b82123a5a244c3d518f5120e38d8729191d11a63928cea88af496459d43df8ace334a1ebc76d0ede1cb43d7867e87ab159c1aa43d1872a070a027c33d009d0d5632180c522a6463c43d42bf8ab6123c21f9153018a191483941f790fe476a0a6c0fd00ee05320d2c5ef24be0792096c56f069e0d548c592f3057d034e2a580630dfd02ee1ef83d108ae034c09686b907aa283c1eb86e70176034c29a88ab0aba07dc0d28103020e255c1afc6a306bd0f5e0d483de87ab115c06983df0e3611a43b480d301762cec4a983d707aa4bb43b6840912de06a442788a688d302ec069853502d60f5c1ea86e90ab6143222bc3df1b820f44069812d0e3e27aa1efc3d107be034c38f899887a30f7c1e88479051e11a41cd83c108ae242c241897c87a30f7c069872509ea12241e886cc891313ec06943d19b820f42235c0b1063911a623c84ef11190f7e39580d2865f1b0435b8026825b140406940f3820609ca069c0f301a62634096872114110bc630b8d3685270cbc58441f7817605ac1eb83d503ed034e079812d1412034c38c8a0281a703cc0698dc113c1034e05d80f30a7604b450486e901a61d7c0d488a30ad20ebc18285d3140604c46e3896a81a703cc0968a090a66034a096c0f3025a27841ef84f713e1082e03e925e825b03cc1058a031b82263439c839511f20a641a7869b06a247242a58b07129a34dc1ef89f101760a4c45183a105da25ac35f922313aa14a4493812d0302271459e832306c50a4e079820b140637044c68739072a23e414c854b160e253405d81c1116227144b5839d05e104b62a587030dfe0d443138621025a0a4c2da818087bf1af42b780f30e260d3c1e0892707be03cc16688a30416280c381854f138a03cc4ea84910d3d0f7e07983df13c202ec35e856f0e260edc4c686cf12d6082c5018685116a1a744a643df81e61af42b78713069e082c39c8a0287a718a4383420b81e627541e983c30ae61c4c8c586ad0d7a18ec10589f087a703cc45189d501e60f4c4c683a101761504373816b07ae0f542b387bb0ba61db48a98927078204a4079828f13e204ec4b586bf07be23521e9c0bb0a821bdc373816b01e60f5c1e983d508f227c423488a30ac61ef43df87bb0ebe1cf43b689d502b214e48a9809912d6249c57a86bf066e488c0a7808f0a3618ec47c848108b6122c4e2846b107a11ba13fc643075609fa234c0f308f227c438a82cd0c761ab44ea820b81761504373816b07ae0f4c1ea855f0f7e11a439e812904161222234c0bb0a821b9c0b583d707a60f5423440d38352228a05dc0f30176034c4f08503135914ce0b683d707aa1ba43434455872602cc0c440d381e602ec4378455017603cc06987271405118e11c82371f39034e07980bb25ca21ba05dc0bb0a0213ec433886b093e034c43b847912f22164231872910e5118e2a5869b160e12fa069c0bb0a02219c391871b0d5d02ee05d8581035e1c8c28089808177160405d850113d502ee06985810d2a02ec0f883d18a0213ec4ed41f1a55e0fa42e281f10c1619920f8c1f1057e202c1e08afa81770e5c2318afd07d21c4405d855d02da0fa434283d107ae0f4c1ea8e4d0aee15e43de90f70fe203ac07a8103096a14cc363446388c60e5c2d080bb0e0a03d2231c46307a20f4c37e44638d9615bc2a9846303462c1c35e812315ea48a427646fd8af243da365c56f094e23d234aca0f13ce13cc34a458181a616049728a0f09f61a5639586cc8b03034c97287230df914ce28084fb13d611e44ed41a587ae0f54455897302da47048ed40d38e3614cc27d81a51156227c23c86bd01a506960d2871b0d96069427d83c3051e1ca44c245338e521574373853302da16043b681af133213ec8ed869513091c4644f84f311351686026929524921682382c5dd0b411bf60d789928d9b27dc23c89928d97))) (q (q (ReplayFast.packedGroup 6 0xffe1ff84010aed00165cb86a90c1e0b84002918c8a9749642e742d18e560b4222bc32b06e20f220cec373073e0672168c2d10346115a168c755009e152c2e984fb05a1152e433875508ae013c2a545d389f6296a2a5c5d308ca152c64148678eaa219602784d08f831c9452f47558352115e22b87c1035e013c3aa47c188ae013c0d784d189f614c222bc7050aea134422b81b685a32dfc1688c7a88af013c3e0845710ca13ec50b486589f62a8c1688adc88af13ec02787c1076e370443084cf08ad21861c58af50fda488c287869924ca4b323e0c7c109f61b2c2808ae28f8313ec1db85170d9613d422bc4570a0229e222bc50118a2307c22b82ea89a31c142688f228a631c9464644d1809e13ec1db84d1021e1c9454082d11745134642e853109ea133c3e0925909a121763928aea8f8315748ed82be89a31c942684705809e1f042e9c4fb0a02174c6e0870490031c7c62c47c1809e13ec234c71f08d11d3e27d874e8eab4b94641474f8a0a319a391c04f09f6370473b46c18a0a32c204ec329013918ae14c8a9c8a2f0e34378869d03ca379431185168b0f04c439b44d1950212c4613436b8b660ccc307918d0e9d0b8e34e836a857f1c9462b410f8e4a335206dc32b05c5013e395804f25ba036c15f810e85c70ca45fa42bf81b611e438f86c105c504f6277885481b70afc02783bf01ae287c0a0813d0346161c2ba92dd10aa036c315871f0e56187464084d114c1036e8bd8091072a457c06d458783520afa08bc587022e111a0f0c5f3143e04f40a0839522be0782315c71f0e562e12185c71f1001063e0fc92db063204a40c7830a857f013c96e862b057e1f04391872910c24b943aa47c18f824b9473e462f872602cc8ac862f10b30e4c11a80b30fe11c4611a8344822f08f41444111822e0444357c0d101aa008a1c4c389072e1bbc1dc816f0166200c38880f487130ee40b7823504060e2405c80d101aa1aba315cf23057f06bc027872508f20afc42c8dc10e3e18aa42cc71f15e10afe23c82bf0e8e370438f8a7c8e8f1c7c54442bf8766133c23c85310e8e37046e3871f057d1d1e23c83cb8a0a0f2a3a0c131074e1cda09bc29504620eac21f86430e81013e09b8479026e1d1c6e0804f0d651e7e38f872517e51d1e02787470a0a2f6a3a3c71b151a013e0278137035e219a360cdc110b91026583850f0a220cf43a3869d1b820e2c3cf84cf0d820d6436e83dd0bd613c215fc55d0a02314c15f8c22809f04dc23c8137009e0c1638f8dc10ea90b8e3928cca809f0b8c38f813708f2332c0d78a7310ca0eac2ae83051896476c098876d1d2e1d84083804f070a306a182c3b10d8a0cdc6af840906a221b460d404f96760c144878c1b1982040c027425188b6027c12842e385c604dc38f847903522162171c1370e3e157423c82e310de476c3b685050ec2116c0d78a6a90df0eac171886f08f221d2437c55d08f20ec436283371abe06bc1a8831b02520644282876d0ec2116c53542e388f221841d5855d08f221bc439838710e20cf426781af06b20d6c43a91db02621db42828761105629ac1c18e9702b2040c04c82e31ad6098243ac505188921ce2828b8e90e311e40d788710a0a29ac2ae91db0eda1d842828b3b182921c65fc8a5109621d7c3b59153189d21be23c83b109ea1b1419b8d5f081206bc1a88b71147621b618d810702523a5a435c1d30b0521a63af8cfa90cf29c46e08e3890cb06a456d48598a0a2b522d8c5b10852016a0d9c85903663e241378f82822b17cc08a421d843a0002359c50525d50786048864504c2097c11c86b303c2009a431caab0c7e2aba42cd0cf214209b47cd415f867e057a3ecc37b0fb121563e191d083330ee40cc4579864a2ca209bc579026d1f3604b80228e6f041c74b41378e5604dc39b8bcb0e362f343c588568e6f21542808bc50e720d3c14741378e5604da315c50115cd0afe6bb91da826f18ac42c81370e6e218c3e68505057e31b2431cc810e3631fa09bc62b0ade1af44318865026e14043c58c6e90cb14043c58c7890c71e2c432485990b2043c433885910d2218c1cb8739057e2142434cc7707aa320242cc867051e0d3c39c88590d7a15bc09b828f069e1ce442848678c56219c38f8ac890cf18ac147834f0e7221962808ac090c718ac79148618a0a32e2315c72b0c5521762808cc090b7140442d462b8c5614142778c6b0e3631b242dcc890e36321a315c1a30c5521662808c6e8c5718ac38f84ef18ed18ae277862b10a9215e2808bc490ab1c7c5e648538a022962428c50118f118ae277862b0e3e2982315c4ef0c560f9438f8b848c570e5427787390a021c7c644452782122ffa087c71f18ed012e08780f4808f07ac025804701e90fe602183f8868f41e41a3825c855f171417340bd89da139c914849f0a4d02ae11a80bd046a18ac0fd8181055e02aa426c5bd1a1d212e1b081010d6516ee92f85ba909308dc04b45bb8b76193a423c2610fe218ba422c229167e46021e5c5750795210e0218e729083387c0b281631d6120be2c58f34904705cc8cd480d9ec2097a405c1d30e9e4542107d07b041e13b2403cb430e362d02400c72518bd1ffe38f8a9a8ffb14443b3908309cd1fc613085c904b51f6e8f18d048fb30a7c0838da08f9b31d438d8c768f9710f42188efc826f) (ReplayFast.packedGroup 6 0x90c06d8d5107d6153c6ac82991a460aac0be87c681b7064c12182990016001405480da833b05ac0f840db904e29bc624816b073a0ca406d82510791064e121800b104e00140ce8d510a9e2c1c337829903261f1c691817d82d61e0c195810702fa0a7c67a419d833a07d4125819d0a9e07d42b981710532002c37784ef03820b3438a8d49024217bc093925f08821bfc36a86b101e20384420419d848619bc14c800b104e00145378c4917be05ac19480db033a09463e3876113421fe465f424383ea00141218251056e0ab2163c0d703f2081c6fe8331047a4582156c0d7028617dc39082ac856f035c07883bb15f20b341a98315050d09460fa80050016090c2a7825105f20e7c15587c70ec2348c15b89a10ff21c8467242b784a207d4002800b0486153c3c1832b05f20e7c15587c70ec21f143ca823107760a644138d2302d62684083817d053a1c8466d8ce50c8609f40f68d491a6e18840868d9716b90ab627e8cb684a322c40fa424b87222be2121c8b11aa107c6083829f02f9036e5378c1901b631240838457053e07c20fac00b07b107c60be87c68393094455941bd8926121a0c9cd5905320f24390887682fb1e943b0817d02f20b0c16385090496090c15b4191818a190c30992bf243d04be2b183de8257290c2948a7481632c4c2948b4a81530f046a480a9035a0d440588181101e009a058c68f239102a62ca86490d6d02861de86bf0fda0ab4911846b22d9002e005824f00160e5c0028b9303462a9405a80a1174215bc05487d50d7a07c405e40a9801600145c981a3154a02843678ba081430e8413b876b0f8a1a543ea8b6916de012e14b84568017001405881f503461de42a981a307460aac3e2876b001623448ed8cf48017154c1cb81a307460aac3e387c50ed6119c05a88d1032606440618129025e04ac1a482f90152040c14c8177255e0fa430b868500161e0c152804b05b24a4a005c32b0f4a0dcc3dd82cb1d0206f40e4808b00161d3405043498a521c8466d42f98e422fc2155c29908ae1c845838c2c83eb02c40028d5081630a641b98397034602c433d81f508ce040c1558abb06520f243e387a50faa0fa437e8ab285c32ba427b873915c90aae1cb81f508ce040c0d180b10cf60a641b986950faa0fa412886850f760a7c5df8529189907d60d180b10cf60a641b9800515b2312419483c90f8a1dac8ed8567197502c611980b10d9e0e5c2338103077a068c14c83730d2a1f5439c86bf0fda2ab495792231a922acc39686850d1e0e7c0fa82aa81630e5c119846702060ef40d1829906e60e8434a87d50e721afc36787ed255e488c128872d0d0a1a3c05882aba42a1eec14e832084a32ecc2948c1c8467384c9114005800a08cc51b853f049e28dc1ec88b109de0b345ba8ba10d5a0e7409a82fd16de1fe427b8b9a84670014119824f8e422e9a119c39708921ce47098b9b0cca13dc5d04005878a001411987211ab22a1c43c8c5c8467068c2a983c5000a2c1c12782650e42356414c837315de3174616873f02da04c422b829f08ee1f143b587ab23b6063417c850b0ace178c02f84c903e608cc3e7424f85321c846ac8aef18ba30b45f8816d08ae17ec0e2c7c5015b142c7124005838a0eec0b880ad078a1124377824f01ae09441c882a50b661a74199836b000a1c1c1ee850f0341094614c861d06e61c845438c2d0a7e09441a4868c849f1c8454383e517e1071605683c5053207141c882a50d3a0ccc17081c7049e348a0e2c3a305321c8454386c7185902b60d183c50746154c14c8449255e0fa47098b0700fa1a142e2868f038a183c056864d0ef102b61cb816f05320dcc37783b90d2e0a7415580ad01ea040c3c187bb8656453c22b464d8f06115c3e2876b0e421f4c5f843c585320dcc3dd87f3078a13bc16686ad053218741b9864d0ff22224353825106920d8c1948c4c911329fc27b8a7a8c9b0a6430e83730c9a14fc128834906c61a348e7464d949629fc3268a4e90f30ca41b143c586e60a641e287bb0fe606da276c87909d921c64388a4e8fe711243ea83970346384c39c867b0cca1fcc443cae909ee2b923f9c19b0ed61f141e48457239d066e13b819a8f77112445885a70d9e488c70987bb10fa28623ddc299074216dc29f86a70d1a30722dbc3a1149616dc53f47798e422bba0cdcc550ef2334a056c0ad033516de2db8276808f0e5c2a992bd008d0aa61b082a9104112d63b58d32889714fc0b587f30f76112c68584b481e733ec74280f3190922163538c7c91072f24440c3d518f921fe8c7861289db290c51b813714e90956276876704aa45b234fc3c10d3e143c96887130c8e1ae243ecaa50d4e2b7a437cb9919a621bc626487990f20f943538be290f32e641ea8b6890ef349c6164875852e290a439c29716250d8e14c836290e32dd41f28bbe90df386c22d41c38722070a09bc4910ace04da375c5430985108e14f84228bf70e7c192829f0bf60672353c53f0c3a027c22d8fad08b1069638a82cd02e21a9c37581a490db14fc7284867a20210cc78948178426205a430c5f124760a2a406c5c305cd0abe4068361055d1d5635e85e08ba70b4402785d309f61c8e3958c708ba71c8c2e944f589ea21822e9c04f05a213ec3928cc48aef04d40998ab888031004524810b14d910060838109182d)) (q (ReplayFast.packedGroup 6 0xdc414f82c30f461dac36583e90f02007c07d84470a5615548ed8778808f1a7c67a401d808e007461b8c73179202b46498c03064e0a7c320856119160014634850304e63212056c00501b622045624047803a011c60c8bf706522ecc3378005052e02b4525837507921f1c3b0893b0d963082056c1a3009704ac5594047815a00743378005009602c406d8721008d02c60588aac81b70e5437783c30ae60b3435c862304720ac406e8260816328640588ad88097012c056c371003a19bc00281a3016603d408183e90d0a02b45568abb052e0a7c3dd40ad815a2efc5f182f30ace38943d140ad86560dc4050829f05e604c43d180ad1c15028662483d51899012e0c581b6803b0074050804b1792300c6398ac50346297429f810702d619041d686e91d0a1d7c41987e918fa159421f849110f6120438687bd018613540a18c8a8143036c025c721003b00740258c9311622b12025c005072a011c39c88b10d9e221a023ccc9185a2fc4577839f052e068c09b401d800a0e540238c930e721b3c00e4047800a0e541d081790e721b3c0798e6f0eda1dac3b087c50142011c1ba893b1842012c5f240a18d7e053c00280b3014203d20bccbf119b60f5466440a182060e5439c83bd0d7e1b3c3f68af5039a1cb491180f30d0a48c42f98e6f01420c843b68323053a1e946de8680826f1b1c543412b87aa3072079ccd3025e2fa41aa8cc2816314fc14b868c808f21d42db4005800a011c05881a9170102c602381a901620fac09b40b1808e06a40238005180602c406b83bf025631cc2a780a90346324c0798c37064e0a7c63e863f0ac2322c50f8179190a140c63441798d36127c25f40f3800a011c058812b18e602a41638b32816300146018379008e2f2414a8231016231cc2a781a314ba05ac0bc8c37064e0a7c1d2819d0f5220dc3ec868502fa324c3748641097a1324645875f01e6173c2838c850e1a127c35684bf1ac505f62a782cd1a921bfc310812682f300140bc8339166505e600280471162324c5e481850ca222c464981a3075a1ba46018a5d020e05ac118829506f242bc7e681210d36437c15a82bb05e21e3a09bc047000a31cc095c1a303e102c61f281a314b9011e0028137008e2e045528ba7071602c46e0833d0faa2e6c51b812b16ea213c3b687730ec220ec03d9191000a2e040958b7502620794583854f00fa2e4c3ea8a371b822e6c084869d067a2e9c2b483af0dd20e2c5b492190c822bfc2d1870d0b060d6435692ab07ba112c81684ad207d04ae19e83b1054a079a058c005170202c41d9817c81632dbc0028b8116d237045cd8b9922a61db40d7876119f628da023c04702560ecc05885a3152d04ae0588aad02561f545838a190a9e0f9456c412b826e02c45778aad0c820a540238ab31b822b940858651035e04847e640b1808e02c40ed80b1026e08cc6d480471b820cf43ea81e5160e153c03e9219025615a4125884f0eda1dc43b987610f2e20ec1218a43052a08c4320870d04fa0bbc857412b97e22a1c1f28cc8816308cc023838b026e02c41d9812b1b82168c0d783cf064607d42a787030d0a05e45fb8a4b1842152c427417994462c946e28b5282570e2c62e8c2d064e0a7c095854f035e2a1c6e08ce51b9e1c0a095ccc902560d040d78193150d04ae1d983da816308cc023813702f204ac1a080b0825706bc6e08121039219440c2812b020e3f547e68327052a2efa125c8711891079e1c585a303cd090e2e7845b197d05e609b81788467371c02341f5968e064c51141858c82356a0bccbf10a52336a023c4af000a04dc6498ac5075e300c1bc8047186e0c9c427876d0ec2061452e8107033a12a41228178830b213c3b687a5053e0c9c1cb83e90e721a146d64047800a2b140c281b7000a011c63e852917922ccc36281f9067237f40708224830b06dc1cb8739030904de002813717020edc0bec5a315fd04de0be83b7099e04da0bec137000a05f45e481f5015231ca0fac0050faa07c64428a5c82fb0014562852918f904de00281370a9e05f45c08aa516de06bc16d8d4b146e155434281f116ea07d48ed41f18716350457f417d826e00142a7817d07160b0417083b7015207c20fac76d0f4a1f620f8c5a3016105f65628c7d0a5202a45e44137800a04dc5c08b93154a2dbc0d78a37232614fc258875f0ed6476c27a8b74826f001409b81f503e205f41db82330486092c1938c488497041c1bf8243197631242b383a7053e476c3b687610f4a06743558178848714fc353886f189a15bc1d3813125b20bf2119c87d15b107d660c86a7183907c600284f502f9064e3538b4a82fb22146394137800a064c0f8817d026e29745378a4f076e13b453a856703ee1ab42cf87130c8e143c9668e0f1a9504de002819302fa07c40d78c73186e384c63e81370ace2f240fb86ad1d1d07c670b8c0283272b140d78a1882fb001411984f514b9036e4418c7280170e741b983c9033a1f1a002c0db049e036c005800501522e4a005c0db049e036c0c98b7516d20a5c1cf800b146e00145c9882702fa0ca41e487c70ec226840e08b9a82fb036c0c98b7516d20a5c00580051726209c55283eb16de0e7c192817d0791064e06d8b69052e093c5b481930b4e2dba0c9c39f08ae1f143b58d3311622a920bec4b50f89036e0058827000a) (q (ReplayFast.packedGroup 6 0x1cac05e804f0326063427d92dd02820a3c1a78739049d013e02780bd8e3e1414636404f8566064c0c692dd0cca1b3c277856f0d7a0a3c1a78739009e153c0d687030be21a1405e852f10a6084c742875f0ec61dac3d3819510ae454c42841958fb22ad205ec0b50179064e395874e831b13ec2ba8855034a4b740c681410e5607c20c6c72b0aea13ec0d2813d032a157442a828f069e1b3c0c986bd0ade21948ed85010eda06343b089790f262cec8bf84670465093e2808bfe84971a9c64042438e4a1c7c617423b853a1e8409b41938e56064a119c72b0f81084e293820b820e042c52c41f58e3e2c720f8c725180906f643f81bc83c30ee496a41bd8abe06f2056c5050159076605781e0825f1574097419d833a2eca0a0c2b3028102ae14180aa83830e941eb4183830604820dfc50f0ff905ce0b9873c834716e418b419b88ea00020ccc1bf10c506363928c86830b0f545bd4171834218aa0a6c1852159046e14b819a82330da430a40d78782145a053c6f107821e341c680b7014e16141a640a7871a08d405b80a703c209843f880d7004501862e9818d05660704030811b0f86046496e872519bd046e0d780618566070403081db1e45034635f8198814f08ec0688443014e025a06bc0d50551033e2ab855880c30acc0e081a901ae05c43fc86a3077e15d409e814d0f86174c08d87150e6606043fc87c3059a00ec0678575029a04f40d1833f03b2018429b41a38ff21ee20b8c5d3056607040d183eb0352035c1df8575029a05c409e80f10e2a1ccc0c0859323ba07643db41e78c3211620e5c8170426072c167411b8a920fbc08d85931722131a0f2c0770451078611a838d1689070627d8140832b1cac8c34141832a07040a081e109ca11a20f0c1390ba505060a0819d038207840c68725174614a408741e183c20b4456b41e187d621720e4c7250e8d07060ca804f08f20fac1e541bf8c86190457041a58e9e1ca43604195833a050439581950a622b0c1f584890e45065602787250e5605c437883eb0d7a15bc147866506ba06542808c8683430a5c14a8a9e833b06740d081a5176a1c6c5db847909f62ec20d2c19d034237042808bae834306743958baa833b06740c684e50f3d06760a08575036e174c08c86b283370a6451441418352066c0a0872b033a1c9460284ef038230042798bfe833b0b445fe419b83520504395871f180d010611380411be905060a0872b0ba606740d4819b0aea04f426840cf81e2044c06741938e4a30e20b8c7c30a9e06820a0c72b032606a438281710e3613ec0a08c8c82e306a464a84fb0906050642d857102e2050437a84411609068658387c2833b02dc1c682cd0e2a17bc2dd419b87221a74380871515f2082a0cacb050f263ff479c41418ae21a8c3bd849f037e1b6c0a0919d09cd064e1f58704831b2c1c2a785d2830f05b409883d7031a09b413492c0830b3f2c15c82bd20ae4b7c86d417d967a458a0bcc3a10a4503f60fc83b906721afc3648dfd25b6137c6cb818101a2035407e86030082008a0a6c8b110a9050e14f83a51b4a11ca09bc3ab225904ae1b48288824f497c2c5916281f711b48db83ed05a903d61a88dd881e703cc3e5886681e710ac21b84391dfd036e03891b1008902c678984251e1102b628184fd19b9007602683f4800b001409c801c814302840b181651d7902867ea81611df1009607b91fe803b00940d48005004a007405081a516661c845ae401b80363e840ad8eb0808f2d846344025800a00940d7801d0ff221ac204818716a50096002801d004a08d40db80b30aa60fa48a884b2804b011c00e800501421a7436583e9015a3514012883f1b5233dc5998d2306ea0f243e287c70ed61d8442789a119c902b634e81e50c462c1c2878de5024e1c3c45786da81430074002869d067e0a6c23e880b054e02cc057847e808f007400280470dde080c40180d5061d011e00e82a5000a0e54270869d06660b8c5ea82fb0d9607941f483dd023e188c00c810d0dba114418e402590e62cca00ec01d004a0ecc2d18b1b004a007400281a9011e0c8c1d985a31b8e370411a81af164a288c54b829f060e21a45a94025800a00740d781a91b8204840238dc7014237046b380250ca202b40588a43155a0d5c5f240b1864e375c058837b01b619047ea8341152d036e1d4829f064e1ba40988569109e07dc1eb870b1f9902c65278a6f143229d432081310ad2031443d918f032902b65f88cc915de0f5466d40259b82359c6eb8dc70bbe11e40f783b70646052c3a488bb004a360c7d08f9f06f6028414f80ad17be2ab45f4853f074e3a4a056c74904d60f5c0cd8a9681432efc0508aba8097003408e40479832012c5d9402594de290c50c83d514e90076002801d046a00946018c73008e297429f869f192602b41018c37064e0a7c05885e5077e18ec143856103c2322a058ca5d158a35dc42740ad94ba030c06b8ac51aee217a023c005046a068c05980f507120d145628103186e071c193829f0d3e324c427876d07d21e9434282c8804b011c002801d0d3e009411a81b702e2179406b83bf0c3e0a1c2f981e1029a068428781cc804b00140128202808f00740028389008e0ca41958bf6808f001434f8389008e1e0c002869f072a02cc8ac8623046a0d140e380f50206154c0d1816f0dde) (ReplayFast.packedGroup 6 0x124421f800308b24a04393834d0fc64b741a2829d0fd21eac17d83a7090204ec26a8302815f0c3c05742cb86ee0e0416142bf9ade1f62149c17d204504ae1e081810255081e2a08e9283d7218482941e38cc640e20d4c3e90aee311a060c1b5011f030404781e3057d030635f80c0811f0cd40fc80c105260ecc1e7808f06a20d4c0d48301040e038411582250b8607ac3628052857f001415d81f9035209f4404846104d1084e2a3800481830cdc0da800501820f3415d859f03c71c6415840c1877206bc149821305020f3c0d481b506a20e2c18c831b03f204a404782bb057e0ab416080cf0a820304083875f0ed21dac4188bd105621b3c02992150c36078c6d1868502fa1c72164c7190595093e1648719049d11ae2358b01169111ae30d861915ed0a061dc913084270a046ee420b8426082c522446987e22a2c306446388c640740ad8ef288c705740b28ec688b7057487844558dd21b9c134444b8c4e12ea157c38d04be0abc12d44458ad617d2221c37f1579104e80f815b1de910260cc8409161a19045a74409818a18fc58b40b1816210e421b841f1e150fb63938330816302c421e84272225029600280a504f90c7e029831e87d73ad475c842d1d750fa62bb813115ad0f7e595832916410f763ac8fb487b70aa439382aa86ff0f54631435786fe0a341d582ee817302e4013423786ce118a052c2ab06ae0f541b24097846e029404b8445108d0f6624f8147245245fc0b984c10b1a0fd21ebc56d0eaa1af4408423986ea1b420a2c56d06b608d411c81450e950f2e206906f0be21782091c49f094e048a1e2c6a31d3d0f0e0768ee48123024442643bb87760b0c14b836a877f001417180fd057504f600283a3077e06a409e84fd05f10efe1df87270352011a1dfc005035204f2171c2e3052e0d921ddc29505320a321d8c33f0dc50eb67708433084e42d21d4cdb9084e10f486143a383560014139872703520b6a15cc005059107160e283a3145d07160e287211475071615c856d15ea0ea45168a3525ba28a408d80bb145620643938a38817704c405d81c50af10ea615c856d15ea28b41d385631cde1dac3e287271472206451581f708ae1ab40b4811a874706d415c439f873e05940b18eae873f3b0c0b08fa283bb00143db40af871a0db437681dd015e073a169c72705f10146048802304be105402841cf86a223aa0a1c40d08220b4a055c0eb0231016e05380aa805f109c01785ff0b7212e402d87450e86467c32981cf0826050c8c1404f8ac604cc2454047809e011a002c04f00090e5e02787488723013c6eb4389809e36a21bfc04f0cf50de60278c5486d7013c5b44365809e2fba1abc04f198d0d560278a848693013c6204345809e30da198c04f18b50c960278c5c8643013c6554317809e3212185c04f19c50c160278cae85fb013c57442fb809e322a17cc04f19cd0bce0278ad085e3013c55942ef809e2b12175c04f13110b8e0278c9085c3013c63942db809e31a216ac04f16dd0b460278c24859f013c60142cd809e30aa165c04f18590b260278ba4858f013c55242c3809e2e02160c04f16350afe0278afe857b013c59242bb809e2d6a15cc04f146d0ade0278a5c856b013c54342b3809e299a158c04f16b90ab60278a228557013c66c42a9809e31f2153c04f14850a960278be88537013c5f1428d809e2f22141c04f183909f60278aec84e7013c65a426b809e2bba134c04f19d909460278bf0849f013c5d34243809e32da119c04f182107d60278bd683e33f747f4841b1fc1073611a8d8722b1072663584fd191a04b6635812d0a06321a0d6c545099904b60278c9109a6013c64881ad08ba127c2a181b114be06ac563856b092e03ac0728c7518fe0f543538bcb170608d42c28e9b04be04648ac85cd22f60a1c0968692835b013c64881b114be15ac0d68c870a86127c0e4849701d631d483c8c7f0d4e2e0c2c28e9b04bd072602781ad190e134c64841ad8a0631aa0d2c369051906562de8fb483271c64646418f8de61bd4013418d97722f0c51f85331789060e1ba87fb134105060a0816882df151c0e6416987821d2a0a0c67f25a504661a78f7e82232f6c64f83d5194d043e85f84331ddd033e0278a968193013c66d40b980c63da205ac39322b102ae1e086f10aa203241e08551016a0e4c22a80b90e2208d48ac811122520a1c055927a81930e4c22a82351046060a009c6bd0ade05bc378849f160a139c22084430f26004c06485f10e2e119a05dc325017502f632381690b021b7a05dc37116c901863ce81190d6d013e02780bd00c202ec18282428177013c05e8305009e033c0d781a9068202ec05e87350392157459d875f0ed60bac18586c5076235040c783510f3e0c6c1d58834819f02f4067806103e9033e02780cf0716357c0d481af017a043c3ff8535020e3a143af876b05d61c7c593410f8e3e289a067c0bd0a0a201a05dc0bd009e13ec234838b00c2033c38281af0a9e16243818b3b0d0a1d8c3d387d91002350405d40cf8e3e30a205ec04f08f20edc05e85a31b8215d41b240bd809e06bc23c84fb017a01840c98b3b0ebe1dac08781410352033c42e91db057e03f40c6410f89f6013c23c81af017a2cec3af876b035221748a9810e83271c94613418d8e4a2d5a0a0c72517d502f63928a80809f))))) (q (q (q (ReplayFast.packedGroup 6 0x99c35e878909d5015612a81b1032e079c05483c104aa01dc1d08055092e018c64b809d0a7e070c14c868d1815018e0cb872703ce02a41e0825500ee0e8402a84970472027c64e8299038630240318c990a761a32031c0a9078209542b6918b0c8e1c4c2f781e7092e070c6048055053201dc1b9823f01a6018c40e832b08ba05e464d423984aa079c24b81970e4e02a41e0807707420154159853f193a0a640e1823918110ace12a81e7092e065c39380a9078201dc1d080551cea1d843e382990d4e32740e184571811079e12a80a90ada01dc1d0805506e606c40cb829925ba0bfc20e8159065205e40c18ca8815301540548721193e095465386a703cd02a612a87210e4e32e41408497088901de390807706de095203bc25503560f0412a8055159a1c9c56980a90bae2b2c353819680ab1c8402a8b8f0e4201dc3938cb880ef09540d881970e420a041ca921b0d0a1a7434d8445182a32b407288b50406056202ac2b304aa15b41e087130d5a015403b8727171a206496e82ff16da0afc5c540778e4e09541e083d10ada1c4c356807718264b7417f8cb1057f22e40ac405584aa2a841e88054856706ac12ac0050e4e09ca102c6df0fb61b8a100cc6118ce08046314125835603340da8c64819b03340da8c61157a0dfc5e040cd903203340da8bfa819b065c29d854719f61d7c3b5812524820cb41ca816f11de06d434f8685157a31b415f84f710be2f440ac8c67018604a4361820504aa0332092c197036a049205cc81925ca002c3cd8281056634dc34d92e5032e002c3cd8281058a319c1d18abd01720ebc7498323064e14fc36f815918c2169437b40b9a5ca1e6c40c8d370d36065c0058281058a319c39c8abd075e3a4c211853f02b2318424b8d490c421fdc08680b901ea17b436d42c5a5ca002c3cd872105010ace3908bfa85030acc1408196856732cc1598cb9058a13dc65642c58486206460a837b1b8249b46368b8f05320cac0bc836e8567090c39381b518d90a060d8824284cf14448ef417f8ad605fa0d4c5470dde03c407981cb0af610342cb8595035103c61f88a8b01e1097620c903084930fac1248fdd08763f7a124c435085e3fa20fdc1fb087a10cc7ef41fb9d7610c475a41a9881e005c00c8248826b06a403481fb04ba2a3c09a8a9484bb04cc0988b22835306a41ef80691f4507ee2278fa683e307ec0f842418296014c0358339010d07ee0fd8fe3082e3f7a0fdc421085a3f6a0f3c1b1032d029e053831083bf231c00241d987aa32920a2c545092e1f8204ec727194901563938ad28017065c12c809d028a125c02a82ff02b20e9440c832903b20a5c005868d0a7e2e1a0eccb6d048230220a2c19700aa0bfc0ac83a510320e549369241028a1a14075825b038e0a5c1948183058a303202ac0550a8e07645bb813908ca110c63041d985fe056402a881917f60a7c1d2854704621ea43ec8685118e1c0c1a8834f23921d2c35d844b07ca318204ec055032e02745e0869f015204965bb8c630d4e318204ec1971032096417f815906ea0e740d5849701ca0ca40ec869f07821a2496e816906a62b3c356828703da02743d687b10f5e1d843b987c9079204945588277181d0496083812505322e1a0ecc329073a20645d68bcf0a7e0d8c15f86cd16c5065e0ef8a6b03ce0acc0ef8a6b05fe05640ec8a6900aa294c0cb8a151032291c05d82ed14824b7453241e783b229a4159805514a60a6414b8a310d3e29020efc1df0e42294a0efc1b5056507661598727036a294a0cbc1ab056505660ac8c31032e1c9c62141cd8efa1d9a0cbc197069206c452681ab156e073424b8c3d18760f543538bbb16e60e5434441cd832e09641a4419782b230c43908c4482b306d41a440f18d32231a06bc3f51da60fca057c8050b96023425b844107e9029e20c84252171025e0cb835e80ef0e3437881d90782029c11a80d70f1a1abc8bd8287012e191c057862f03f6056451280a701ae0f040ec86f10f1a1abc8bd86470c5e076c0da815900ee1c9c52a40778dce029c06b83c103b21bc43c686af22f6191c3178235050e0e3404b80af03b606d40ac81df0ada01dc07881cd01324aa429e872714261864248800304ce126c295854314b2127496e8a5a83bf295c3938a7682b3077c0ec86f107821e343578235050e035c053838d012e02bc0fd8b4d03be076c0da81d90de20f043c686af046a0a1c06b80a7071a025c057807701e20a048bd81cd013205643af87270ed62afc61a853925ba31ea0efc1d90de20f043c686af01ae029c1c6917b039a02640ef854104ba05643b287e703cd097605381db036a08d437883c101ae0e340ec878d0d5e025c057828122f6073404c830103be1c9c619856702b238943af41df83b21bc41e0878d0d5e08d414380d7014e0e3404b80af03f62d2406b81db036a07241e081d90de21e3435780a7071a45ec0e680990a7e21b43b287e701ae076c1e0823503b21bc43c686af014e0e348bd81cd0132116430b825d03be0502180c1db036a029c1c680d707820764378878d0d5e08d41438097015e01dc07881fb0a59076e0ec86f107821e343578235050e035c053838d012e02bc03b80f1050207ec8bd81cd0132191c31781ed0c76076c1ed82bb06021c9c177430187221cbc180872705c10c0637385670c32) (ReplayFast.packedGroup 6 0xbec154809f0f3a0f040548345027a0bbc74786b500c219cc331800b081a0ff40de911b0186180c0d24061800a01ec42a80991d1e1ad4356813d011e1c9c17780a9068a4b7417d813b00b60b0c30d809f000604bc154879d07820e9c16582eb0de2018405183690c6220840958607018607b4309876d0ede1e4441587af0e760c0c1a5829d053e0a84151824d104a0db41678035071e0adc2a0809b0df6068c2dc849d07fe1362051c6030b92089c20880a280c33a3c35a92d10a364364030865d0c06434204cc07b027a023c39382ef01520d141d3805b0586001442a83bb051a02cc332809905f502ce31d807b011e1c9c02d82c3051a08c41dd813d05de02a41a283a70c360b2c0b686e7000a21541548127018a09fc0c885ab0f320bec3b986bd026e0bd406540a9813e01ec047805b05961c9c161813d05de05b4373800510aa0ef491180fd0d7e0aa431d83bb051a0eac11880c50b5609ec11d409f80f6077204cc1910551016e03d81dd000a01ec42a808f0e4e0264146813d05de4b7417d81db059e03f41a283a700b6081c15b405b80f604f4047872705de001442a8099051a4b7417d83450276076c16780b310b202d402d8fb5064e027a052c22d1f69027e332814b2016198c812409980f6023c393813d000a2154132809901660bbc0ee809f068a0aa40628643014a199417d81bd001502961c985bb0bde37c204fc3930d9e488c35f814f0b7606240ff8601063a1014115409980f604f40db408f811e04f4002827d00f621540e481dd013e0b4c099809903b6034415c833102960a640544099800a04f413e809900f6001417181dd014a023a054c329201502960028365027a09f415580a5143602dc1179150813f01ec00281dd10aa0724047813d04fa4b74367828f05c60cc41ac834f06b60ca4098900b013e074c23e915105be1a8c922409f800a01ec42a92dd027a026413e408f827a001413e807b10aa0724166808f25ba1b3c1b282e301760cc2047c07b027a06dc00282cd10aa0724195837104fa0b4c09981790ce6198c33683bf05c60a640a582b920424094811805b032901ee002808f05760d0409e8005011e09f403d83b7015206bc1aa82cd0556159c1e78353070e0ae404f80c106620c9c14f81f7060e1ab43af859f19f602f418540a989ca01ea04cc09f0571023e03d83b7027a023c04c83850675026609e807b011e06bc0028479068207bc05480c115ea488c23084e90aaa101c09381fd0252014c90a80b901920dac16380990389032609e80b90c36053414a82a705360a94083809d1fc902e6178828305aa14a40ce40a980f611e405480b105a102a603d8479027a02a405882fc815304f403d808f08f2052c1cb81ef0682001409780a906f202c627e800a81530c9c0fb900b0d5a19b4149859e811f0edc0d780cf055a11e4267808f025e0b043a082bc811f030404740a38296403c04ec3fd001502661d58736811f488c230811509d101ee05c816d000a115405483871abe01ec04e81af11a2023c38c82bb06620d541558341232204c4193829f06f618fc328836517a20704857408f871209a41928587056901ee0548005067a133c1ad81af00f609a415882b503a6454404780a3123d01ee19e81af099e0d6c05483871abe001405c87190ad20aec198835523b64544047876d01321a8c3b0807b061502a600280b9049e02c426783b3015102c600280b9013a23440648269035e02c415a80c1020e0e242868324819302e4468809d000a1c641d782bb068206bc05883550182041c1988131064e0a7c2548167162a071c03f89fe817304f4002827d0e3209aa058c0050153027c38c80c90a52094204fc2ab0a520d9204ec00505920b3204bc333034e0b9203bc0b1001501560e5800a809f0f8c005c00b009e0b6c04e8c6d00ee319c1eb800b009e0b6c04e8c6d00ee319c2778abd05fe05646328055032e025c635848f0ace318a03bc00b009e027463682db05fe013c0058c6302b2013c00583a3157a14e43b6882b00ee025c6358055032e0e0c22483a70eba1a1430c856302763a5c08187e50eea132c2a086e702d61244908820107c2131463240778016013c6308055032e025c635838305b60274636856d00ee1db43b0893b18ca125c20e40778016013c26582db00ee02a204bc097013e002c02782db00aa049204fc00b009e0b6c04e8c6d092e096204ec00b009e0274633809f09ee319204fc04f0016027a04ec00b009e0b6c04e80a983562af204ec00b009e027404fc0970e3231aa04ec04f001631942b4818b013a056402a8197013e123c635409f809e002c63282db00aa111424b80cc813b013c00583a3157a0b6c02a871918d6206404b87770ebe1dac5e881290b5a049463384970d8a05fa04bc00b009e02e416d408f83a63a9203bc5390b5a056417f8280809f06d40028273009e1c64121404f87460bcc0278159074e01540cb800504e615041db828f060a3a4c2678232809f01540cb800504e615041d182f3011e07d41d5871904861b3c1828e9304ee013c119876d06421d8404b4055835e002c0d882da8057127c74d400b80aa002c015405580ee0e8c02a872717b22b4c0ec8c9c80ef09540a2802b8e4201545ed829707462b54653802b02221c9c24c848519722e3c11783b4801709540d8800a80c7)) (q (ReplayFast.packedGroup 6 0x11c0028519042603ac0728849092e19f432286230a4a002c0d886ef0d96206407886d9024206a40e581fb02e6102c028802303aa01a2047c0110032021a042c39f02ae056c759402f82ca00ba030c06102ae05847644083842613e2040c199026605ea03fc01f0032036203dc1571fd9019e75e81571d9901867d3815b1d71011e1098005072a37943659241027245b40d580471ce617741fc80671235011e0028395008e099c0d592410db2206436581b10242111403980e7239a018412d8339010a020c0a5884a80e703cc0054061800a06c436588192482048410980470db206d41a181ab04b215fc07082030fba018403986771ece10247f540739f8e3f2432f8fcc80c3001440c86cb036201a2023c00510321b2c0d881210272084c1ca916d088a49046f2816f00c206d403980470bd61b4c2f681ab001601ec0f480e704b637740a5813480f701a413a4047836a06c402380739ce617741fc891b0356019e007800d24c603ba023c121008e002c79e80690491011e090804680c300141098601036a0182023c0470015018622288190242002c23480471e7a050a02dc4950015016614b8b0e808f07c4200820b092a13fc1e38514805f0574764401380b6001403d801310aa00bc74786d72446199409e814b072e00c2017c00500f621540098665008e00ba018c0310ce6078a018d0170cba404a017c07b000a0b8c04781dc802701ec0ee805b0646001403d8855027a0cfc19c803100c2004c33b866d005e019c02c92dd06ae0b8c373872705de0b3c146829f06fa061a02cc00502960e5c02c90350b8a3ed422f902b0016468412e4067805e01ec03386db0d5a01cc023c727008d01ce02d80050672018419f813d04fa0b3409781f680cf001403d88550d7a1b6a02cc14b072e40da017c0130cda016c002807b0672018442a813d04321b6436b86030bce088c10f800b005e0164033828f029610341cb84272065019e002807b10aa0f0414883ba80b3032c3848ed71dbe3c740dc85e305ee19e42dc84fd0ab63b2c303814b004e0a3c1ac84a4805f179c3059163032a009c05b81cf23920d3c039401380b6001403d833900c200c442a813d011e1c9c17781310026016436c8223005e23c202cc33f059e0ce4378808120263ba4147856f11da020c1a780f71f92041c08582b7062e119c2a683d88027016c002807b0672018409e808f0e4e0bbc0988031067e215403f8013005e020480992dd245202646fa85c901be3ed403380ef036e01c48bf80be805f182c00286d90dae180c2f3821f1c020654013800b016e073c2528d1b0159004e03f808f0062001403d805b10aa04f4009802f04321b64005810f0df20164845408f80b6001403d833900c20cfc42a813d039209f416682ed01760be496e8364805f004c02d800500f60ce40308031067e215409e8e2121a2020496e828f0d7a435c017908905ee023c0e4827d059a15e41b2408f80f61c9c30d861905860b8405b811880c301ec00283ed068900be19c907b1cd2002a009c07f0062001403d805b067e0ce442a813d005e004c040908925ba1af42b782110be641ec8c0809909e20034809812302a63f22009c07f0672001410c86d90c06422c846806100164a2c1fa86f909fa0be400981b6805f01fc018800500f6016c19f833910aa04f40f680590cd6023c36b802e811f432c11483e7010202ac147408182960e5c809402f80fe0ce419186d90c06087c030928b07ea1524017814b0ade004c89c87930b2100be4bc8397234236bc6d58ff5203200bc8074061809a48a400d405983760ce438490d101361b6436b86030bce087c265828f21b6032c82b83590b7219e42f184a50ab6181c0134031800a01ec02d833f0672215409e85fd0ce619c43338061011e027c866809b218a0a3c35e907b2092032c84587591dd608a42ea8059006242ec1f3881f023100c601885af086a0fdc040409f800a0f7404f807f00ce1f4486040678fa2019a04fc09f0fa20f0a04fcee72182020c7fe408f80c2001404f808f047e049c33986710cce43340768eea813f10a4005409b82960e5c80a408f811e0fec338867300b6026c10e8ee68137001433386730bfa03b47758ecf0c162c440eb8fb500cf117c033800a811f0fec33386710ce617f4002807b00b60ce442a813d038e16c4047828f0d7a15bc1a7835b013625e42788521094e002c04f80a31dd6105403340a3810a020c07180e90f99027e86684ff0c5a3b9a04dc07b00b6001419c813d00c2199c00186710ce617f442a86f1013223b4076800b01fe433427f883d018e0d1a04cc1e51089023e0a58397202a404476081d10016106c80640618cce19cc002807b00b60ce442a813d07821e7496e814b072e4054030823f046a023c80780990422085c7fa85b11d81026611a8673000a01ec02d8671067204f442a92dd072e052c80883c10fd5023e2089213050d018641e900d0016468420d900e80b7001403d8855027a023c39382ef00b60b0c30d809f01520d1404c92dd05520bec09d80610166026c33980a302964052051c0a322c502ce04c800500f62154030808f0e4e02a41a292dd05f60aa41e0809f00b60b0c30d86031c02060400591a10e660ff4167832721dd026e00591a107fa446481882e902f90186047872700f6001442a809925ba) (ReplayFast.packedGroup 6 0x444a0d2d1052206195c88041a3816602ec87b41a182ee0634273417582be05d48ab402b82ee00aa0cec177033904c60988099016e3bc20cec15f02d900ae0b9802a83330444334865b032f446c05a8f1882b3065c0568158832f438c05490ec825b04b405280b3222d04b688d80ad224504ae09586590259040e336810282673e2c05d8f86802704cc0094195835a004a092c1250025031e0638012817f02fc00941939daa004a069c0d30025064610a801280cb0194009415582aa004a079c0f30025036606c8012831b099c009417f82fe004a02cc059002505060a0801282d305a400941898bc2004a0c3c7e10025061617f801283071e1c009418188ba004a0bec259002505e675f801282ef15ac00941738a86004a0b8c56d002505be24b801282db15fc009416b8afa004a0b3c57b0025057e2a2801282b3026487040d780fa417a053c0a701763b8a03ec0d700f9054e269801282a306d4009414f8356004a0a6c1b1002505167ef81572055050e8ec881281ff050c07f90b4828703fc0058ee4827b029c86141398002029404c9068824f04e4093413b816e02b404c8efa827302dc04c8f04826f02b47ac4135826a026405d90ca826b42dc05290b880ab03b402a41338bce18143f7803b0249041e10b92b48207040c08380b321f504c6871800b1de9049e0939106825f4474054910e825b42ec05490c48257431c05490bc8043178c33c8020825304a477e80b521ed04a600580a91e11049e0058f14824b17840b48758824702b404c8efb1d6a48fc0ab8ec482371c9c38c8b850956092c63b4119972e1aa478f411795862dfc3438bc6822b43f405a8f028223044405980a71e19044678b80b52231043e88e80b51e35042e0858f0101763c5a085c00b014e4422084c1091e1a02a47804109801602d487d4107a212040e05d80a9223103fe05a80a91dc503f61a7928281e715ac73d40f181e23e640568f9681e302940598f9481d33e6405d8f9081bf3d4c05d8f5a81b33a7c0a886ea81af007c41740d181a23b3c06b815b1fe9035e06b905501a23b3c05a923f20a1035e06880a71d9d034606b9051015a034206bc0d1014a144c82a40d384ce0852010c02105ee1cc2068c0ed0001033e06780d104e209b480440d19ed609bc7b740cfa002405c13c8f6c819b03343908192819b33ac3938c8e8193085c10c8076818f055437585ef0119031686580ad218502fe02180d680cb150c032400b8866002a05ec435001502ee218800a8173124c00540b78872002a05ac427001502ce212800a815b107c00540ab8836002a054c4190015029e21e800a814b10dc005405980b20f2a051c5c123dd001640c8004813f025408b409b803e18ca00ec5c10039012e00c804a80f3002c1d691430751018e14a8299178d016600981b1002615bc031847900264b742778059051e0d6c075834f00f21d5424b87591f6a098404d83d705fe028a03cc013051e0d3c3aa854704b245b490d8699003e125c932405980260a3c1ae834f25ba1d5402c856f0d7a1e2c04f857f00f2179c457800b0c9e45b43ac861120ba08141118121092e450c00d923f075901e6009856f013e15fc3c592dd0eaa016409084970eb201e204fc0130eaa15bc35e851103990266215800a81271234005405980b2004a042c02f082501662b786bd05fe13bc02c8085037e15fa042c6bd00b21d6c3aa85e7051e0d3c1ac80851c7a181436f82dd0d4613bc96e82ff036203b43da8c3f041e0892042c6bd00b2024c3ad40598ade06b435e847925ba0a3c1ac834f078a0d6c277875510320bfc04c80a5014e1b6c37186a1010a3ed4899883900b206c408d809e814f179c30286a11019029635e847925ba02641e284ef0eaa206417f833f076202940af81b10136028e04f872705320a5c5b5409f825a063414a818516f1026e0d08171155102661e2828f06b60d3c1ac92dd0eaa206417f856f0d7a026417382df0d421b6419f8fb5041244cc04d884308d63f2c065908b21a242ec2f18262813711ac7e581611dd501e600583f1014e17c48cb905300f2006a04cc28f069e0d643aa86bd010a2a9c37185e70c0a08844204085867e0b5c14286da80b31d5435e818b07ae024c36d86a105ae0b64147839b25ba2064199833f064615bc042837500b215fc0bf8545245239cc03980e7055e02640c183c90f8a1c9c3b58be722a6333a04cc299052e2bca02cc49701da002c1f881fb039604247fe807900b2006a042c18b02ee11e40db881906660cfc23c80850259024e96e8755067e179c271408587ae11e458f8b2f091e159c59640478a06002a00fc04701da0e5439c801e80a31abc145401f800a011c2bd8213072a1c0c1098005008e0e5424b8051003e06c4377916d0c2e188c0d58003010a020c40c8120810b1ac422380172361020e042815d073d01461ca8739003e00140d88213072a45b4311862902de206419781210dc621042f386630141007e10983950e060014023857b00a2379404986a9000a011c24b81b104260e543778237068e130404186170c46000c2958447001e007c08e4093800a011c2bd8213000a011c1ca849708d2014400586ef046e0264295916d0c46024c0d580e5088e096c0078017003e166410f81cb081e094c19c81468133011c075858480a3084c1ca916d0a42))) (q (q (ReplayFast.packedGroup 6 0x68c09a806f010e005c8e380f70046022400c80bb224e178c414818b029a477431c85910dc1006601f8003034601bc07b80230112002c72991010bb220a40c5840520a63ff40bb84dd034a05d403e40178006004c00681a300de04d40058017205244040ae913503521e1407390dd233e11c406f40178006004c00681a300de002c09a826d017640d40ae81a901ce437406f8001011600dc2e8819e801b000c289800d002e40a4054902e802f00fc001814f029a47740a98404802702640568013007e005c289800d204e053c0a691dd080a18e40b987be801b000c0ae8159029a088c36c808f0019005e05280990016000c0d1806f01ce3d5404584d71ffa442a009c0a50132002c0018013034604d47ef814500de058c8e390e5221a039c86e85e31eaa04e412280351946024c3a84013802e000c009818d02a9005e056809902ba058c7d2923f1fb5004e05880470006144c0ac82230dae06845a8400b8186000c009800b0032026405280ad213242540378f3102a605340158fbf02c6055c8488017200900ae01f844d23ba42440ae90048033000c0059097017602a484f909b00de3cc40a9814d00323f0401f844d23ba424c0ae90068033000c0b181572126401c00bc14f0446023c20180688017005c84b800b1db9005e04c80b71db5004e0018013247604a2009c013014a0264001806d1e5a011c00b802b0bda086c304800f0c0a417c04784510182061401e858d0b7e02442368097098a053402d8fc51f623cac12280188057068c7ef81450bf2058c08390e4802f000c01f800f0055004e0018013008e005c015d23b0345006e7ee80bb1fd1006601d8b7c802f3cb403680030bda086c304800f0c0a417c0478451018200f401f85bf0122066c26281df16fa1c9c5ce4013800601cc09480ef0822004c0a98131005e058c0b292451d71004e83e86d702fd003e036929a801b05e45314007831a04a4047817701a6139c03587f5028e0c240038fe0801305dc094808f031a034c273806b0fea051c1848fdd000f058c0ac400382de00640b38003000e19d48ce8e8b03021b4c3c940078006053c076801902de001c07f801d0eae006c02980f32451001e001814f02a203b40b3801902e603ac0b780b10012004c0038603013a029c69b90790eae097c007800d22ca0414295849f019a05040318117052e2d9a004c0ed001219b4331810e801303ac001816f01da00c43ab800d020a003c00e80a120f202c4072814f02ce00640b980d700124b8c10c852b096e1a0c36b81890516127c06c817b00ce02d40b08fe6800703b40018055027a19b433986630222065c2e3809c800705340768167003205cc075816f247600ac8d080391ffa127c00b800d00ca4594025852b1c5a04640018585045211aa015c167003205cc0b7807b0052000c03e9197081a005c015849f25c61bbc2954031822a03fa014c07900f600c200cc14d003200a404e816f07e2013c61f8ffd01da029c07f404f809e00640098151005202740b783f101d603b407280cb014e48ec91f80590106194410f86d901fa077c08d81c90e420a645d44019809e05bc01483f101d6006403e80d70136009c30780ed029a02ac09080bd019703fc91f801a817b045491f866300ce056c005902c814302843318840815700148a88634813705bc04d401982de00a41f88019025619b4331812e814f19b40844019809e05bc01483f101d648ec289919d247e17ac00c800d0c0a053408f80830036087c36b866d0cc642047af90a3019640ec78d910f048a095a03cc0d100f64342027c079247602ac027816f00520fc4075810321a23d1c85c80bd014e422422985f101c604cc86981eb04f2011c5ee410380f202ac027816f00520fc406890490cda042a068c07b0cc644aa055c16f00520fc403e80ab00aa02f682980a6815700a404e816f00fa013c1f8807920a6198c78c800b221501e6014816f07e20152027c16f00520fc403c861700fa013c04ec16f1f6a007c93240798cce03b408540318ce6197486c40298052457403c807b0b1600c4027c6730cba436420a90bd017a02ac7769053218d00c6014915d00f201ec018816f009e44ac2e286da809f162c2d4866321ae43442ed870b082a17242e290b901a243540dc8679009e18f42ad84cb013a1034861404f997a013c668407b8cb219b433390d280f305442de85bf03be180c01487de80771c845cf4031805245740b780310076105403c403b836200c601d802922ba162c8299197238e053400c800d023e006c331867300f600c2014c58d0b1605c40b4812523160d3c08182130051040e0b4812501d605c48c5835b069e1fc402c803b02de18d403c8103025501e68a18637033201e20b4c16b0eb206bc06a816f002e459409283c10de205a491d91a1050e0d9c26d41af9ffa05a60d7875902d206c601d8054835f05bc1f9800d1ffa05bc31b9143082a01e43368110827b06bc05a813c835f3b940598ee881e7127c07941a7816205ea08ac663034e02a408a409b8b3a026c2c7405b80b6100207ec0fd234d029e05390b900163ba20d6c47b00c106ae02b81530d15015e8a183f10c6e0fcc2c5805700ed04ee0a7831e825304ec09441a7822a002c78741a3834e02940d141a7834e02b404c90f8834f069c88041a9a1c602ec87941a78152) (ReplayFast.packedGroup 5 0x1e058800d0006001407780010fae34dc00381870013054406640058002000c00281ab033a01d2002c001000601dc2e0814f00260014945804d00a6000c02380b100c202e466640058006004c0a88173000a007c0104005829e006c03f814d0006004c0008011002e0fbc0b980050942395408e8691098500160018001029e004c008801702a2037403b800b0032002401180150002170401385ed0c62001439c860101ea0d0a011c00902a2053c0018013000200440b98621004302c40c380cc8013053c00180010026004406e81730011006e00b8151029e0374001807700260004008800b00320fbc35780d5003603e401082470226005430083428043000c0a880dd00ee00040a7801300220fbc357800b002e006406a801b01f24a542da8e8f01f6112c00ec0b10199006e251800300ee04048e5835906c20a242f6820d0192020a00cc17300021704038814b242a052406d84a3098600642f681f90c09006636c81e0802f05cc06e800300ee00040a780130022002c2f4801700e2052c90a814901b60ee418a84a30512130c11e808c802f000c03b86d7002b02140568462802301dc2e083f5003a004402981ad016e02b475b81571d8d004e000800300ee170406e814f02ee004c0b981830326127c2f48071031e04142958095008a005400883ef24520c4c18a809e802b05dc0b9849f0a560254038813f015e005406c4013800601dc0bb8001032a450a006c00302a5002e2f3815f00021704001800b030e11bc220864a8017000c2f3860b2366009c0b8817d032a163a004c6a502d9001e0b9815f25610006004800b000217ac006881b000d003600485130003002c0008003025203847ca80a91f21002e00480010006026405b800b0252470c756400b815a0264004800101c2144c7c740098002000c0398009013202940708f928013000c039800101c203a2000c00b0186000c000807301de001c04c80b7024602c4001807302520024762815d02621b5c36c8f070042049a003c00300e604a42f5814d01de001c00480850dae1b640bf917702f230fa004c5eb1cda054c9224007800601cc094923f00c10006009800d0002005c00380031fba058c0ab90e32052053c11180090481005e2898000800f02a4009800d0002005c0b1814f02ae000c2898159205e088c0038240802f000c2898fe0800300340098003034604d400d806f02c6055c0d490dd0002006405d8017238e40d200cc00b0006440489a80e70f0a198406f40178006004c0d1806f001a006c0b181a921ba0004005813504da017c05d91270bc6039c0f980df0f0a467c0cf400d8026002c001803f001a)) (q (ReplayFast.packedGroup 4 0x2cc0528673218100260588001000a010c00180e7032a1a94924800b0db61a6c00381710011004600586e30026065428c81710006001407386a50022000402192490b8e147c28e814d02a2002c372810d0d361a8c312860f07320c340204013832a05c40058003000a001c79e80e1002604b400a91d90b420a2c0d3401580161b8a009c007032a05c4005801480230004002804324920534003800b011e021c09d806d0026004400ac1430dc50046008831c802700140038f3d001600040218003025a01440d340118c1617bc0638655102a012a007c06d0b350036014800b800a002c2f380110001002e0008005105a001c0af8043001e000c0c3800b001a0a2c058815117da1c845e3400d81c20012005c00501c209940028003000220b40af8187029e001c00584050146003411180b1011e05440a680cd0ff233e2005c0050002028c416800b0a321ecc0b8800702a21a6c00e4011905a002c0b8851b02be000c8c49046801700040058004801b0014000814f000e3cc4021800f000606cc06780ad0102116a005c1951059001e00281770002001c0018153000a0004021814d001a4a2c012858b0015003624f8e5a8017414c0c84007832a02fa002c0010006001407780490016001c945924f0b1601dc20681770329002e0d5875700ed) (q (ReplayFast.packedGroup 2 0x1c02b83f507a605cc0b6817122ba0032003c009000a000c000804301c2001c07381950d4a49242e38519002200b4019800f00163cf4078814f0892090436a8013002a04dc7ad4015801600140038f3d000603140458035048a4c1c3a687530efe0054056909d206209b402e40158006494c89240138006) (ReplayFast.packedGroup 0 0xc00080050086)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31343 : (runProg 6 (evenMask 217) (s31343,get4 s31343 0) p31343).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 23] [12] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h44 h56 h64 h72 h80 h88 h100 h103 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u76 := (R u12 Z565 12)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31343 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3756,(R Z7320 u88 88),(R u1 Z3 1)⟩,⟨Z972,Z4702,Z972,Z972⟩,⟨Z1783,Z5602,Z1783,Z1783⟩,⟨(R u124 Z2663 124),Z6430,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z4198,Z7557,(R (R Z164 u8 8) u20 20)⟩,⟨Z1187,Z5181,Z1187,Z1187⟩,⟨Z1998,(R Z5731 u103 103),Z1998,Z1998⟩,⟨(R u113 Z2934 113),Z6618,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z455,Z4370,Z7742,Z455⟩,⟨Z1385,(R Z5325 u20 20),Z1385,Z1385⟩,⟨(R u44 (R u12 Z2255 12) 44),Z5966,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨(R Z3206 u128 128),Z6843,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z696,Z4527,Z696,Z696⟩,⟨(R u29 Z1509 29),Z5459,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2490 49),Z6170,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3496,Z7093,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3856,Z7347,(R u65 Z29 65)⟩,⟨Z1031,(R Z5081 u20 20),Z1031,Z1031⟩,⟨Z1824,Z5633,Z1824,Z1824⟩,⟨Z2768,(R Z6471 u88 88),Z2768,Z2768⟩⟩,⟨⟨(R Z269 u8 8),Z4234,Z7608,(R Z269 u8 8)⟩,⟨(R u29 Z1266 29),(R Z5212 u100 100),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2115 109),(R (R Z5762 u100 100) u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2987 124),Z6682,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z508 u76 76),Z4394,Z7789,(R Z508 u76 76)⟩,⟨Z1412,(R Z5354 u20 20),Z1412,Z1412⟩,⟨(R u109 Z2322 109),Z6008,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 (R u56 Z3273 56) 64),Z6878,(R u64 (R u56 Z3273 56) 64),(R u64 (R u56 Z3273 56) 64)⟩⟩,⟨⟨Z776,(R Z4556 u100 100),Z776,Z776⟩,⟨(R u29 Z1556 29),Z5494,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2517 113),Z6214,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3547,(R Z7176 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4122,(R Z7489 u88 88),(R u65 Z64 65)⟩,⟨Z1096,(R Z5105 u100 100),Z1096,Z1096⟩,⟨(R u109 Z1905 109),(R Z5667 u100 100),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2796 56),Z6512,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z298,(R Z4270 u20 20),(R Z7652 u88 88),Z298⟩,⟨Z1327,Z5261,Z1327,Z1327⟩,⟨(R Z2184 u108 108),Z5801,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3033 124),(R Z6767 u88 88),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z556,(R Z4438 u103 103),Z556,Z556⟩,⟨(R u124 Z1457 124),(R (R Z5380 u20 20) u100 100),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 Z2339 45),(R Z6054 u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3339,(R Z6972 u88 88),Z3339,Z3339⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4599,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1594 93),(R Z5532 u100 100),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2551 113),Z6270,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3596,Z7219,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4155,Z7516,(R u1 Z101 1)⟩,⟨(R Z1145 u88 88),Z5147,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1963,(R Z5708 u100 100),Z1963,Z1963⟩,⟨(R u56 Z2847 56),Z6560,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4322,Z7688,(R u80 (R u72 Z384 72) 80)⟩,⟨Z1355,(R Z5291 u103 103),Z1355,Z1355⟩,⟨Z2233,Z5842,Z2233,Z2233⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z6818 u88 88),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4479,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u93 Z1493 93),Z5419,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2394 45),Z6118,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3452,Z7029,Z3452,Z3452⟩⟩,⟨⟨Z928,Z4655,Z928,Z928⟩,⟨Z1712,(R Z5560 u103 103),Z1712,Z1712⟩,⟨(R u49 Z2589 49),Z6382,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3651,Z7257,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3773,Z7328,(R u1 Z11 1)⟩,⟨Z984,Z4707,Z984,Z984⟩,⟨Z1791,(R Z5608 u100 100),Z1791,Z1791⟩,⟨(R u49 Z2682 49),Z6440,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z194,Z4207,(R Z7572 u88 88),Z194⟩,⟨(R Z1196 u88 88),Z5192,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2003,Z5737,Z2003,Z2003⟩,⟨(R Z2969 u60 60),Z6656,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u12 Z472 12),Z4378,Z7754,(R u12 Z472 12)⟩,⟨Z1396,(R (R Z5330 u20 20) u100 100),Z1396,Z1396⟩,⟨(R u45 Z2300 45),Z5980,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3211,Z6848,Z3211,Z3211⟩⟩,⟨⟨Z722,Z4533,Z722,Z722⟩,⟨(R u93 Z1529 93),(R (R Z5465 u100 100) u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2505 49),Z6182,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3503,(R Z7110 u88 88),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z35,Z3868,Z7354,Z35⟩,⟨(R Z1038 u88 88),Z5088,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1828,Z5642,Z1828,Z1828⟩,⟨Z2778,(R Z6478 u88 88),Z2778,Z2778⟩⟩,⟨⟨Z282,Z4250,(R Z7634 u88 88),Z282⟩,⟨(R u93 Z1287 93),Z5224,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2133,(R Z5768 u100 100),Z2133,Z2133⟩,⟨Z2991,Z6694,Z2991,Z2991⟩⟩,⟨⟨Z512,Z4414,Z7810,Z512⟩,⟨(R u12 Z1419 12),(R (R Z5363 u20 20) u100 100),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2326 109),Z6016,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 Z3280 64),(R Z6905 u88 88),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z4564 u100 100),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u29 Z1566 29),Z5508,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2522,Z6242,Z2522,Z2522⟩,⟨Z3569,Z7185,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4130,Z7493,(R u65 Z68 65)⟩,⟨Z1111,Z5118,Z1111,Z1111⟩,⟨Z1924,Z5675,Z1924,Z1924⟩,⟨Z2831,Z6526,Z2831,Z2831⟩⟩,⟨⟨(R Z322 u8 8),(R (R Z4274 u20 20) u100 100),(R Z7657 u88 88),(R Z322 u8 8)⟩,⟨Z1331,Z5267,Z1331,Z1331⟩,⟨(R Z2188 u108 108),Z5810,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3038,Z6771,Z3038,Z3038⟩⟩,⟨⟨(R Z560 u76 76),Z4447,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1474 29),(R Z5388 u20 20),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2360 109),Z6066,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3357,(R Z6977 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z900,Z4614,Z900,Z900⟩,⟨(R Z1627 u16 16),Z5537,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2555 113),Z6280,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3616,(R Z7232 u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4166,Z7525,(R u65 Z115 65)⟩,⟨Z1151,(R Z5155 u100 100),Z1151,Z1151⟩,⟨Z1971,(R Z5712 u100 100),Z1971,Z1971⟩,⟨(R u56 Z2853 56),Z6578,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u72 Z392 72),(R Z4332 u100 100),Z7693,(R u72 Z392 72)⟩,⟨Z1359,Z5298,Z1359,Z1359⟩,⟨(R Z2237 u108 108),Z5856,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6823 u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z618,Z4494,Z618,Z618⟩,⟨(R u93 Z1497 93),Z5426,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2398 45),Z6128,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3458,Z7054,Z3458,Z3458⟩⟩,⟨⟨Z933,Z4670,Z933,Z933⟩,⟨Z1736,Z5572,Z1736,Z1736⟩,⟨(R u113 Z2603 113),(R Z6402 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3680,Z7266,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3799,(R Z7335 u88 88),(R u65 Z21 65)⟩,⟨Z1017,Z4732,Z1017,Z1017⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5612 u100 100),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2719 113),(R Z6452 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4214 u100 100),Z7578,(R u65 Z226 65)⟩,⟨Z1200,(R Z5197 u20 20),Z1200,Z1200⟩,⟨(R u56 Z2033 56),Z5745,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u124 Z2975 124),Z6664,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z492,(R Z4382 u100 100),Z7761,Z492⟩,⟨Z1404,(R Z5334 u20 20),Z1404,Z1404⟩,⟨(R u109 Z2314 109),Z5988,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3259 u128 128),Z6853,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z747 u16 16),Z4546,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1533 93),Z5474,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2509 113),Z6190,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3528,Z7129,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3879,Z7364,(R u1 Z39 1)⟩,⟨(R u29 Z1044 29),(R Z5092 u100 100),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u44 Z1832 44),(R Z5653 u100 100),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2782 u120 120),(R Z6486 u88 88),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u72 Z286 72),(R Z4257 u20 20),(R Z7640 u88 88),(R u72 Z286 72)⟩,⟨Z1304,(R Z5237 u100 100),Z1304,Z1304⟩,⟨(R u44 Z2151 44),(R Z5777 u100 100),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z3020 u60 60),(R Z6752 u88 88),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u12 Z518 12),Z4422,Z7846,(R u12 Z518 12)⟩,⟨Z1441,(R Z5367 u20 20),Z1441,Z1441⟩,⟨(R u45 Z2331 45),Z6030,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3319,Z6946,Z3319,Z3319⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R Z4582 u100 100),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u93 Z1580 93),Z5515,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2526 49),(R Z6248 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3578,Z7205,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z87,Z4138,(R Z7503 u88 88),Z87⟩,⟨Z1119,Z5137,Z1119,Z1119⟩,⟨Z1940,Z5687,Z1940,Z1940⟩,⟨(R (R Z2837 u103 103) u120 120),Z6538,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z329 72),(R Z4292 u20 20),(R Z7673 u88 88),(R u72 Z329 72)⟩,⟨Z1344,(R Z5272 u100 100),Z1344,Z1344⟩,⟨(R u44 Z2198 44),(R Z5822 u103 103),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3051,Z6796,Z3051,Z3051⟩⟩,⟨⟨Z564,Z4462,Z564,Z564⟩,⟨(R u93 Z1485 93),(R Z5397 u20 20),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2364 109),Z6082,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3375,Z6992,Z3375,Z3375⟩⟩,⟨⟨Z908,(R Z4626 u103 103),Z908,Z908⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5543 u100 100) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2575,(R Z6356 u88 88),Z2575,Z2575⟩,⟨Z3635,Z7238,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4182,Z7534,(R u65 Z125 65)⟩,⟨Z1158,Z5163,Z1158,Z1158⟩,⟨Z1975,Z5719,Z1975,Z1975⟩,⟨(R u64 (R u56 Z2857 56) 64),Z6588,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z406,(R Z4340 u103 103),Z7701,Z406⟩,⟨Z1370,Z5312,Z1370,Z1370⟩,⟨Z2241,Z5899,Z2241,Z2241⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6829,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4510,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1501 29),Z5442,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2421 109),Z6140,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3464,Z7082,Z3464,Z3464⟩⟩,⟨⟨(R Z958 u20 20),Z4675,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1759 u100 100),Z5580,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2613 113),Z6410,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3707,Z7285,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3847,(R Z7340 u88 88),(R u65 Z25 65)⟩,⟨Z1024,Z5068,Z1024,Z1024⟩,⟨(R u44 Z1820 44),Z5620,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u56 Z2748 56),(R Z6460 u88 88),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z247,Z4226,Z7591,Z247⟩,⟨(R u56 Z1216 56),(R Z5206 u20 20),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),(R Z5754 u100 100),(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,⟨(R u124 Z2983 124),Z6676,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z504,Z4387,Z7782,Z504⟩,⟨Z1408,(R Z5345 u20 20),Z1408,Z1408⟩,⟨(R u109 Z2318 109),Z5996,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u64 (R u56 Z3266 56) 64),Z6870,(R u64 (R u56 Z3266 56) 64),(R u64 (R u56 Z3266 56) 64)⟩⟩,⟨⟨(R u80 Z756 80),Z4551,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1552,(R Z5483 u103 103),Z1552,Z1552⟩,⟨(R u113 Z2513 113),Z6198,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3542,Z7146,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3883,Z7384,(R u1 Z44 1)⟩,⟨(R u93 Z1077 93),Z5100,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z1836 44),Z5661,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R Z2786 u120 120),Z6498,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z290,(R Z4264 u20 20),(R Z7646 u88 88),Z290⟩,⟨Z1321,Z5249,Z1321,Z1321⟩,⟨Z2171,(R Z5788 u100 100),Z2171,Z2171⟩,⟨(R u124 Z3029 124),Z6756,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z525,(R Z4431 u100 100),Z525,Z525⟩,⟨(R u124 Z1448 124),(R (R (R Z5374 u20 20) u100 100) u103 103),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u45 Z2335 45),Z6046,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3328,Z6951,Z3328,Z3328⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4587 u100 100),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1590 93),Z5521,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2531 49),Z6254,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3591,Z7210,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4147,(R Z7508 u88 88),(R u1 Z91 1)⟩,⟨Z1140,Z5141,Z1140,Z1140⟩,⟨Z1948,Z5697,Z1948,Z1948⟩,⟨(R u64 (R u56 Z2842 56) 64),Z6550,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4310 u20 20),(R Z7678 u88 88),(R Z352 u103 103)⟩,⟨Z1349,Z5280,Z1349,Z1349⟩,⟨Z2215,(R Z5830 u103 103),Z2215,Z2215⟩,⟨(R u124 Z3093 124),Z6802,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u12 Z573 12),Z4470,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1489 93),(R Z5407 u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2384 45),Z6094,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3385,Z7003,Z3385,Z3385⟩⟩,⟨⟨Z924,(R Z4643 u103 103),Z924,Z924⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5549 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2579 49),Z6368,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3644,Z7246,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4190 u20 20),Z7541,(R u65 Z129 65)⟩,⟨Z1167,Z5172,Z1167,Z1167⟩,⟨Z1987,(R Z5725 u103 103),Z1987,Z1987⟩,⟨(R u49 Z2895 49),Z6608,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4351,Z7735,(R u65 Z440 65)⟩,⟨Z1381,(R (R Z5319 u20 20) u103 103),Z1381,Z1381⟩,⟨(R u44 Z2247 44),Z5954,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u64 Z3169 64),Z6835,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4516 u100 100),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1505 29),Z5455,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u64 (R u44 Z2452 44) 64),Z6154,(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,⟨Z3489,Z7086,Z3489,Z3489⟩⟩,⟨⟨Z967,Z4688,Z967,Z967⟩,⟨Z1763,Z5597,Z1763,Z1763⟩,⟨(R u113 Z2617 113),Z6418,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3735,Z7310,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3763,Z7321,(R u1 Z4 1)⟩,⟨Z979,Z4703,Z979,Z979⟩,⟨Z1787,Z5603,Z1787,Z1787⟩,⟨(R u124 Z2669 124),Z6432,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u72 Z173 72),Z4202,Z7559,(R u72 Z173 72)⟩,⟨Z1193,Z5182,Z1193,Z1193⟩,⟨Z1999,Z5732,Z1999,Z1999⟩,⟨Z2942,Z6620,Z2942,Z2942⟩⟩,⟨⟨Z459,Z4371,Z7743,Z459⟩,⟨Z1386,(R Z5327 u20 20),Z1386,Z1386⟩,⟨(R u44 (R u12 Z2257 12) 44),Z5968,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨(R Z3207 u128 128),Z6844,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u80 Z708 80),Z4530,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1510 29),Z5462,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2492 49),Z6171,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3498,Z7099,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3857,Z7348,(R u65 Z31 65)⟩,⟨Z1035,(R Z5083 u20 20),Z1035,Z1035⟩,⟨Z1825,Z5637,Z1825,Z1825⟩,⟨Z2769,(R Z6472 u88 88),Z2769,Z2769⟩⟩,⟨⟨(R Z270 u8 8),Z4235,Z7623,(R Z270 u8 8)⟩,⟨(R u29 Z1267 29),Z5216,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2116 109),(R (R Z5763 u100 100) u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2988 124),Z6683,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z509 u76 76),Z4398,Z7804,(R Z509 u76 76)⟩,⟨Z1413,(R Z5357 u20 20),Z1413,Z1413⟩,⟨(R u109 Z2323 109),Z6010,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 Z3274 64),Z6887,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R (R Z4558 u100 100) u103 103),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u29 Z1557 29),Z5497,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2518 113),Z6218,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3563,Z7177,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4123,Z7490,(R u65 Z65 65)⟩,⟨Z1101,Z5110,Z1101,Z1101⟩,⟨(R u109 Z1906 109),(R Z5670 u100 100),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2797 56),Z6518,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z300,(R Z4271 u20 20),(R Z7654 u88 88),Z300⟩,⟨Z1328,Z5262,Z1328,Z1328⟩,⟨(R Z2185 u108 108),Z5802,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3034 124),Z6768,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z557,(R Z4439 u103 103),Z557,Z557⟩,⟨(R Z1460 u76 76),(R (R Z5381 u20 20) u100 100),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u109 Z2356 109),(R Z6056 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3351,(R Z6973 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4600,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1595 93),(R Z5534 u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2552 113),Z6272,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3613,(R Z7227 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4159 u103 103),Z7517,(R u1 Z102 1)⟩,⟨(R Z1147 u88 88),(R Z5148 u100 100),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1966,(R (R Z5709 u100 100) u103 103),Z1966,Z1966⟩,⟨(R u64 (R u56 Z2849 56) 64),Z6562,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨(R u72 Z386 72),Z4326,Z7689,(R u72 Z386 72)⟩,⟨Z1356,Z5292,Z1356,Z1356⟩,⟨Z2234,Z5845,Z2234,Z2234⟩,⟨(R (R u124 (R Z3103 u108 108) 124) u128 128),(R Z6819 u88 88),(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),(R Z4482 u103 103),(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨(R u93 Z1494 93),(R Z5421 u100 100),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2395 45),(R Z6122 u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3454,Z7039,Z3454,Z3454⟩⟩,⟨⟨Z930,Z4656,Z930,Z930⟩,⟨Z1723,(R Z5561 u103 103),Z1723,Z1723⟩,⟨(R u49 Z2590 49),Z6384,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3671,Z7259,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3774,(R Z7332 u88 88),(R u1 Z18 1)⟩,⟨Z985,Z4708,Z985,Z985⟩,⟨Z1811,(R (R Z5609 u100 100) u103 103),Z1811,Z1811⟩,⟨(R u113 Z2708 113),Z6442,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4210,(R Z7573 u88 88),(R u1 Z195 1)⟩,⟨(R Z1197 u88 88),(R Z5193 u20 20),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2030,Z5738,Z2030,Z2030⟩,⟨(R Z2970 u60 60),Z6658,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u12 Z475 12),Z4379,Z7755,(R u12 Z475 12)⟩,⟨Z1400,(R Z5331 u20 20),Z1400,Z1400⟩,⟨(R u45 Z2304 45),(R Z5982 u88 88),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u64 Z3216 64),Z6850,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z724,Z4534,Z724,Z724⟩,⟨(R u93 Z1530 93),(R Z5467 u100 100),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2506 113),Z6184,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3505,(R Z7112 u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3874,Z7356,(R u1 Z36 1)⟩,⟨(R Z1040 u88 88),Z5089,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u44 Z1829 44),Z5645,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2779,(R Z6480 u88 88),Z2779,Z2779⟩⟩,⟨⟨Z283,Z4251,(R Z7635 u88 88),Z283⟩,⟨(R u93 Z1292 93),(R Z5227 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2136,(R Z5769 u100 100),Z2136,Z2136⟩,⟨Z2997,Z6721,Z2997,Z2997⟩⟩,⟨⟨(R u12 Z513 12),Z4415,Z7833,(R u12 Z513 12)⟩,⟨(R u12 Z1425 12),(R Z5364 u20 20),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2328 109),Z6020,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 (R u56 Z3284 56) 64),Z6907,(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z4570 u100 100),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u29 Z1567 29),Z5510,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2523 49),(R Z6245 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3572,Z7202,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4134,Z7495,(R u65 Z69 65)⟩,⟨Z1114,Z5122,Z1114,Z1114⟩,⟨Z1931,Z5679,Z1931,Z1931⟩,⟨(R (R Z2834 u103 103) u120 120),Z6534,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4276 u20 20) u100 100),(R Z7661 u88 88),(R Z323 u8 8)⟩,⟨Z1333,(R Z5268 u100 100),Z1333,Z1333⟩,⟨Z2189,Z5816,Z2189,Z2189⟩,⟨Z3042,Z6774,Z3042,Z3042⟩⟩,⟨⟨(R Z561 u76 76),Z4450,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1477 29),(R (R Z5392 u20 20) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2361 109),Z6070,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3359,(R Z6978 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R Z904 u20 20),Z4615,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u80 Z1638 80),Z5540,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2556 113),Z6286,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3620,(R Z7233 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4167,Z7529,(R u65 Z116 65)⟩,⟨Z1153,(R Z5156 u100 100),Z1153,Z1153⟩,⟨Z1972,(R Z5715 u100 100),Z1972,Z1972⟩,⟨(R u64 (R u56 Z2854 56) 64),Z6580,(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4334,Z7694,(R u80 (R u72 Z394 72) 80)⟩,⟨Z1360,Z5301,Z1360,Z1360⟩,⟨(R Z2238 u108 108),Z5862,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6824 u88 88),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4495,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1498 93),Z5429,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2409 109),Z6130,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3460,Z7055,Z3460,Z3460⟩⟩,⟨⟨Z934,Z4671,Z934,Z934⟩,⟨Z1737,Z5575,Z1737,Z1737⟩,⟨(R u113 Z2604 113),(R Z6404 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3682,Z7268,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3800,(R Z7337 u88 88),(R u65 Z22 65)⟩,⟨Z1018,Z5062,Z1018,Z1018⟩,⟨(R Z1815 u100 100),(R Z5615 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2720 113),(R Z6454 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4215 u100 100),Z7580,(R u65 Z227 65)⟩,⟨Z1203,(R (R Z5198 u20 20) u100 100),Z1203,Z1203⟩,⟨(R u56 Z2036 56),Z5746,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u124 Z2976 124),Z6666,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z495,(R Z4383 u100 100),Z7770,Z495⟩,⟨Z1405,(R Z5335 u20 20),Z1405,Z1405⟩,⟨(R u109 Z2315 109),Z5990,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3260 u128 128),Z6857,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z748 u16 16),Z4547,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1534 93),Z5476,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2510 113),Z6191,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3531,Z7131,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3880,Z7365,(R u1 Z40 1)⟩,⟨(R u29 Z1050 29),Z5093,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u44 Z1833 44),Z5654,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2783 u120 120),(R Z6488 u88 88),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u72 Z287 72),(R Z4258 u20 20),(R Z7641 u88 88),(R u72 Z287 72)⟩,⟨Z1307,Z5242,Z1307,Z1307⟩,⟨Z2156,(R Z5778 u100 100),Z2156,Z2156⟩,⟨(R Z3023 u60 60),Z6753,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u12 Z519 12),Z4426,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u124 Z1443 124),(R Z5368 u20 20),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2332 45),Z6034,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3320,(R Z6947 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u80 Z819 80),(R Z4583 u100 100),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1581 93),Z5516,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2528 49),Z6250,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3581,Z7206,Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z88,Z4142,(R Z7504 u88 88),Z88⟩,⟨Z1121,(R Z5138 u100 100),Z1121,Z1121⟩,⟨Z1943,Z5692,Z1943,Z1943⟩,⟨(R (R Z2838 u103 103) u120 120),Z6540,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z331 72),(R Z4294 u20 20),(R Z7674 u88 88),(R u72 Z331 72)⟩,⟨Z1345,(R Z5275 u100 100),Z1345,Z1345⟩,⟨(R u44 Z2199 44),(R Z5823 u103 103),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u124 Z3080 124),Z6797,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u12 Z567 12),Z4463,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1486 93),(R Z5398 u20 20),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2365 109),Z6084,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3378,Z6993,Z3378,Z3378⟩⟩,⟨⟨Z920,(R Z4630 u103 103),Z920,Z920⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5544 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2576 49),Z6358,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3639,Z7243,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4183,Z7536,(R u65 Z126 65)⟩,⟨Z1160,Z5164,Z1160,Z1160⟩,⟨Z1976,Z5720,Z1976,Z1976⟩,⟨(R u64 (R u56 Z2858 56) 64),Z6590,(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨(R u1 Z408 1),Z4342,Z7706,(R u1 Z408 1)⟩,⟨Z1374,(R Z5313 u20 20),Z1374,Z1374⟩,⟨(R u44 Z2243 44),Z5915,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6830,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4511,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1502 29),(R Z5444 u100 100),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2424 109),Z6146,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3465,(R Z7083 u88 88),Z3465,Z3465⟩⟩,⟨⟨(R Z959 u20 20),Z4676,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1760 u100 100),Z5586,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2614 113),Z6412,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3708,Z7307,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3852,(R Z7341 u88 88),(R u65 Z26 65)⟩,⟨Z1025,(R Z5074 u20 20),Z1025,Z1025⟩,⟨Z1821,Z5624,Z1821,Z1821⟩,⟨(R u56 Z2749 56),(R Z6462 u88 88),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z255,Z4227,Z7597,Z255⟩,⟨(R (R Z1222 u8 8) u20 20),(R Z5207 u20 20),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2083,(R Z5755 u100 100),Z2083,Z2083⟩,⟨(R u124 Z2984 124),Z6678,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z505,Z4388,Z7783,Z505⟩,⟨Z1409,(R Z5347 u20 20),Z1409,Z1409⟩,⟨(R u109 Z2319 109),Z5998,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 Z3267 64),Z6874,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u80 Z757 80),Z4552,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1553,Z5489,Z1553,Z1553⟩,⟨(R u113 Z2514 113),Z6202,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3543,Z7148,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3885,Z7388,(R u1 Z45 1)⟩,⟨(R u93 Z1082 93),Z5101,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1837,(R Z5663 u100 100),Z1837,Z1837⟩,⟨Z2787,Z6500,Z2787,Z2787⟩⟩,⟨⟨Z291,(R Z4265 u20 20),(R Z7647 u88 88),Z291⟩,⟨Z1322,Z5253,Z1322,Z1322⟩,⟨Z2179,(R Z5791 u103 103),Z2179,Z2179⟩,⟨(R u124 Z3030 124),Z6758,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z531,(R Z4432 u100 100),Z531,Z531⟩,⟨Z1450,(R (R Z5375 u20 20) u100 100),Z1450,Z1450⟩,⟨(R u45 Z2336 45),Z6048,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3333,Z6956,Z3333,Z3333⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4588 u100 100),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1591 93),(R Z5522 u100 100),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2532 49),Z6258,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3593,Z7212,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4150 u100 100),(R Z7509 u88 88),(R u1 Z92 1)⟩,⟨(R Z1142 u88 88),Z5142,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1956,Z5700,Z1956,Z1956⟩,⟨(R u56 Z2844 56),Z6554,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u72 Z380 72),Z4314,(R Z7679 u88 88),(R u72 Z380 72)⟩,⟨Z1352,Z5284,Z1352,Z1352⟩,⟨Z2229,(R Z5831 u103 103),Z2229,Z2229⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),Z6808,(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4471,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u93 Z1490 93),(R Z5410 u20 20),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2385 45),Z6102,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3405,Z7010,Z3405,Z3405⟩⟩,⟨⟨Z925,Z4651,Z925,Z925⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5550 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2586 49),Z6370,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3645,Z7248,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4192 u20 20),Z7542,(R u65 Z130 65)⟩,⟨Z1169,Z5173,Z1169,Z1169⟩,⟨Z1990,(R Z5726 u103 103),Z1990,Z1990⟩,⟨(R u113 Z2921 113),Z6610,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4352,Z7736,(R u65 Z441 65)⟩,⟨Z1382,(R Z5320 u20 20),Z1382,Z1382⟩,⟨(R u44 (R u12 Z2249 12) 44),Z5958,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z3183,Z6839,Z3183,Z3183⟩⟩,⟨⟨(R Z693 u16 16),Z4519,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1506 29),(R Z5456 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u80 Z2470 80),Z6156,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3491,Z7087,Z3491,Z3491⟩⟩,⟨⟨Z968,Z4690,Z968,Z968⟩,⟨Z1765,(R Z5598 u100 100),Z1765,Z1765⟩,⟨Z2626,Z6420,Z2626,Z2626⟩,⟨Z3737,Z7311,Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3765,Z7322,(R u1 Z6 1)⟩,⟨Z980,Z4704,Z980,Z980⟩,⟨Z1788,Z5606,Z1788,Z1788⟩,⟨(R (R Z2677 u100 100) u120 120),Z6434,(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩⟩,⟨⟨(R u72 Z179 72),Z4203,(R Z7567 u88 88),(R u72 Z179 72)⟩,⟨Z1194,Z5185,Z1194,Z1194⟩,⟨Z2001,Z5733,Z2001,Z2001⟩,⟨Z2946,Z6622,Z2946,Z2946⟩⟩,⟨⟨Z466,Z4374,Z7744,Z466⟩,⟨Z1394,(R Z5328 u20 20),Z1394,Z1394⟩,⟨(R u44 (R u12 Z2260 12) 44),Z5974,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨(R Z3208 u128 128),Z6845,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u80 Z709 80),Z4531,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1527 93),Z5463,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2497 49),Z6172,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3500,(R Z7107 u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3861,Z7349,(R u65 Z32 65)⟩,⟨(R Z1036 u88 88),(R Z5086 u20 20),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u44 Z1826 44),Z5638,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2770,(R Z6474 u88 88),Z2770,Z2770⟩⟩,⟨⟨(R u72 Z276 72),Z4246,Z7625,(R u72 Z276 72)⟩,⟨(R u93 Z1281 93),Z5217,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2121 109),(R (R Z5766 u100 100) u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2989,Z6684,Z2989,Z2989⟩⟩,⟨⟨Z510,Z4402,Z7805,Z510⟩,⟨Z1414,(R Z5358 u20 20),Z1414,Z1414⟩,⟨(R u109 Z2324 109),Z6012,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 (R u56 Z3278 56) 64),Z6901,(R u64 (R u56 Z3278 56) 64),(R u64 (R u56 Z3278 56) 64)⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4559 u100 100) u103 103),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1564 29),Z5501,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2519 113),Z6222,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3564,Z7178,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4126 u20 20),Z7491,(R u65 Z66 65)⟩,⟨Z1107,Z5116,Z1107,Z1107⟩,⟨(R u109 Z1917 109),(R Z5671 u100 100),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2807,Z6520,Z2807,Z2807⟩⟩,⟨⟨Z320,(R Z4272 u20 20),(R Z7655 u88 88),Z320⟩,⟨Z1329,Z5263,Z1329,Z1329⟩,⟨(R Z2186 u108 108),Z5805,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3035 124),Z6769,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z558,Z4442,Z558,Z558⟩,⟨(R u29 Z1470 29),(R Z5383 u20 20),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2357 109),Z6058,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3352,(R Z6974 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4603,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1606,Z5535,Z1606,Z1606⟩,⟨(R u113 Z2553 113),Z6274,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3614,(R Z7228 u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4162,Z7522,(R u1 Z103 1)⟩,⟨Z1148,(R Z5151 u100 100),Z1148,Z1148⟩,⟨Z1967,(R Z5710 u100 100),Z1967,Z1967⟩,⟨(R u56 Z2850 56),Z6570,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4327,Z7691,(R u80 (R u72 Z388 72) 80)⟩,⟨Z1357,Z5293,Z1357,Z1357⟩,⟨Z2235,Z5846,Z2235,Z2235⟩,⟨(R (R u124 (R Z3104 u108 108) 124) u128 128),(R Z6820 u88 88),(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),Z4486,(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨(R u93 Z1495 93),(R Z5423 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2396 45),(R Z6124 u88 88),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3455,Z7042,Z3455,Z3455⟩⟩,⟨⟨Z931,Z4666,Z931,Z931⟩,⟨Z1734,Z5567,Z1734,Z1734⟩,⟨(R u49 Z2591 49),Z6386,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3672,Z7260,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3793,(R Z7333 u88 88),(R u65 Z19 65)⟩,⟨Z986,Z4730,Z986,Z986⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5610 u100 100),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2713 113),Z6444,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4211,(R Z7575 u88 88),(R u1 Z206 1)⟩,⟨(R Z1198 u88 88),(R Z5194 u20 20),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2031,Z5741,Z2031,Z2031⟩,⟨(R Z2972 u60 60),Z6660,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z478,Z4380,Z7757,Z478⟩,⟨Z1401,(R (R Z5332 u20 20) u103 103),Z1401,Z1401⟩,⟨(R u45 Z2312 45),(R Z5984 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3237,Z6851,Z3237,Z3237⟩⟩,⟨⟨(R Z745 u16 16),Z4535,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1531 93),(R Z5471 u100 100),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2507 113),(R Z6186 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3506,(R Z7113 u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3875,Z7358,(R u1 Z37 1)⟩,⟨(R Z1041 u88 88),Z5090,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1830,Z5646,Z1830,Z1830⟩,⟨Z2780,(R Z6482 u88 88),Z2780,Z2780⟩⟩,⟨⟨(R u72 Z284 72),(R Z4254 u20 20),(R Z7638 u88 88),(R u72 Z284 72)⟩,⟨(R u93 Z1293 93),Z5230,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2144,(R Z5773 u100 100),Z2144,Z2144⟩,⟨Z2999,Z6738,Z2999,Z2999⟩⟩,⟨⟨(R u12 Z515 12),Z4416,Z7835,(R u12 Z515 12)⟩,⟨(R (R Z1435 u20 20) u60 60),(R (R Z5365 u20 20) u103 103),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨Z2329,Z6022,Z2329,Z2329⟩,⟨Z3317,Z6918,Z3317,Z3317⟩⟩,⟨⟨(R u80 Z813 80),(R Z4571 u100 100),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1568 29),(R Z5511 u100 100),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2524 49),(R Z6246 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3574,(R Z7203 u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4135,(R Z7501 u88 88),(R u65 Z70 65)⟩,⟨Z1117,(R Z5128 u100 100),Z1117,Z1117⟩,⟨Z1936,(R Z5682 u103 103),Z1936,Z1936⟩,⟨(R Z2835 u120 120),Z6535,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z325 u8 8),(R (R Z4282 u20 20) u103 103),(R Z7662 u88 88),(R Z325 u8 8)⟩,⟨Z1335,(R (R Z5269 u100 100) u103 103),Z1335,Z1335⟩,⟨(R u44 Z2191 44),(R Z5817 u103 103),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3043,Z6775,Z3043,Z3043⟩⟩,⟨⟨(R Z562 u76 76),Z4451,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1483 29),(R (R Z5395 u20 20) u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2362 109),Z6078,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3372,(R Z6979 u88 88),Z3372,Z3372⟩⟩,⟨⟨(R Z906 u20 20),Z4618,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u80 Z1644 80),Z5541,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2557 113),Z6350,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3632,(R Z7234 u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4170,Z7531,(R u65 Z117 65)⟩,⟨Z1154,Z5158,Z1154,Z1154⟩,⟨Z1973,(R Z5716 u100 100),Z1973,Z1973⟩,⟨(R u64 (R u56 Z2855 56) 64),Z6582,(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4336,Z7697,(R u80 (R u72 Z397 72) 80)⟩,⟨Z1368,Z5305,Z1368,Z1368⟩,⟨(R Z2239 u108 108),Z5868,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6825 u88 88),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4506,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1499 93),(R Z5433 u100 100),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2411 109),Z6134,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3462,(R Z7056 u88 88),Z3462,Z3462⟩⟩,⟨⟨Z936,Z4672,Z936,Z936⟩,⟨Z1755,Z5576,Z1755,Z1755⟩,⟨(R u113 Z2605 113),Z6406,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3684,Z7279,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R Z7338 u88 88),(R u65 Z23 65)⟩,⟨Z1019,(R Z5063 u100 100),Z1019,Z1019⟩,⟨(R Z1817 u103 103),(R Z5616 u100 100),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2731,(R Z6456 u88 88),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z233 65),Z4218,Z7588,(R u65 Z233 65)⟩,⟨(R u56 Z1205 56),(R Z5202 u20 20),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u56 Z2042 56),Z5752,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2978,Z6668,Z2978,Z2978⟩⟩,⟨⟨Z502,(R Z4384 u100 100),Z7771,Z502⟩,⟨Z1406,(R Z5338 u20 20),Z1406,Z1406⟩,⟨(R u109 Z2316 109),Z5992,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3261 u128 128),Z6860,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z750,Z4548,Z750,Z750⟩,⟨(R u93 Z1535 93),Z5479,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2511 113),Z6192,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3536,Z7137,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,Z7371,(R u1 Z41 1)⟩,⟨(R u93 Z1070 93),Z5096,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1834,(R Z5655 u103 103),Z1834,Z1834⟩,⟨(R Z2784 u120 120),Z6494,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u72 Z288 72),(R Z4260 u20 20),(R Z7643 u88 88),(R u72 Z288 72)⟩,⟨Z1311,Z5247,Z1311,Z1311⟩,⟨Z2161,(R Z5781 u100 100),Z2161,Z2161⟩,⟨(R u124 Z3026 124),Z6754,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u12 Z522 12),Z4427,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1444,(R Z5371 u20 20),Z1444,Z1444⟩,⟨(R u45 Z2333 45),Z6035,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3325,Z6948,Z3325,Z3325⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z4584 u100 100),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u93 Z1582 93),Z5519,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2529 49),Z6251,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3585,Z7207,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4143,(R Z7506 u88 88),(R u1 Z89 1)⟩,⟨Z1128,Z5139,Z1128,Z1128⟩,⟨Z1945,Z5693,Z1945,Z1945⟩,⟨(R Z2839 u103 103),Z6546,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u72 Z332 72),(R Z4295 u20 20),(R Z7675 u88 88),(R u72 Z332 72)⟩,⟨Z1347,(R Z5276 u100 100),Z1347,Z1347⟩,⟨Z2203,(R Z5826 u103 103),Z2203,Z2203⟩,⟨(R u124 Z3082 124),Z6798,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u12 Z568 12),Z4466,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1487 93),(R Z5403 u20 20),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2382,Z6086,Z2382,Z2382⟩,⟨Z3382,Z6995,Z3382,Z3382⟩⟩,⟨⟨Z921,(R Z4631 u103 103),Z921,Z921⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5545 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2577 49),Z6362,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3641,Z7244,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4186,Z7537,(R u65 Z127 65)⟩,⟨Z1161,(R Z5167 u103 103),Z1161,Z1161⟩,⟨Z1983,Z5723,Z1983,Z1983⟩,⟨(R u56 Z2859 56),Z6594,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z429,Z4346,Z7725,Z429⟩,⟨Z1376,(R (R Z5317 u20 20) u100 100),Z1376,Z1376⟩,⟨(R u44 Z2244 44),Z5935,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6831,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4514 u100 100),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1503 29),Z5449,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2435,Z6148,Z2435,Z2435⟩,⟨Z3467,Z7084,Z3467,Z3467⟩⟩,⟨⟨(R Z960 u20 20),Z4686,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1761 u100 100),Z5589,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2615 113),Z6414,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3719,(R Z7308 u88 88),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3854,Z7344,(R u65 Z27 65)⟩,⟨Z1029,(R Z5075 u20 20),Z1029,Z1029⟩,⟨Z1822,(R Z5627 u103 103),Z1822,Z1822⟩,⟨(R u56 Z2750 56),(R Z6464 u88 88),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z264,Z4230,Z7599,Z264⟩,⟨Z1254,Z5208,Z1254,Z1254⟩,⟨(R u45 Z2084 45),(R Z5759 u100 100),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2985 124),Z6680,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4390 u103 103),Z7787,(R Z506 u76 76)⟩,⟨Z1410,(R Z5351 u20 20),Z1410,Z1410⟩,⟨(R u109 Z2320 109),Z6000,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 Z3268 64),Z6875,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4553 u100 100),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1554 29),Z5492,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2515 113),Z6210,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3545,Z7165,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3886,Z7390,(R u65 Z62 65)⟩,⟨(R u93 Z1083 93),Z5103,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z1838 44),(R (R Z5664 u100 100) u103 103),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u56 Z2790 56),Z6502,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z292,(R Z4266 u20 20),(R Z7648 u88 88),Z292⟩,⟨Z1323,(R Z5258 u100 100),Z1323,Z1323⟩,⟨Z2182,(R Z5795 u103 103),Z2182,Z2182⟩,⟨(R u124 Z3031 124),Z6760,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z551,Z4434,Z551,Z551⟩,⟨(R u124 Z1452 124),(R (R Z5376 u20 20) u100 100),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2337 45),Z6050,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3335,Z6957,Z3335,Z3335⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4594,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1592 93),(R Z5524 u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2549 113),Z6262,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3594,Z7216,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4151 u100 100),Z7513,(R u1 Z99 1)⟩,⟨(R Z1143 u88 88),Z5143,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1960,Z5701,Z1960,Z1960⟩,⟨(R u64 (R u56 Z2845 56) 64),Z6556,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4316,(R Z7680 u88 88),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1353,(R Z5286 u103 103),Z1353,Z1353⟩,⟨Z2230,Z5838,Z2230,Z2230⟩,⟨(R (R u124 Z3100 124) u128 128),Z6810,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R u44 (R u12 Z575 12) 44),(R Z4474 u100 100),(R u44 (R u12 Z575 12) 44),(R u44 (R u12 Z575 12) 44)⟩,⟨(R u93 Z1491 93),(R Z5411 u20 20),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2386 45),Z6106,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3434,Z7011,Z3434,Z3434⟩⟩,⟨⟨Z926,Z4652,Z926,Z926⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5552,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2587 49),Z6372,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3647,Z7249,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z139,Z4194,Z7543,Z139⟩,⟨Z1170,Z5177,Z1170,Z1170⟩,⟨Z1995,(R Z5727 u103 103),Z1995,Z1995⟩,⟨(R u113 Z2927 113),Z6614,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4362,Z7737,(R u65 Z446 65)⟩,⟨Z1383,(R Z5321 u20 20),Z1383,Z1383⟩,⟨(R u44 (R u12 Z2251 12) 44),Z5960,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z3202,Z6840,Z3202,Z3202⟩⟩,⟨⟨(R Z694 u16 16),(R Z4523 u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1507 29),Z5457,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u80 Z2476 80),Z6158,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3493,Z7089,Z3493,Z3493⟩⟩,⟨⟨Z970,Z4691,Z970,Z970⟩,⟨Z1770,Z5599,Z1770,Z1770⟩,⟨Z2628,Z6426,Z2628,Z2628⟩,⟨Z3738,Z7312,Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3767,Z7324,(R u1 Z7 1)⟩,⟨Z981,Z4706,Z981,Z981⟩,⟨Z1789,Z5607,Z1789,Z1789⟩,⟨Z2681,Z6436,Z2681,Z2681⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z4206,(R Z7570 u88 88),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1195 u88 88),Z5186,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2002,Z5736,Z2002,Z2002⟩,⟨Z2965,Z6654,Z2965,Z2965⟩⟩,⟨⟨(R u12 Z471 12),Z4375,Z7745,(R u12 Z471 12)⟩,⟨Z1395,(R Z5329 u20 20),Z1395,Z1395⟩,⟨(R u45 Z2297 45),Z5978,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3209,Z6846,Z3209,Z3209⟩⟩,⟨⟨(R u80 Z710 80),Z4532,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1528 93),(R Z5464 u100 100),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2498 49),Z6178,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3501,(R Z7108 u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,Z7353,(R u65 Z34 65)⟩,⟨(R Z1037 u88 88),(R Z5087 u20 20),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u44 Z1827 44),Z5641,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2777,(R Z6476 u88 88),Z2777,Z2777⟩⟩,⟨⟨(R u72 Z277 72),Z4247,(R Z7633 u88 88),(R u72 Z277 72)⟩,⟨(R u93 Z1286 93),Z5223,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2122 109),(R (R Z5767 u100 100) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2990,Z6690,Z2990,Z2990⟩⟩,⟨⟨(R Z511 u76 76),Z4403,Z7806,(R Z511 u76 76)⟩,⟨(R u12 Z1416 12),(R Z5362 u20 20),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2325 109),Z6014,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 (R u56 Z3279 56) 64),Z6903,(R u64 (R u56 Z3279 56) 64),(R u64 (R u56 Z3279 56) 64)⟩⟩,⟨⟨(R u80 Z807 80),(R Z4562 u100 100),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1565 29),Z5502,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2521 113),Z6238,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3566,Z7180,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4128 u20 20),Z7492,(R u65 Z67 65)⟩,⟨Z1108,(R Z5117 u100 100),Z1108,Z1108⟩,⟨(R Z1920 u103 103),Z5674,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2828,Z6522,Z2828,Z2828⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4273 u20 20) u100 100),(R Z7656 u88 88),(R Z321 u8 8)⟩,⟨Z1330,Z5266,Z1330,Z1330⟩,⟨Z2187,Z5809,Z2187,Z2187⟩,⟨Z3037,Z6770,Z3037,Z3037⟩⟩,⟨⟨(R Z559 u76 76),Z4446,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1473 29),(R Z5385 u20 20),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2358 109),Z6062,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3353,(R Z6976 u88 88),Z3353,Z3353⟩⟩,⟨⟨Z883,Z4604,Z883,Z883⟩,⟨(R u64 Z1624 64),Z5536,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2554 113),Z6278,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3615,(R Z7230 u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4163,Z7523,(R u1 Z104 1)⟩,⟨Z1149,(R Z5152 u100 100),Z1149,Z1149⟩,⟨Z1969,(R Z5711 u100 100),Z1969,Z1969⟩,⟨(R u64 (R u56 Z2851 56) 64),Z6572,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4330 u100 100),Z7692,(R u80 (R u72 Z390 72) 80)⟩,⟨Z1358,Z5297,Z1358,Z1358⟩,⟨(R Z2236 u108 108),Z5855,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6821 u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4490,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1496 93),Z5425,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2397 45),Z6126,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3456,Z7045,Z3456,Z3456⟩⟩,⟨⟨Z932,Z4667,Z932,Z932⟩,⟨Z1735,Z5570,Z1735,Z1735⟩,⟨(R u113 Z2602 113),Z6394,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3675,Z7261,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3794,(R Z7334 u88 88),(R u65 Z20 65)⟩,⟨Z988,Z4731,Z988,Z988⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5611 u100 100),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2714 113),(R Z6450 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4213 u100 100),(R Z7576 u88 88),(R u65 Z221 65)⟩,⟨(R Z1199 u88 88),(R Z5196 u20 20),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2032,Z5742,Z2032,Z2032⟩,⟨(R u124 Z2973 124),Z6662,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z491,(R Z4381 u100 100),Z7759,Z491⟩,⟨Z1402,(R Z5333 u20 20),Z1402,Z1402⟩,⟨(R u109 Z2313 109),Z5986,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3258 u128 128),Z6852,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z746 u16 16),Z4536,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1532 93),(R Z5472 u100 100),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2508 113),(R Z6188 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3527,Z7128,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3878,Z7362,(R u1 Z38 1)⟩,⟨Z1042,Z5091,Z1042,Z1042⟩,⟨Z1831,Z5652,Z1831,Z1831⟩,⟨(R Z2781 u120 120),(R Z6484 u88 88),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u72 Z285 72),(R Z4256 u20 20),(R Z7639 u88 88),(R u72 Z285 72)⟩,⟨(R u93 Z1299 93),Z5234,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u44 Z2150 44),(R Z5774 u100 100),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3018,Z6748,Z3018,Z3018⟩⟩,⟨⟨(R u12 Z517 12),Z4418,Z7844,(R u12 Z517 12)⟩,⟨Z1440,(R Z5366 u20 20),Z1440,Z1440⟩,⟨(R u45 Z2330 45),Z6024,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3318,Z6921,Z3318,Z3318⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z4572 u100 100),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u29 Z1569 29),Z5514,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2525 49),(R Z6247 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3575,Z7204,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4136,(R Z7502 u88 88),(R u65 Z71 65)⟩,⟨Z1118,Z5133,Z1118,Z1118⟩,⟨Z1937,(R Z5686 u103 103),Z1937,Z1937⟩,⟨(R (R Z2836 u103 103) u120 120),Z6536,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z328 72),(R Z4286 u20 20),(R Z7663 u88 88),(R u72 Z328 72)⟩,⟨Z1336,(R Z5271 u100 100),Z1336,Z1336⟩,⟨(R u44 Z2197 44),(R Z5821 u103 103),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3044,(R Z6794 u88 88),Z3044,Z3044⟩⟩,⟨⟨(R Z563 u76 76),Z4452,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1484 93),(R (R Z5396 u20 20) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2363 109),Z6080,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3373,Z6987,Z3373,Z3373⟩⟩,⟨⟨(R Z907 u20 20),Z4619,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5542 u100 100),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2558 113),(R Z6354 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3633,(R Z7235 u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4171,Z7533,(R u65 Z118 65)⟩,⟨Z1155,Z5160,Z1155,Z1155⟩,⟨Z1974,Z5718,Z1974,Z1974⟩,⟨(R u56 Z2856 56),Z6586,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z4338 u103 103),Z7700,(R (R u72 Z402 72) u88 88)⟩,⟨Z1369,Z5306,Z1369,Z1369⟩,⟨(R Z2240 u108 108),Z5879,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6826 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4507,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1500,Z5438,Z1500,Z1500⟩,⟨(R u109 Z2420 109),Z6138,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3463,Z7064,Z3463,Z3463⟩⟩,⟨⟨(R Z957 u20 20),Z4674,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1756,Z5579,Z1756,Z1756⟩,⟨(R u113 Z2612 113),Z6408,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3688,Z7284,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3830,(R Z7339 u88 88),(R u65 Z24 65)⟩,⟨Z1023,Z5067,Z1023,Z1023⟩,⟨Z1819,Z5618,Z1819,Z1819⟩,⟨Z2734,(R Z6458 u88 88),Z2734,Z2734⟩⟩,⟨⟨Z244,Z4219,Z7589,Z244⟩,⟨(R u56 Z1210 56),(R Z5203 u20 20),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u72 Z2071 72),(R (R Z5753 u100 100) u103 103),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2979,Z6674,Z2979,Z2979⟩⟩,⟨⟨Z503,Z4386,Z7772,Z503⟩,⟨Z1407,(R Z5339 u20 20),Z1407,Z1407⟩,⟨(R u109 Z2317 109),Z5994,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3263,Z6869,Z3263,Z3263⟩⟩,⟨⟨(R u80 Z755 80),Z4550,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1536 93),(R Z5482 u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2512 113),Z6194,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3540,Z7139,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3882,Z7383,(R u1 Z42 1)⟩,⟨(R u93 Z1076 93),Z5097,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u44 Z1835 44),Z5658,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2785,Z6496,Z2785,Z2785⟩⟩,⟨⟨(R u72 Z289 72),(R Z4262 u20 20),(R Z7644 u88 88),(R u72 Z289 72)⟩,⟨Z1316,(R Z5248 u100 100),Z1316,Z1316⟩,⟨Z2170,(R Z5782 u100 100),Z2170,Z2170⟩,⟨(R u124 Z3028 124),Z6755,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z524,(R Z4430 u100 100),Z524,Z524⟩,⟨(R u124 Z1446 124),(R Z5372 u20 20),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2334 45),Z6038,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3327,Z6950,Z3327,Z3327⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z4586 u100 100),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1583 93),Z5520,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2530 49),Z6252,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3589,Z7209,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4146,(R Z7507 u88 88),(R u1 Z90 1)⟩,⟨Z1139,(R Z5140 u103 103),Z1139,Z1139⟩,⟨Z1946,Z5696,Z1946,Z1946⟩,⟨(R u56 Z2841 56),Z6548,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u72 Z334 72),(R Z4306 u20 20),(R Z7676 u88 88),(R u72 Z334 72)⟩,⟨Z1348,Z5279,Z1348,Z1348⟩,⟨Z2209,(R Z5827 u103 103),Z2209,Z2209⟩,⟨(R u124 Z3087 124),Z6801,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4467,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u93 Z1488 93),(R Z5406 u20 20),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2383 45),Z6092,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3384,Z7001,Z3384,Z3384⟩⟩,⟨⟨Z922,(R Z4632 u103 103),Z922,Z922⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5546 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2578 49),Z6366,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3642,Z7245,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4187,Z7540,(R u65 Z128 65)⟩,⟨Z1165,(R Z5170 u103 103),Z1165,Z1165⟩,⟨Z1984,Z5724,Z1984,Z1984⟩,⟨(R u64 (R u56 Z2860 56) 64),Z6606,(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨(R u65 Z434 65),Z4350,Z7733,(R u65 Z434 65)⟩,⟨Z1380,(R Z5318 u20 20),Z1380,Z1380⟩,⟨(R u44 (R u12 Z2246 12) 44),Z5939,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z3158,Z6834,Z3158,Z3158⟩⟩,⟨⟨Z671,(R Z4515 u100 100),Z671,Z671⟩,⟨(R u29 Z1504 29),(R Z5454 u100 100),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u64 (R u44 Z2447 44) 64),Z6150,(R u64 (R u44 Z2447 44) 64),(R u64 (R u44 Z2447 44) 64)⟩,⟨Z3488,Z7085,Z3488,Z3488⟩⟩,⟨⟨Z962,Z4687,Z962,Z962⟩,⟨(R Z1762 u100 100),Z5593,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2616 113),Z6416,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3733,Z7309,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3855,Z7345,(R u65 Z28 65)⟩,⟨Z1030,(R (R Z5078 u20 20) u100 100),Z1030,Z1030⟩,⟨(R u44 Z1823 44),Z5632,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2754,(R Z6470 u88 88),Z2754,Z2754⟩⟩,⟨⟨Z267,Z4231,Z7606,Z267⟩,⟨(R u29 Z1255 29),Z5211,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2110 109),(R Z5760 u100 100),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2986 124),Z6681,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4392 u103 103),Z7788,(R Z507 u76 76)⟩,⟨Z1411,(R Z5352 u20 20),Z1411,Z1411⟩,⟨(R u109 Z2321 109),Z6006,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 (R u56 Z3272 56) 64),Z6876,(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩,⟨⟨Z767,(R Z4555 u100 100),Z767,Z767⟩,⟨(R u29 Z1555 29),Z5493,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2516 113),Z6212,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3546,Z7175,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3935 u100 100),Z7392,(R u65 Z63 65)⟩,⟨Z1095,Z5104,Z1095,Z1095⟩,⟨(R u45 Z1873 45),(R Z5666 u100 100),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u56 Z2795 56),Z6510,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z293,(R Z4268 u20 20),(R Z7649 u88 88),Z293⟩,⟨Z1324,(R Z5260 u103 103),Z1324,Z1324⟩,⟨(R Z2183 u108 108),Z5797,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3032 124),Z6761,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z554,Z4435,Z554,Z554⟩,⟨(R u124 Z1454 124),(R (R Z5377 u20 20) u100 100),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u45 Z2338 45),Z6052,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3337,(R Z6971 u88 88),Z3337,Z3337⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4595,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1593 93),Z5527,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2550 113),Z6264,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3595,Z7217,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4152 u100 100),Z7514,(R u1 Z100 1)⟩,⟨(R Z1144 u88 88),Z5146,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1962,Z5707,Z1962,Z1962⟩,⟨(R u56 Z2846 56),Z6558,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u72 Z383 72),Z4318,(R Z7682 u88 88),(R u72 Z383 72)⟩,⟨Z1354,(R Z5287 u103 103),Z1354,Z1354⟩,⟨Z2232,Z5841,Z2232,Z2232⟩,⟨(R (R u124 (R Z3101 u108 108) 124) u128 128),Z6813,(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩⟩,⟨⟨(R u12 Z579 12),Z4478,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1492 93),(R Z5417 u20 20),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2393 45),Z6114,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3451,Z7027,Z3451,Z3451⟩⟩,⟨⟨Z927,Z4654,Z927,Z927⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5554,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2588 49),Z6378,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3649,Z7251,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z141,Z4196,Z7544,Z141⟩,⟨Z1172,Z5178,Z1172,Z1172⟩,⟨Z1996,(R Z5730 u103 103),Z1996,Z1996⟩,⟨(R u113 Z2933 113),Z6616,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4366,Z7738,(R u65 Z447 65)⟩,⟨Z1384,(R Z5322 u20 20),Z1384,Z1384⟩,⟨(R u44 Z2253 44),Z5962,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R Z3205 u128 128),Z6842,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z695 u16 16),Z4526,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1508 29),Z5458,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6164,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3495,Z7092,Z3495,Z3495⟩⟩,⟨⟨Z971,Z4692,Z971,Z971⟩,⟨Z1782,Z5601,Z1782,Z1782⟩,⟨(R (R Z2652 u20 20) u60 60),Z6428,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3741,Z7314,Z3741,Z3741⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31343 ok31343)
