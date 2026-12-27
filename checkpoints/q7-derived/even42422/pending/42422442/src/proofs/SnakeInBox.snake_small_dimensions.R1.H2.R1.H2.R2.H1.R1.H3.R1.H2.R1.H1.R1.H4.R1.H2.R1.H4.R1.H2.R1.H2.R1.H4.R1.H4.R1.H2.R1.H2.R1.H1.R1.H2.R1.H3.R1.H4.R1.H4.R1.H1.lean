import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1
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
private def s39590 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16040911023) (lf 8707610875103090622472) (lf 57349)) (node (lf 999903581552459918) (lf 3441021) (lf 7969786155846221561878) (lf 999903581552459918)) (node (lf 135802505322663) (lf 8265006119719660945432) (lf 135802505322663) (lf 135802505322663)) (node (lf 16309215443) (lf 9298023803242437673012) (lf 16309215443) (lf 16309215443))) (node (node (lf 2751537157) (lf 958553) (lf 7305577262904345001996) (lf 2751537157)) (node (lf 31339370061863) (lf 878294296917508126) (lf 9076770951952484466724) (lf 31339370061863)) (node (lf 8389107765) (lf 900818886352863260) (lf 8389107765) (lf 8389107765)) (node (lf 1777753) (lf 1135030259721961550) (lf 1777753) (lf 1777753))) (node (node (lf 5435940877) (lf 3359007) (lf 8781587004781436207116) (lf 5435940877)) (node (lf 90671650296583557193433100) (lf 1008905279020490804) (lf 9076734929752535203888) (lf 90671650296583557193433100)) (node (lf 1630279) (lf 7379508364282998194206) (lf 1630279) (lf 1630279)) (node (lf 6376054863) (lf 792718756500865044) (lf 6376054863) (lf 6376054863))) (node (node (lf 100615985504407) (lf 3293511) (lf 9002983963562884136974) (lf 100615985504407)) (node (lf 12953460905) (lf 1135030262339436640) (lf 9002947965552190685254) (lf 12953460905)) (node (lf 5302214667) (lf 7822338313941447966760) (lf 5302214667) (lf 5302214667)) (node (lf 9003074085041038983332) (lf 1062968269717995608) (lf 9003074085041038983332) (lf 9003074085041038983332)))) (node (node (node (lf 1597587) (lf 129757943038128) (lf 8707691939896383438856) (lf 1597587)) (node (lf 794653) (lf 864780748853870616) (lf 9076861016248450646038) (lf 794653)) (node (lf 3825655833) (lf 8265105198911463276568) (lf 3825655833) (lf 3825655833)) (node (lf 134704738771155) (lf 9298122882434240004148) (lf 134704738771155) (lf 134704738771155))) (node (node (lf 7379454317793297612932) (lf 139104597410012) (lf 7674584201973245181964) (lf 7379454317793297612932)) (node (lf 89462576903014139050622984) (lf 1008893184392585246) (lf 8560118003799113007142) (lf 89462576903014139050622984)) (node (lf 12953575607) (lf 954868679756480540) (lf 12953575607) (lf 12953575607)) (node (lf 103971162662587912732344344) (lf 936833943771676680) (lf 103971162662587912732344344) (lf 103971162662587912732344344))) (node (node (lf 663601) (lf 3375401) (lf 7674521152677973508110) (lf 663601)) (node (lf 6936768500368374268044) (lf 105558351306816) (lf 9002893914660080746552) (lf 6936768500368374268044)) (node (lf 40136939708425) (lf 8265042151815214858270) (lf 40136939708425) (lf 40136939708425)) (node (lf 1013431976714764496) (lf 828752501791981604) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 13745439023113) (lf 3375445) (lf 8560027921910960783380) (lf 13745439023113)) (node (lf 64325255864357) (lf 6420178589958019465240) (lf 8707908152260916215888) (lf 64325255864357)) (node (lf 112713566560397) (lf 7379517379178834346028) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577847527) (lf 7305541231908302716936) (lf 16577847527) (lf 16577847527)))) (node (node (node (lf 13221568645) (lf 139104664576213) (lf 7969930263337716285448) (lf 13221568645)) (node (lf 88255274378863047984037892) (lf 86865915133980) (lf 8560081973902582349860) (lf 88255274378863047984037892)) (node (lf 106115288703129) (lf 774711497837576220) (lf 106115288703129) (lf 106115288703129)) (node (lf 9003002018649834291348) (lf 9298167919530025418806) (lf 9003002018649834291348) (lf 9003002018649834291348))) (node (node (lf 42334217674763) (lf 3195139) (lf 7231916387398939181068) (lf 42334217674763)) (node (lf 128104984289445) (lf 1135014319756378152) (lf 8707836071577133973542) (lf 128104984289445)) (node (lf 106115557171377) (lf 123151745400860) (lf 106115557171377) (lf 106115557171377)) (node (lf 1007709) (lf 792710508485935116) (lf 1007709) (lf 1007709))) (node (node (lf 46732801155093) (lf 3211569) (lf 7969741115451901263886) (lf 46732801155093)) (node (lf 105015240155303) (lf 954873077803057219) (lf 9002983986652628320312) (lf 105015240155303)) (node (lf 57730333745161) (lf 7379472340983537303592) (lf 57730333745161) (lf 57730333745161)) (node (lf 1876131) (lf 936839992360697894) (lf 1876131) (lf 1876131))) (node (node (lf 48932092846089) (lf 3440987) (lf 8707691946493453205524) (lf 48932092846089)) (node (lf 134702591025301) (lf 7895963151853741735960) (lf 9076870070726705397868) (lf 134702591025301)) (node (lf 61028197556295) (lf 1008900880974069804) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449976939) (lf 9002650693891923230728) (lf 7449976939) (lf 7449976939)))) (node (node (node (lf 4764917767) (lf 16577880247) (lf 6051171644292049518604) (lf 4764917767)) (node (lf 1368103) (lf 112161125400604) (lf 9076680879959936892964) (lf 1368103)) (node (lf 94905178124558540946620442) (lf 918828887084204060) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 135804653084887) (lf 9298113881832055013440) (lf 135804653084887) (lf 135804653084887))) (node (node (lf 5301985295) (lf 3457291) (lf 7305793435686459179020) (lf 5301985295)) (node (lf 3154468875) (lf 1135001675037114412) (lf 8560172052492199690288) (lf 3154468875)) (node (lf 1613893) (lf 7084324430306089467934) (lf 1613893) (lf 1613893)) (node (lf 1810525) (lf 738668406630473742) (lf 1810525) (lf 1810525))) (node (node (lf 7822230218758660702340) (lf 3359035) (lf 7674728318260832927758) (lf 7822230218758660702340)) (node (lf 35737416622125) (lf 117653516173347) (lf 8707800059272789360708) (lf 35737416622125)) (node (lf 114912455598217) (lf 9297969753449839362088) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852630117) (lf 891820488761327684) (lf 7852630117) (lf 7852630117))) (node (node (lf 1269787) (lf 3162479) (lf 8707836061681529323540) (lf 1269787)) (node (lf 65424633159703) (lf 6715425574329711493144) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510223439) (lf 8265042160611307880494) (lf 6510223439) (lf 6510223439)) (node (lf 15906676941) (lf 6493992579054663139336) (lf 15906676941) (lf 15906676941))))) (node (node (node (node (lf 1138821) (lf 16040927441) (lf 7674638242969750470664) (lf 1138821)) (node (lf 4362330141) (lf 3383707) (lf 7674737329858134196246) (lf 4362330141)) (node (lf 9076653869361651925142) (lf 7896107267041817853976) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 46734814781461) (lf 7896107282434980642868) (lf 46734814781461) (lf 46734814781461))) (node (node (lf 4899282953) (lf 7852466233) (lf 9002677717688710758412) (lf 4899282953)) (node (lf 57728185999399) (lf 810737553727979550) (lf 9076861023945032040484) (lf 57728185999399)) (node (lf 12953559221) (lf 1008905279020367900) (lf 12953559221) (lf 12953559221)) (node (lf 6510288983) (lf 129752774959212) (lf 6510288983) (lf 6510288983))) (node (node (lf 401423) (lf 3178789) (lf 8781623033578455236620) (lf 401423)) (node (lf 90673421238059478307602444) (lf 1135014320561684532) (lf 9002983982254581809200) (lf 90673421238059478307602444)) (node (lf 98531217785703672605851654) (lf 7379517371482252951582) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1843423) (lf 1044920335634071572) (lf 1843423) (lf 1843423))) (node (node (lf 100615985488019) (lf 3424585) (lf 9076842997451894620174) (lf 100615985488019)) (node (lf 7717953587) (lf 774702701744455704) (lf 8781623065464292442182) (lf 7717953587)) (node (lf 1053954476615417994) (lf 8265105207707556298792) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7047274567) (lf 1099008061853302892) (lf 7047274567) (lf 7047274567)))) (node (node (node (lf 1409359877) (lf 16443662547) (lf 7674728314962298044424) (lf 1409359877)) (node (lf 794689) (lf 900827138058944536) (lf 7305658340891777351716) (lf 794689)) (node (lf 3825639465) (lf 774706000279355420) (lf 3825639465) (lf 3825639465)) (node (lf 121510599237781) (lf 7822284278442500816950) (lf 121510599237781) (lf 121510599237781))) (node (node (lf 1006739467) (lf 16577847519) (lf 9002749775282748817420) (lf 1006739467)) (node (lf 97318121824421) (lf 774711505823563816) (lf 7305793449980110340134) (lf 97318121824421)) (node (lf 12819292335) (lf 918844280247222300) (lf 12819292335) (lf 12819292335)) (node (lf 123709622509769) (lf 1071941932593037320) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 3422740499) (lf 3375405) (lf 6789140487533087719438) (lf 3422740499)) (node (lf 8707709974640019669132) (lf 963875879145463872) (lf 8560181064089500958776) (lf 8707709974640019669132)) (node (lf 57730333745223) (lf 8265060166213724373022) (lf 57730333745223) (lf 57730333745223)) (node (lf 123709958062288) (lf 936838892849070116) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 3825410071) (lf 3539285) (lf 7231871355800711905300) (lf 3825410071)) (node (lf 93091568025198314593337380) (lf 7526983234382605828120) (lf 9076861048134287851600) (lf 93091568025198314593337380)) (node (lf 130306155323533) (lf 864785691690139692) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577781927) (lf 8707493781512778776584) (lf 16577781927) (lf 16577781927)))) (node (node (node (lf 11074183301) (lf 139104664330421) (lf 9076734907762302648328) (lf 11074183301)) (node (lf 95119098552453) (lf 94568939094044) (lf 9076590807967389319204) (lf 95119098552453)) (node (lf 864792845495992472) (lf 864783491727163420) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 65426915254295) (lf 7896107289032050409536) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 42334217805837) (lf 3326211) (lf 8560081960708442816524) (lf 42334217805837)) (node (lf 101716705222793) (lf 810742495423397932) (lf 9003056034351061729318) (lf 101716705222793)) (node (lf 106115624304816) (lf 1135024762163740700) (lf 106115624304816) (lf 106115624304816)) (node (lf 104576584825608356753915930) (lf 936833944040112140) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 83418980732527781374738436) (lf 3424565) (lf 7674638246268285353998) (lf 83418980732527781374738436)) (node (lf 131403519221903) (lf 1008916280780783688) (lf 9076843020541638803512) (lf 131403519221903)) (node (lf 114912455614661) (lf 7084333443002902364200) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892515) (lf 1071947981182058534) (lf 1892515) (lf 1892515))) (node (node (lf 101715094462601) (lf 3514795) (lf 7969876226739257507860) (lf 101715094462601)) (node (lf 9002857885867424759972) (lf 7527046284777389129752) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 61028197523471) (lf 7379508373079091216430) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040943819) (lf 6789068426640514777096) (lf 16040943819) (lf 16040943819)))) (node (node (node (lf 11208302727) (lf 1112522164304265398) (lf 7231763265011608305676) (lf 11208302727)) (node (lf 88859811120685952352403462) (lf 13086867484) (lf 8707755005684329529380) (lf 88859811120685952352403462)) (node (lf 1548443) (lf 1008900880973791260) (lf 1548443) (lf 1548443)) (node (lf 135804250415255) (lf 8265060189303468556360) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 43433863667727) (lf 3277077) (lf 8707745985290935238668) (lf 43433863667727)) (node (lf 15772000427) (lf 107214061289518) (lf 9076680886557006659632) (lf 15772000427)) (node (lf 97926681079912863791333380) (lf 7895981169550786134046) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6241820701) (lf 792718756098211854) (lf 6241820701) (lf 6241820701))) (node (node (lf 47830836387863) (lf 3350935) (lf 9076680867865308987406) (lf 47830836387863)) (node (lf 4362477615) (lf 138546787237955) (lf 8707836088069808390212) (lf 4362477615)) (node (lf 128107668971721) (lf 7896026211044618059816) (lf 128107668971721) (lf 128107668971721)) (node (lf 7852564517) (lf 1044942876092203076) (lf 7852564517) (lf 7852564517))) (node (node (lf 1269907) (lf 3342703) (lf 9076843000750429503508) (lf 1269907)) (node (lf 93696104703966975552176150) (lf 7822230218754297856024) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12396644407632502292552) (lf 1008901980485697582) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 15906480301) (lf 7969732104954111623176) (lf 15906480301) (lf 15906480301))))) (node (node (node (node (lf 1138823) (lf 15906709681) (lf 8781442887394336833544) (lf 1138823)) (node (lf 6509813785) (lf 107212584484888) (lf 8707800033984021921814) (lf 6509813785)) (node (lf 35737953558581) (lf 8265060162915189489688) (lf 35737953558581) (lf 35737953558581)) (node (lf 51132995510293) (lf 7822338320538517733428) (lf 51132995510293) (lf 51132995510293))) (node (node (lf 110512261111943) (lf 7047159865) (lf 7231799293808627335180) (lf 110512261111943)) (node (lf 57727649128485) (lf 900809546275553310) (lf 7674638259462424887334) (lf 57727649128485)) (node (lf 16980091061) (lf 918834384642424860) (lf 16980091061) (lf 16980091061)) (node (lf 53332287332425) (lf 698140414741495816) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 3288440841) (lf 3309861) (lf 9003056020057410568204) (lf 3288440841)) (node (lf 95119232770189) (lf 1008906378532118582) (lf 9076843016143592292400) (lf 95119232770189)) (node (lf 963880284776317062) (lf 864777995108745246) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1826975) (lf 747682760361295894) (lf 1826975) (lf 1826975))) (node (node (lf 6715326495144419672198) (lf 3457357) (lf 7969669061156398088212) (lf 6715326495144419672198)) (node (lf 12282388627) (lf 900803493189877784) (lf 9003056051943247773766) (lf 12282388627)) (node (lf 44535388872717) (lf 7527055302971760164908) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927719) (lf 5239505895649074839560) (lf 7449927719) (lf 7449927719)))) (node (node (node (lf 2483134469) (lf 2007157) (lf 9002893888271801679880) (lf 2483134469)) (node (lf 1351843) (lf 954846689523949592) (lf 8707610890496253411364) (lf 1351843)) (node (lf 3825541145) (lf 864777994168942620) (lf 3825541145) (lf 3825541145)) (node (lf 134705007206597) (lf 7822320307239519846454) (lf 134705007206597) (lf 134705007206597))) (node (node (lf 13624254603) (lf 16510599358) (lf 7305658327697637818380) (lf 13624254603)) (node (lf 101716705222823) (lf 864783498371137576) (lf 8707745999584586399782) (lf 101716705222823)) (node (lf 1564847) (lf 1008916274136809500) (lf 1564847) (lf 1564847)) (node (lf 123709622493337) (lf 698139315498287116) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 12013723795) (lf 3506477) (lf 7969732108252646506510) (lf 12013723795)) (node (lf 61026184060967) (lf 1008911876090257472) (lf 9076689898154307928120) (lf 61026184060967)) (node (lf 57729796874309) (lf 7896161313535881281566) (lf 57729796874309) (lf 57729796874309)) (node (lf 827427) (lf 1062939682415673380) (lf 827427) (lf 827427))) (node (node (lf 1677893641) (lf 3473751) (lf 9002758786880050085908) (lf 1677893641)) (node (lf 101716973740181) (lf 8264852997332330070040) (lf 9076843038133824847960) (lf 101716973740181)) (node (lf 8117504253868195217548) (lf 900814488709169196) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7047028777) (lf 6124958618387998687240) (lf 7047028777) (lf 7047028777)))) (node (node (node (lf 1006706695) (lf 1103514964915290292) (lf 9002983960264349253640) (lf 1006706695)) (node (lf 125905424130181) (lf 95662008287260) (lf 7969822192339821985828) (lf 125905424130181)) (node (lf 499755) (lf 954855485616750620) (lf 499755) (lf 499755)) (node (lf 103366625961301253300994070) (lf 7822338327135587500096) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 112161729912970) (lf 3514795) (lf 9076590794773249785868) (lf 112161729912970)) (node (lf 6789194545579406164104) (lf 918828892922937388) (lf 7305739412282139934768) (lf 6789194545579406164104)) (node (lf 565315) (lf 6715371534432717832222) (lf 565315) (lf 565315)) (node (lf 1810587) (lf 1062926485121359884) (lf 1810587) (lf 1810587))) (node (node (lf 99516071190675) (lf 3359031) (lf 9002803819577788989454) (lf 99516071190675)) (node (lf 131404458745999) (lf 954875276826345539) (lf 7969885260326791331908) (lf 131404458745999)) (node (lf 119311039013063) (lf 7895990182247599030312) (lf 119311039013063) (lf 119311039013063)) (node (lf 1990851) (lf 936845489918836784) (lf 1990851) (lf 1990851))) (node (node (lf 119307280490633) (lf 3178857) (lf 7969885233938512265236) (lf 119307280490633)) (node (lf 9002857885867424645268) (lf 8264916047727113371672) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 100949364644900102929465358) (lf 7527091332868290822190) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68726792233005) (lf 8707529810309797806088) (lf 68726792233005) (lf 68726792233005)))) (node (node (node (lf 13355835527) (lf 7986913337) (lf 8559928838321111941132) (lf 13355835527)) (node (lf 8486285992611741450374) (lf 117660831105052) (lf 8560226089090658467876) (lf 8486285992611741450374)) (node (lf 1466539) (lf 900815587817930780) (lf 1466539) (lf 1466539)) (node (lf 135804653068487) (lf 9298113886230101524552) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 86871016292486) (lf 3277079) (lf 7969885229540465754124) (lf 86871016292486)) (node (lf 1417261) (lf 1135014320159031342) (lf 8707755012281399296048) (lf 1417261)) (node (lf 125907840344261) (lf 7379481342685233922078) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101305045) (lf 936833944174329870) (lf 15101305045) (lf 15101305045))) (node (node (lf 84022336846697872777953286) (lf 3227973) (lf 9076689875064563744782) (lf 84022336846697872777953286)) (node (lf 11215908654132681343016) (lf 1008922871206674499) (lf 8707908145663846449220) (lf 11215908654132681343016)) (node (lf 8560262142083443769540) (lf 864783492666884136) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241477) (lf 972886381565771846) (lf 15638241477) (lf 15638241477))) (node (node (lf 1302559) (lf 3252619) (lf 6493992586751244533782) (lf 1302559)) (node (lf 135802102669491) (lf 7084369463003828371480) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101206729) (lf 9298122879135705120814) (lf 15101206729) (lf 15101206729)) (node (lf 1648378493627318350) (lf 9076536749378697986056) (lf 1648378493627318350) (lf 1648378493627318350))))) (node (node (node (node (lf 1204363) (lf 130857723297968) (lf 7305739390291907379208) (lf 1204363)) (node (lf 237593) (lf 774708756306296856) (lf 9002983967960930648086) (lf 237593)) (node (lf 35737953558569) (lf 1008889885857792024) (lf 35737953558569) (lf 35737953558569)) (node (lf 102762974726248130400632852) (lf 1135006070466002996) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 110512261243017) (lf 2072701) (lf 6493992581253686394892) (lf 110512261243017)) (node (lf 31339370061833) (lf 86866653634590) (lf 9002803832771928522790) (lf 31339370061833)) (node (lf 4362592303) (lf 1135007169977434140) (lf 4362592303) (lf 4362592303)) (node (lf 5973385241) (lf 792718755695558664) (lf 5973385241) (lf 5973385241))) (node (node (lf 5436219405) (lf 3227943) (lf 9076861010750892507148) (lf 5436219405)) (node (lf 103915728511117) (lf 900827140743299136) (lf 7674728341350577111096) (lf 103915728511117)) (node (lf 1646665) (lf 9298023791147809767454) (lf 1646665) (lf 1646665)) (node (lf 794713) (lf 747687700647411739) (lf 794713) (lf 794713))) (node (node (lf 7896026205551489900678) (lf 3440975) (lf 7231862348601457147924) (lf 7896026205551489900678)) (node (lf 31339638579237) (lf 1008889885857382424) (lf 8560262142076933308496) (lf 31339638579237)) (node (lf 100344237589254090412032012) (lf 7379508371979579588652) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040927463) (lf 6124949611188743929864) (lf 16040927463) (lf 16040927463)))) (node (node (node (lf 4630814725) (lf 8389566517) (lf 8560181037701221892104) (lf 4630814725)) (node (lf 1351717) (lf 1008913529116033048) (lf 7231916400593078714404) (lf 1351717)) (node (lf 106115288719529) (lf 954849988058529820) (lf 106115288719529) (lf 106115288719529)) (node (lf 8117540287063797563540) (lf 8265060179407863906358) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 1946263563) (lf 1024065) (lf 8707610877302113878028) (lf 1946263563)) (node (lf 128105521160359) (lf 107213658636328) (lf 7969930279830390702118) (lf 128105521160359)) (node (lf 4362543153) (lf 963882476215304220) (lf 4362543153) (lf 4362543153)) (node (lf 1008925627905638552) (lf 747674506507804684) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 29139004465171) (lf 3457327) (lf 9002749776382260445198) (lf 29139004465171)) (node (lf 91277957943850287122169894) (lf 1135014321366990912) (lf 9076734934150581715000) (lf 91277957943850287122169894)) (node (lf 57729259970569) (lf 9298122870339612098590) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892581) (lf 792724804284579878) (lf 1892581) (lf 1892581))) (node (node (lf 48929945329673) (lf 3211609) (lf 7231952420594004721684) (lf 48929945329673)) (node (lf 103916265447573) (lf 6715371531134182948888) (lf 8781713156148537688168) (lf 103916265447573)) (node (lf 8707854109071898083468) (lf 918828887218683948) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15638241481) (lf 7674485120582419595272) (lf 15638241481) (lf 15638241481)))) (node (node (node (lf 1543626759) (lf 7986667575) (lf 8781713103371979554824) (lf 1543626759)) (node (lf 8412526040113757855906) (lf 105557613084700) (lf 7674728330355460833316) (lf 8412526040113757855906)) (node (lf 417835) (lf 810742494416699420) (lf 417835) (lf 417835)) (node (lf 103367511432038389123694614) (lf 963875879145553984) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 2080497675) (lf 3260681) (lf 7969822179145682452492) (lf 2080497675)) (node (lf 8560118009301034123400) (lf 107213927071788) (lf 9002839867066505691184) (lf 8560118009301034123400)) (node (lf 1614019) (lf 756691604051656734) (lf 1614019) (lf 1614019)) (node (lf 1728715) (lf 1098955283147685900) (lf 1728715) (lf 1728715))) (node (node (lf 117110136316053) (lf 3506487) (lf 7969822180245194080270) (lf 117110136316053)) (node (lf 8781505959783715651726) (lf 1008918479804039244) (lf 9002902928456405270596) (lf 8781505959783715651726)) (node (lf 119310502125705) (lf 7379508369780556333096) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315726437) (lf 1071953478740197424) (lf 7315726437) (lf 7315726437))) (node (node (lf 972861642219094152) (lf 3178861) (lf 9076689878363098628116) (lf 972861642219094152)) (node (lf 65424767508519) (lf 783709903281045528) (lf 65424767508519) (lf 65424767508519)) (node (lf 44535523156041) (lf 7896071250339426730030) (lf 44535523156041) (lf 44535523156041)) (node (lf 13429788191944442740780) (lf 6789077433839769534472) (lf 13429788191944442740780) (lf 13429788191944442740780)))) (node (node (node (lf 7305658333200028598407) (lf 7986815065) (lf 5534689831825006821388) (lf 7305658333200028598407)) (node (lf 26940786663461) (lf 138549404860444) (lf 9076734923155465437220) (lf 26940786663461)) (node (lf 1548349) (lf 963865983540641820) (lf 1548349) (lf 1548349)) (node (lf 9076798002144061571222) (lf 1008918473160114252) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 783713206178758790) (lf 3440925) (lf 9076689873965052117004) (lf 783713206178758790)) (node (lf 26941055082509) (lf 954862087988478004) (lf 7969930285327948841008) (lf 26941055082509)) (node (lf 7822338331541218279556) (lf 8264925058224903012382) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16980353237) (lf 1071941932995690510) (lf 16980353237) (lf 16980353237))) (node (node (lf 87421443301523) (lf 3162439) (lf 9076734911060837531662) (lf 87421443301523)) (node (lf 12953460911) (lf 1135023667417153620) (lf 9076861041537218084932) (lf 12953460911)) (node (lf 8560262142083443769480) (lf 7822320299542938452008) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906676901) (lf 1044949473161969744) (lf 15906676901) (lf 15906676901))) (node (node (lf 122606218043535) (lf 3219847) (lf 7969732112650693017622) (lf 122606218043535)) (node (lf 135802102669479) (lf 7527136356769936703512) (lf 135802102669479) (lf 135802102669479)) (node (lf 5839151123) (lf 8264961099116549947444) (lf 5839151123) (lf 5839151123)) (node (lf 16040943791) (lf 7305658325498614562824) (lf 16040943791) (lf 16040943791)))))) (node (node (node (node (node (lf 155653) (lf 16040960233) (lf 9002758780282980319240) (lf 155653)) (node (lf 8191210140077751713934) (lf 3473789) (lf 7969876227838769135638) (lf 8191210140077751713934)) (node (lf 135801968320663) (lf 9298023787849274884120) (lf 135801968320663) (lf 135801968320663)) (node (lf 14430134419) (lf 7527172400960118521908) (lf 14430134419) (lf 14430134419))) (node (node (lf 40134925950981) (lf 958521) (lf 7674512144379207122956) (lf 40134925950981)) (node (lf 26940786663433) (lf 774708756708950046) (lf 8707908128071660404772) (lf 26940786663433)) (node (lf 4094009373) (lf 918833285130780700) (lf 4094009373) (lf 4094009373)) (node (lf 48934106603593) (lf 9298167936022699835476) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 122889) (lf 3440927) (lf 9002947933666353479692) (lf 122889)) (node (lf 90673421238059478307651620) (lf 1008913530995081268) (lf 8560262124484747264048) (lf 90673421238059478307651620)) (node (lf 47834058006599) (lf 7822230222052832739358) (lf 47834058006599) (lf 47834058006599)) (node (lf 6376054815) (lf 792714906532446228) (lf 6376054815) (lf 6376054815))) (node (node (lf 118208171548823) (lf 3342663) (lf 9076770939857856561166) (lf 118208171548823)) (node (lf 864788446912544936) (lf 1135030259721961539) (lf 9076734941847163109446) (lf 864788446912544936)) (node (lf 15772262603) (lf 8265060171711282511912) (lf 15772262603) (lf 15772262603)) (node (lf 1892455) (lf 1062977065811017832) (lf 1892455) (lf 1892455)))) (node (node (node (lf 7158066364012550996100) (lf 1990771) (lf 9002839845076273135624) (lf 7158066364012550996100)) (node (lf 6510092317) (lf 864774695835664408) (lf 9076897045045469675542) (lf 6510092317)) (node (lf 35737953542185) (lf 9298122867041077215256) (lf 35737953542185) (lf 35737953542185)) (node (lf 119311307530389) (lf 9298167918430513791028) (lf 119311307530389) (lf 119311307530389))) (node (node (lf 900812294652502150) (lf 139104597409980) (lf 7969732107153134878732) (lf 900812294652502150)) (node (lf 89464347826477860678582308) (lf 1008913529518686238) (lf 8707691956389057855526) (lf 89464347826477860678582308)) (node (lf 12953575599) (lf 963875879145439260) (lf 12953575599) (lf 12953575599)) (node (lf 123709622509781) (lf 972862740790706184) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 10035389090457404407816) (lf 3408169) (lf 7969669057857863204878) (lf 10035389090457404407816)) (node (lf 8707709976289488486564) (lf 107215269249088) (lf 9076680890955053170744) (lf 8707709976289488486564)) (node (lf 48933703852103) (lf 9298059819944828796958) (lf 48933703852103) (lf 48933703852103)) (node (lf 1013431976714764496) (lf 882795697320525860) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 31337759301653) (lf 3391829) (lf 9002749779680795328532) (lf 31337759301653)) (node (lf 64325255864341) (lf 6715326495137909162008) (lf 9003056057440805912656) (lf 64325255864341)) (node (lf 130305886871693) (lf 8264961094718503436332) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040911047) (lf 7674476113383164837896) (lf 16040911047) (lf 16040911047)))) (node (node (node (lf 10000375941) (lf 139104664576181) (lf 8560226073697495678984) (lf 10000375941)) (node (lf 88255274414891845003001860) (lf 107212987154460) (lf 8707655926492527198244) (lf 88255274414891845003001860)) (node (lf 101716973658265) (lf 783718697226534940) (lf 101716973658265) (lf 101716973658265)) (node (lf 1761367) (lf 7527172407557188288576) (lf 1761367) (lf 1761367))) (node (node (lf 3020136461) (lf 3219847) (lf 7305703363693911605260) (lf 3020136461)) (node (lf 101716168319113) (lf 783720904101576748) (lf 8781623047872106397734) (lf 101716168319113)) (node (lf 869299194305118384) (lf 1008922871206674460) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 778267) (lf 828747552983023628) (lf 778267) (lf 778267))) (node (node (lf 29139004465157) (lf 3244337) (lf 6789194530728616263694) (lf 29139004465157)) (node (lf 97318524477583) (lf 954873085252239432) (lf 9076770962947600744504) (lf 97318524477583)) (node (lf 99135754527527676485877828) (lf 7527046293573482151976) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925351) (lf 972868789379727398) (lf 1925351) (lf 1925351))) (node (node (lf 84122774184073) (lf 3473755) (lf 9002839851673342902292) (lf 84122774184073)) (node (lf 103915996881045) (lf 8264898033328603856920) (lf 9076897092324469669996) (lf 103915996881045)) (node (lf 43435743043599) (lf 8265105209906579554348) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040960235) (lf 5534689829625983565832) (lf 16040960235) (lf 16040960235)))) (node (node (node (lf 4765048839) (lf 16577781975) (lf 6124958620587021942796) (lf 4765048839)) (node (lf 30239724216359) (lf 112155286855708) (lf 7674737337554715590692) (lf 30239724216359)) (node (lf 1564861) (lf 94563234840604) (lf 1564861) (lf 1564861)) (node (lf 122610110881943) (lf 8265105220901695832128) (lf 122610110881943) (lf 122610110881943))) (node (node (lf 25840603750411) (lf 3490065) (lf 7674728317161321299980) (lf 25840603750411)) (node (lf 7181033515) (lf 864786796906020910) (lf 8707746005082144538672) (lf 7181033515)) (node (lf 46734412161093) (lf 7379472335485979164702) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389402717) (lf 738675560569667598) (lf 8389402717) (lf 8389402717))) (node (node (lf 954862087049461892) (lf 3391803) (lf 7969876223440722624526) (lf 954862087049461892)) (node (lf 3288719405) (lf 117653516173379) (lf 9002947964452679057476) (lf 3288719405)) (node (lf 128107668906181) (lf 7084369471799921393704) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315693637) (lf 891820486613844036) (lf 7315693637) (lf 7315693637))) (node (node (lf 237595) (lf 3244399) (lf 9002983966861419020308) (lf 237595)) (node (lf 93694038668630720082395158) (lf 7084360455804573614104) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5436448841) (lf 7822338317239982850094) (lf 5436448841) (lf 5436448841)) (node (lf 15906676909) (lf 6789140484234552836104) (lf 15906676909) (lf 15906676909))))) (node (node (node (node (lf 1204357) (lf 16040927409) (lf 7969786148149640167432) (lf 1204357)) (node (lf 6509813789) (lf 138551552344099) (lf 8560181045397803286550) (lf 6509813789)) (node (lf 9076626847213796245654) (lf 8265042148516679974936) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 64327403610181) (lf 8265042163909842763828) (lf 64327403610181) (lf 64327403610181))) (node (node (lf 79791760605869319544422404) (lf 860249) (lf 6051207673089068548108) (lf 79791760605869319544422404)) (node (lf 57727112241161) (lf 864780749256523806) (lf 6789194543922755797030) (lf 57727112241161)) (node (lf 12953559213) (lf 1135006070465789980) (lf 12953559213) (lf 12953559213)) (node (lf 5973401673) (lf 698134917183275016) (lf 5973401673) (lf 5973401673))) (node (node (lf 663567) (lf 3195173) (lf 9002983962463372509196) (lf 663567)) (node (lf 97318390292645) (lf 864791194952532022) (lf 9076770958549554233392) (lf 97318390292645)) (node (lf 98531217821732469624815622) (lf 8264961087021922041886) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15101321375) (lf 1062934734143586324) (lf 15101321375) (lf 15101321375))) (node (node (lf 118208171532435) (lf 3457353) (lf 9076861011850404134926) (lf 118208171532435)) (node (lf 7717969971) (lf 783709901133414424) (lf 9002983994349209714758) (lf 7717969971)) (node (lf 1679437) (lf 9298122875837170237480) (lf 1679437) (lf 1679437)) (node (lf 7047274535) (lf 1108015258624950299) (lf 7047274535) (lf 7047274535)))) (node (node (node (lf 2483101701) (lf 16577880275) (lf 7969876220142187741192) (lf 2483101701)) (node (lf 303139) (lf 918817891968114712) (lf 7674593222366639472676) (lf 303139)) (node (lf 3825639449) (lf 783713199668314140) (lf 3825639449) (lf 3825639449)) (node (lf 134704738771141) (lf 8265006136212335362102) (lf 134704738771141) (lf 134704738771141))) (node (node (lf 80396297311661228071944203) (lf 16577847487) (lf 6494001588452941152268) (lf 80396297311661228071944203)) (node (lf 101716168335525) (lf 878296496611885096) (lf 7674728331454972461094) (lf 101716168335525)) (node (lf 12819292319) (lf 109956397858844) (lf 12819292319) (lf 12819292319)) (node (lf 123709622509721) (lf 1098963530357309448) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 10134659219) (lf 3391789) (lf 7231862345302922264590) (lf 10134659219)) (node (lf 8707709976289488437388) (lf 963877535526600768) (lf 8707755016679445807160) (lf 8707709976289488437388)) (node (lf 48933166964745) (lf 963857187447881758) (lf 48933166964745) (lf 48933166964745)) (node (lf 123709823844560) (lf 936838890701586468) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 5972893719) (lf 3359063) (lf 7305658332095684329492) (lf 5972893719)) (node (lf 93091568025198314593337364) (lf 711652309242986520) (lf 8707908156658962727000) (lf 93091568025198314593337364)) (node (lf 121509793800333) (lf 7896071249239915102252) (lf 121509793800333) (lf 121509793800333)) (node (lf 15503777959) (lf 8781280757807751200776) (lf 15503777959) (lf 15503777959)))) (node (node (node (lf 13221666949) (lf 1135041812513980628) (lf 8560262102494514708488) (lf 13221666949)) (node (lf 125905692598437) (lf 94562496643100) (lf 7231952429390097743908) (lf 125905692598437)) (node (lf 833265998702641304) (lf 900812289282998300) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 52232641372183) (lf 8265042170506912530496) (lf 52232641372183) (lf 52232641372183))) (node (node (lf 94567463469188) (lf 3350935) (lf 8707655913298387664908) (lf 94567463469188)) (node (lf 128105521225897) (lf 864785697394393132) (lf 9076843010646034153510) (lf 128105521225897)) (node (lf 106115624272048) (lf 1135030259721961500) (lf 106115624272048) (lf 106115624272048)) (node (lf 1827037) (lf 936825696562053132) (lf 1827037) (lf 1827037))) (node (node (lf 83418980840616371656237074) (lf 3473717) (lf 7969786151448175050766) (lf 83418980840616371656237074)) (node (lf 96218744414351) (lf 1135017065582231619) (lf 9076861034940148318264) (lf 96218744414351)) (node (lf 119310502125765) (lf 7379481348182792060968) (lf 119310502125765) (lf 119310502125765)) (node (lf 1990891) (lf 828759098861748272) (lf 1990891) (lf 1990891))) (node (node (lf 119307280507017) (lf 3162467) (lf 8560172037099036901396) (lf 119307280507017)) (node (lf 9002857885867424759956) (lf 774702704026288152) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 100949364644900102929465414) (lf 7527082325669036064814) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943787) (lf 7305577260705321746440) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 13355786375) (lf 974965) (lf 7305550241306580729868) (lf 13355786375)) (node (lf 100617059377319) (lf 116553870237724) (lf 9002902910864219226148) (lf 100617059377319)) (node (lf 1564851) (lf 1135001672419213340) (lf 1564851) (lf 1564851)) (node (lf 135804116164807) (lf 963880277192065096) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 96217938911371) (lf 3293461) (lf 9002893890470824935436) (lf 96217938911371)) (node (lf 15772016811) (lf 1008901984982138926) (lf 7674737344151785357360) (lf 15772016811)) (node (lf 97926681115941660810297348) (lf 8264916051025648255006) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8389369933) (lf 828747553117241358) (lf 8389369933) (lf 8389369933))) (node (node (lf 47832447000599) (lf 3547567) (lf 7674737325460087685134) (lf 47832447000599)) (node (lf 3288703017) (lf 963886874261880867) (lf 8781623064364780814404) (lf 3288703017)) (node (lf 119311039013001) (lf 8264961092519480180776) (lf 119311039013001) (lf 119311039013001)) (node (lf 6778560549) (lf 1062957274601717828) (lf 6778560549) (lf 6778560549))) (node (node (lf 1269899) (lf 3482023) (lf 9076861015148939018260) (lf 1269899)) (node (lf 93696104730989123407757334) (lf 7896017195049270280216) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709085556937) (lf 1135002771931119662) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104127393965) (lf 8560027915313891016712) (lf 139104127393965) (lf 139104127393965))))) (node (node (node (node (lf 1204359) (lf 15906513073) (lf 9002803816279254106120) (lf 1204359)) (node (lf 532511) (lf 734173610880778264) (lf 9076734915458884042774) (lf 532511)) (node (lf 31339772813353) (lf 9298077831044803428376) (lf 31339772813353) (lf 31339772813353)) (node (lf 64327135043605) (lf 8265060178308352278580) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 92919001325701) (lf 1024123) (lf 7305586270103599759372) (lf 92919001325701)) (node (lf 31338833158153) (lf 900806791725080606) (lf 7969786164642314584102) (lf 31338833158153)) (node (lf 16980091053) (lf 100060793061404) (lf 16980091053) (lf 16980091053)) (node (lf 6510288981) (lf 738675560167014408) (lf 6510288981) (lf 6510288981))) (node (node (lf 5435924489) (lf 3326245) (lf 9076842996352382992396) (lf 5435924489)) (node (lf 103915728511141) (lf 1008913531129298998) (lf 9003074054247129382960) (lf 103915728511141)) (node (lf 1035937878814244998) (lf 7822284265248361283614) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1843297) (lf 936833944711200790) (lf 1843297) (lf 1843297))) (node (node (lf 7895918115861830975622) (lf 3490125) (lf 8707538824106122330132) (lf 7895918115861830975622)) (node (lf 16308953267) (lf 918817891967795224) (lf 9076843028238220197958) (lf 16308953267)) (node (lf 59928820162573) (lf 783720898397323308) (lf 59928820162573) (lf 59928820162573)) (node (lf 7986798663) (lf 5460866824533992112136) (lf 7986798663) (lf 7986798663)))) (node (node (node (lf 4630618117) (lf 7852679253) (lf 9076680864566774104072) (lf 4630618117)) (node (lf 1368227) (lf 963853888912908312) (lf 9002758795676143108132) (lf 1368227)) (node (lf 94298575369917379513745432) (lf 900806791724777500) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 121510330671253) (lf 8265042165009354391606) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 11476787339) (lf 15973728446) (lf 7674593209172499939340) (lf 11476787339)) (node (lf 97318121824393) (lf 900827139132686376) (lf 7674737338654227218470) (lf 97318121824393)) (node (lf 1564831) (lf 1135017065582231580) (lf 1564831) (lf 1564831)) (node (lf 119311307448473) (lf 698140415009931276) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 14161207443) (lf 3359023) (lf 8560027918612425900046) (lf 14161207443)) (node (lf 61026184060943) (lf 1008913531800387648) (lf 7969930289725995352120) (lf 61026184060943)) (node (lf 44535120437257) (lf 8265096195010743402526) (lf 44535120437257) (lf 44535120437257)) (node (lf 843843) (lf 1071946881670430756) (lf 843843) (lf 843843))) (node (node (lf 3825410069) (lf 3490135) (lf 7969786154746709934100) (lf 3825410069)) (node (lf 134702591025331) (lf 9297870665461944008728) (lf 8781713147352444665944) (lf 134702591025331)) (node (lf 8707800064226900869260) (lf 7822320301741961707564) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13282128667113555558440) (lf 6493893499862860808200) (lf 13282128667113555558440) (lf 13282128667113555558440)))) (node (node (node (lf 1543577607) (lf 1135041811574325428) (lf 9076770936559321677832) (lf 1543577607)) (node (lf 99517413499013) (lf 107214061027356) (lf 8560118002699601379364) (lf 99517413499013)) (node (lf 499739) (lf 1008898681950502940) (lf 499739) (lf 499739)) (node (lf 103367511432038939215151126) (lf 7896125303430559924288) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 918828891447050372) (lf 3547567) (lf 7231952416195958210572) (lf 918828891447050372)) (node (lf 8560118009301034123428) (lf 918828887084392492) (lf 7674674293757002055728) (lf 8560118009301034123428)) (node (lf 581699) (lf 7084306415907579953182) (lf 581699) (lf 581699)) (node (lf 1827027) (lf 1062934733606715404) (lf 1827027) (lf 1827027))) (node (node (lf 117108257235091) (lf 3408183) (lf 9076590795872761413646) (lf 117108257235091)) (node (lf 7010555477762724118670) (lf 954875284275494988) (lf 8560181070686570725444) (lf 7010555477762724118670)) (node (lf 128107132035271) (lf 8264925063722461151272) (lf 128107132035271) (lf 128107132035271)) (node (lf 1990819) (lf 972874286937866288) (lf 1990819) (lf 1990819))) (node (node (lf 119309428007061) (lf 3211625) (lf 8560181044298291658772) (lf 119309428007061)) (node (lf 1499191) (lf 9297933715856727310360) (lf 1499191) (lf 1499191)) (node (lf 100949364644900102929432590) (lf 8264961095818015064110) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13429788191944845590604) (lf 9002677715489687502856) (lf 13429788191944845590604) (lf 13429788191944845590604)))) (node (node (node (lf 11208417415) (lf 974953) (lf 8707502790911056789516) (lf 11208417415)) (node (lf 8486322021408760414342) (lf 123156241842204) (lf 8707800041680603316260) (lf 8486322021408760414342)) (node (lf 1466523) (lf 918829986595848220) (lf 1466523) (lf 1466523)) (node (lf 135804116066455) (lf 8265105225299742343240) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 95667109314694) (lf 3326231) (lf 8560181039900245147660) (lf 95667109314694)) (node (lf 26941055131685) (lf 864790095440904244) (lf 8781541988576371720240) (lf 26941055131685)) (node (lf 125908377247941) (lf 7527055295275178770462) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101305037) (lf 972862741193359374) (lf 15101305037) (lf 15101305037))) (node (node (lf 84023517438318590189256710) (lf 3260741) (lf 7969930266636251168782) (lf 84023517438318590189256710)) (node (lf 106114751783085) (lf 1008922877850550356) (lf 9003056050843736145988) (lf 106114751783085)) (node (lf 7969930299079227113608) (lf 7896071247040891846696) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638241445) (lf 1044943975603830854) (lf 15638241445) (lf 15638241445))) (node (node (lf 2080563215) (lf 3309943) (lf 7231862349700968775702) (lf 2080563215)) (node (lf 105015777091751) (lf 7379517368183718068248) (lf 105015777091751) (lf 105015777091751)) (node (lf 123159329734856) (lf 9298167915131978907694) (lf 123159329734856) (lf 123159329734856)) (node (lf 1648378493627318318) (lf 6494001586253917896712) (lf 1648378493627318318) (lf 1648378493627318318))))) (node (node (node (node (lf 1335435) (lf 1071986469257216176) (lf 7674674271766769500168) (lf 1335435)) (node (lf 4362313753) (lf 810737553325326360) (lf 9076770944255903072278) (lf 4362313753)) (node (lf 35737953558553) (lf 1134990677303214104) (lf 35737953558553) (lf 35737953558553)) (node (lf 102762974726246480931749908) (lf 7896161325630509187124) (lf 102762974726246480931749908) (lf 102762974726246480931749908))) (node (node (lf 756688309476966532) (lf 8389566573) (lf 6789140486433576091660) (lf 756688309476966532)) (node (lf 57728186064937) (lf 954849988058832926) (lf 7305739406784581795878) (lf 57728186064937)) (node (lf 4228309039) (lf 900825483422728220) (lf 4228309039) (lf 4228309039)) (node (lf 6510288969) (lf 828747552714588168) (lf 6510288969) (lf 6510288969))) (node (node (lf 401417) (lf 3260711) (lf 6051198666989325418510) (lf 401417)) (node (lf 130304007577741) (lf 918839888039215168) (lf 7969876246530466807864) (lf 130304007577741)) (node (lf 44535120453701) (lf 7527172388865490616350) (lf 44535120453701) (lf 44535120453701)) (node (lf 794705) (lf 747687708499165220) (lf 794705) (lf 794705))) (node (node (lf 7896026205551422750854) (lf 3457359) (lf 7305649324896429572116) (lf 7896026205551422750854)) (node (lf 31339638579221) (lf 1134990677302804504) (lf 8707836094666878156880) (lf 31339638579221)) (node (lf 100344827939109294114947084) (lf 7527082324569524437036) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577798375) (lf 6493884492663606050824) (lf 16577798375) (lf 16577798375)))) (node (node (node (lf 9463472261) (lf 7852564533) (lf 8707754990291166740488) (lf 9463472261)) (node (lf 29140078370853) (lf 1134996726496591896) (lf 7305703376888051138596) (lf 29140078370853)) (node (lf 106115288719513) (lf 963857187447488540) (lf 106115288719513) (lf 106115288719513)) (node (lf 9003002018649834406036) (lf 8265096208204882935862) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 3020005387) (lf 794689) (lf 9002758782482003574796) (lf 3020005387)) (node (lf 128104447402121) (lf 1008898686447255592) (lf 8560226090190170095654) (lf 128104447402121)) (node (lf 532537) (lf 1008918473160097820) (lf 532537) (lf 532537)) (node (lf 977398781112287384) (lf 747682759690207244) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 46732801122323) (lf 3506479) (lf 9076536752677232869390) (lf 46732801122323)) (node (lf 91277957943850287122169870) (lf 918844280247222339) (lf 8560262128882793775160) (lf 91277957943850287122169870)) (node (lf 57730333810761) (lf 9298167906335885885470) (lf 57730333810761) (lf 57730333810761)) (node (lf 1925349) (lf 828753601303609382) (lf 1925349) (lf 1925349))) (node (node (lf 3825410057) (lf 3277145) (lf 7305739396888977145876) (lf 3825410057)) (node (lf 134702859493557) (lf 7084306412609045069848) (lf 9003074085033454960744) (lf 134702859493557)) (node (lf 61028331806791) (lf 7822338316140471222316) (lf 61028331806791) (lf 61028331806791)) (node (lf 15638241449) (lf 7969633025762309292040) (lf 15638241449) (lf 15638241449)))) (node (node (node (lf 2617368583) (lf 65428660084791) (lf 9003074032256896827400) (lf 2617368583)) (node (lf 8412490009117514285188) (lf 107215269134364) (lf 7969876235535350530084) (lf 8412490009117514285188)) (node (lf 417819) (lf 819749693805658140) (lf 417819) (lf 417819)) (node (lf 119311441748167) (lf 1008911876090347584) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 5301723147) (lf 3293449) (lf 8560117989505461846028) (lf 5301723147)) (node (lf 8560118009301034107016) (lf 1008900885470511148) (lf 7305793455477668479024) (lf 8560118009301034107016)) (node (lf 1630403) (lf 7822176178857304195102) (lf 1630403) (lf 1630403)) (node (lf 1728667) (lf 1107970729880502284) (lf 1728667) (lf 1728667))) (node (node (lf 810731505810817156) (lf 3522871) (lf 8560117990604973473806) (lf 810731505810817156)) (node (lf 8781505959783715618958) (lf 1135019264605519939) (lf 9076689904751377694788) (lf 8781505959783715618958)) (node (lf 128106595147913) (lf 7527082322370501181480) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852597349) (lf 1044936279022436408) (lf 7852597349) (lf 7852597349))) (node (node (lf 972878684850667668) (lf 3195245) (lf 8560226080294565445652) (lf 972878684850667668)) (node (lf 65424767508503) (lf 7822203197156533583896) (lf 65424767508503) (lf 65424767508503)) (node (lf 53331750412365) (lf 8265006131814288850990) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980484331) (lf 7969669054559328321544) (lf 16980484331) (lf 16980484331)))) (node (node (node (lf 1122313) (lf 7986815033) (lf 6051198665889813790732) (lf 1122313)) (node (lf 31338833174565) (lf 138546787147804) (lf 8560262117887677497380) (lf 31338833174565)) (node (lf 4362575925) (lf 1008901980485435420) (lf 4362575925) (lf 4362575925)) (node (lf 9076770979996205891734) (lf 1135019264605536332) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 1006739465) (lf 3473693) (lf 7969930265536739541004) (lf 1006739465)) (node (lf 59926672416805) (lf 954862082686738484) (lf 8560226095687728234544) (lf 59926672416805)) (node (lf 8412634141899923931268) (lf 9297942726354516951070) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16980353229) (lf 738675560972320788) (lf 16980353229) (lf 16980353229))) (node (node (lf 100615582834835) (lf 3211591) (lf 8560262105793049591822) (lf 100615582834835)) (node (lf 106114751766697) (lf 1008923970718318659) (lf 7969930297422576746566) (lf 106114751766697)) (node (lf 8560262142083443753096) (lf 7896107275837910876200) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443547845) (lf 1062963871671484496) (lf 16443547845) (lf 16443547845))) (node (node (lf 855771350710796430) (lf 3375485) (lf 8560027923010472411158) (lf 855771350710796430)) (node (lf 135802102669463) (lf 864774696573861912) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430150867) (lf 7822284277342989189172) (lf 14430150867) (lf 14430150867)) (node (lf 1958119) (lf 7674593206973476683784) (lf 1958119) (lf 1958119)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 16040960209) (lf 7231916385199915925512) (lf 77978150488493595035746308)) (node (lf 2080612377) (lf 3506557) (lf 8707745990788493377558) (lf 2080612377)) (node (lf 7010591510958326464662) (lf 900803493592891416) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8929188018558074372242) (lf 900818886755680308) (lf 8929188018558074372242) (lf 8929188018558074372242))) (node (node (lf 2751668233) (lf 7852597337) (lf 8559955859918876213260) (lf 2751668233)) (node (lf 57727649128487) (lf 878296495940796446) (lf 9003056033251550101540) (lf 57727649128487)) (node (lf 8389107757) (lf 98961281417244) (lf 8389107757) (lf 8389107757)) (node (lf 5973401685) (lf 9298167937122211463254) (lf 5973401685) (lf 5973401685))) (node (node (lf 3288457225) (lf 3473695) (lf 8560262104693537964044) (lf 3288457225)) (node (lf 90673421184014633310388236) (lf 1135006073083625524) (lf 8707836077074692112432) (lf 90673421184014633310388236)) (node (lf 98531217821735768226848834) (lf 8264952079822667284510) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 6375989279) (lf 882790749048438804) (lf 6375989279) (lf 6375989279))) (node (node (lf 118207768879239) (lf 3375433) (lf 8707908115977032499214) (lf 118207768879239)) (node (lf 1466419) (lf 1135030264486920288) (lf 8560262136579375169606) (lf 1466419)) (node (lf 13758980235) (lf 963862685006020648) (lf 13758980235) (lf 13758980235)) (node (lf 7449944167) (lf 1071984265065775208) (lf 7449944167) (lf 7449944167)))) (node (node (node (lf 1089541) (lf 111830139851395719213236274) (lf 9076626821371245559816) (lf 1089541)) (node (lf 532505) (lf 878307490654584856) (lf 6494001601647080685604) (lf 532505)) (node (lf 35737953542169) (lf 9298167903037351002136) (lf 35737953542169) (lf 35737953542169)) (node (lf 134704470319301) (lf 7379562420672666271798) (lf 134704470319301) (lf 134704470319301))) (node (node (lf 900812294652502148) (lf 139104597278908) (lf 8560027917512914272268) (lf 900812294652502148)) (node (lf 89464347826474012186542088) (lf 1134996726899245086) (lf 9002839861568947552294) (lf 89464347826474012186542088)) (node (lf 12953575583) (lf 1008911876090232860) (lf 12953575583) (lf 12953575583)) (node (lf 119311441764553) (lf 1044920334828765192) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 1204243) (lf 3424553) (lf 6125057700878335901710) (lf 1204243)) (node (lf 8707655931444491223180) (lf 954868685058244672) (lf 7674737348549831868472) (lf 8707655931444491223180)) (node (lf 57729796874311) (lf 918821190637289502) (lf 57729796874311) (lf 57729796874311)) (node (lf 123709958095064) (lf 891802896575283236) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 48929945346069) (lf 3424597) (lf 6494001592850987663380) (lf 48929945346069)) (node (lf 64324987297813) (lf 7084261376612771282968) (lf 9076843033735778336848) (lf 64324987297813)) (node (lf 130306155323589) (lf 7379562415175108132908) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040911015) (lf 7969624018563054534664) (lf 16040911015) (lf 16040911015)))) (node (node (node (lf 11074117765) (lf 139104664461525) (lf 8707800026287440527368) (lf 11074117765)) (node (lf 88255274414894044026257412) (lf 92369915805724) (lf 8781442902787499622436) (lf 88255274414894044026257412)) (node (lf 106115288604825) (lf 810740295393411100) (lf 106115288604825) (lf 106115288604825)) (node (lf 65426915254343) (lf 900825483825446976) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 5167620109) (lf 3260675) (lf 7674638245168773726220) (lf 5167620109)) (node (lf 128105521160357) (lf 878297596391964716) (lf 9076770953051996094502) (lf 128105521160357)) (node (lf 869299194305118384) (lf 1135023662652096540) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 680011) (lf 882790748511567884) (lf 680011) (lf 680011))) (node (node (lf 46732801187861) (lf 3375413) (lf 7231916388498450808846) (lf 46732801187861)) (node (lf 131403519221927) (lf 963880277192015939) (lf 8707908139066776682552) (lf 131403519221927)) (node (lf 99135164195684672269221896) (lf 7895981175048344272936) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990887) (lf 1044926383417786406) (lf 1990887) (lf 1990887))) (node (node (lf 101715094462613) (lf 3539291) (lf 7305793440084505690132) (lf 101715094462613)) (node (lf 134702322458773) (lf 7084324427007554584600) (lf 134702322458773) (lf 134702322458773)) (node (lf 61029271330887) (lf 9298122878036193493036) (lf 61029271330887) (lf 61029271330887)) (node (lf 15906726091) (lf 6051198663690790535176) (lf 15906726091) (lf 15906726091)))) (node (node (node (lf 9597689991) (lf 16577781943) (lf 6493893502061884063756) (lf 9597689991)) (node (lf 88859811084653856798556166) (lf 112163272884252) (lf 7969885242734605287460) (lf 88859811084653856798556166)) (node (lf 1548467) (lf 954857684640038940) (lf 1548467) (lf 1548467)) (node (lf 135804250415303) (lf 9298122889031309770816) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 43432789794827) (lf 3178773) (lf 7969876222341210996748) (lf 43432789794827)) (node (lf 11745468587) (lf 864786790463569966) (lf 8781532981377116962864) (lf 11745468587)) (node (lf 97926681115943860034904130) (lf 7527046288075924013086) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6241820749) (lf 738668412469018638) (lf 6241820749) (lf 6241820749))) (node (node (lf 954862087250813060) (lf 3440955) (lf 8560172033800502018062) (lf 954862087250813060)) (node (lf 35737416622121) (lf 123151745400899) (lf 9076734940747651481668) (lf 35737416622121)) (node (lf 119310502109321) (lf 7379517376979811090472) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315693605) (lf 936856485035114564) (lf 7315693605) (lf 7315693605))) (node (node (lf 253979) (lf 3285391) (lf 9076770943156391444500) (lf 253979)) (node (lf 93696104730989123407855654) (lf 7527082313574408159256) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510223437) (lf 8265060175009817395246) (lf 6510223437) (lf 6510223437)) (node (lf 16980484301) (lf 7305649318299359805448) (lf 16980484301) (lf 16980484301))))) (node (node (node (node (lf 1335429) (lf 16040730801) (lf 8560081958509419560968) (lf 1335429)) (node (lf 253977) (lf 89620398440472) (lf 9076689879462610255894) (lf 253977)) (node (lf 9076653869361651826838) (lf 7822338305145354944536) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48933972254741) (lf 9298059832039456702516) (lf 48933972254741) (lf 48933972254741))) (node (node (lf 92919001325703) (lf 860217) (lf 6124994649384040972300) (lf 92919001325703)) (node (lf 31339370061861) (lf 864777994370547742) (lf 7231916401692590342182) (lf 31339370061861)) (node (lf 16980123837) (lf 864791188308672540) (lf 16980123837) (lf 16980123837)) (node (lf 48934106505241) (lf 698136016694919176) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 5436219407) (lf 3227941) (lf 9076770938758344933388) (lf 5436219407)) (node (lf 97318390292621) (lf 864791188510081078) (lf 8707908134668730171440) (lf 97318390292621)) (node (lf 98531217821735768159698950) (lf 7379562407478526738462) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1827031) (lf 1071941933398343700) (lf 1827031) (lf 1827031))) (node (node (lf 118208171532423) (lf 3391821) (lf 6493929535256949604372) (lf 118208171532423)) (node (lf 12282405043) (lf 810731499300290584) (lf 9076770970644182138950) (lf 12282405043)) (node (lf 42336231399437) (lf 9298167911833444024360) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986864231) (lf 1108015261108060268) (lf 7986864231) (lf 7986864231)))) (node (node (node (lf 4630585349) (lf 16577880243) (lf 8560172030501967134728) (lf 4630585349)) (node (lf 319523) (lf 918841536568459288) (lf 7969741127546529169444) (lf 319523)) (node (lf 4362543145) (lf 810734797835190300) (lf 4362543145) (lf 4362543145)) (node (lf 119311307415701) (lf 7527172402059630149686) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 9597722763) (lf 16510730462) (lf 6789149493632830849036) (lf 9597722763)) (node (lf 92919941079177) (lf 783718705078321192) (lf 7969876236634862157862) (lf 92919941079177)) (node (lf 1564855) (lf 954873077803057180) (lf 1564855) (lf 1564855)) (node (lf 119311441666201) (lf 1107970729612066824) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 12013707411) (lf 3440941) (lf 7305649321597894688782) (lf 12013707411)) (node (lf 1433647) (lf 1008911876090232867) (lf 8781541992974418231352) (lf 1433647)) (node (lf 57729259986953) (lf 1008893184392675358) (lf 57729259986953) (lf 57729259986953)) (node (lf 843877) (lf 972867689868099620) (lf 843877) (lf 843877))) (node (node (lf 31337759301641) (lf 3408215) (lf 7969741118750436147220) (lf 31337759301641)) (node (lf 93091568007182266614972436) (lf 7822131139562495524888) (lf 8781695132953935151192) (lf 93091568007182266614972436)) (node (lf 130305886822541) (lf 8265006130714777223212) (lf 130305886822541) (lf 130305886822541)) (node (lf 1908841) (lf 9002641686692668473352) (lf 1908841) (lf 1908841)))) (node (node (node (lf 13221798021) (lf 1135041812513980596) (lf 8707836055084459556872) (lf 13221798021)) (node (lf 99517145063557) (lf 107213926793244) (lf 7305739405685070168100) (lf 99517145063557)) (node (lf 864792845495894168) (lf 918826688060915740) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 65426780905495) (lf 9298059838636526469184) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 112159649513604) (lf 3449251) (lf 8781442889593360089100) (lf 112159649513604)) (node (lf 128104984289417) (lf 878307491996762156) (lf 9076861025044543668262) (lf 128104984289417)) (node (lf 106115490054320) (lf 6346436652957855711262) (lf 106115490054320) (lf 106115490054320)) (node (lf 1810643) (lf 972862741059141644) (lf 1810643) (lf 1810643))) (node (node (lf 83418980840614172431630340) (lf 3506485) (lf 8560081961807954444302) (lf 83418980840614172431630340)) (node (lf 131403384971407) (lf 1135017070347386952) (lf 9076897063737167347768) (lf 131403384971407)) (node (lf 128106595147973) (lf 7527055300772736909352) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925315) (lf 882802294390292528) (lf 1925315) (lf 1925315))) (node (node (lf 119309428007063) (lf 3195235) (lf 9076680871163843870740) (lf 119309428007063)) (node (lf 9002839869819446395028) (lf 7822194189957278826520) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 100948774286038799349235726) (lf 8264952088618760306734) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1071986469458493610) (lf 7674512142180183867400) (lf 1071986469458493610) (lf 1071986469458493610)))) (node (node (node (lf 10134610055) (lf 7986913385) (lf 7674485122781442850828) (lf 10134610055)) (node (lf 6715398561535624495238) (lf 116561319460892) (lf 9076689887159191650340) (lf 6715398561535624495238)) (node (lf 1564843) (lf 819750793317302300) (lf 1564843) (lf 1564843)) (node (lf 118211661586583) (lf 1008916274136858696) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 96217938911367) (lf 3162391) (lf 9076680866765797359628) (lf 96217938911367)) (node (lf 15771984011) (lf 1008901980485607470) (lf 7969885249331675054128) (lf 15771984011)) (node (lf 97926681115943859833552900) (lf 6641611579735509680158) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6241755165) (lf 882790748645785614) (lf 6241755165) (lf 6241755165))) (node (node (lf 47832446984211) (lf 3178821) (lf 7969885230639977381902) (lf 47832446984211)) (node (lf 4362477613) (lf 963886874261880899) (lf 9002983993249698086980) (lf 4362477613)) (node (lf 128107132035209) (lf 7379562412976084877352) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906709733) (lf 1071964473856475204) (lf 15906709733) (lf 15906709733))) (node (node (lf 1946329101) (lf 3391859) (lf 9076897043945958047764) (lf 1946329101)) (node (lf 101717107957927) (lf 8264952076524132401176) (lf 101717107957927) (lf 101717107957927)) (node (lf 14027432137) (lf 8265096203806836424750) (lf 14027432137) (lf 14027432137)) (node (lf 9298226494919463764140) (lf 8707601867903835865096) (lf 9298226494919463764140) (lf 9298226494919463764140))))) (node (node (node (node (lf 1335431) (lf 15638077617) (lf 9076590792574226530312) (lf 1335431)) (node (lf 794655) (lf 711652308504789016) (lf 8707836062781040951318) (lf 794655)) (node (lf 31339772813337) (lf 954846689524039704) (lf 31339772813337) (lf 31339772813337)) (node (lf 102762974726248130400632900) (lf 954862082686828596) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 110511187370117) (lf 1007731) (lf 8559964867118130970636) (lf 110511187370117)) (node (lf 57728185999397) (lf 900827138461597726) (lf 8560081975002093977638) (lf 57728185999397)) (node (lf 1135012671898681516) (lf 954863182198259740) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 5973385289) (lf 747672307484549128) (lf 5973385289) (lf 5973385289))) (node (node (lf 401421) (lf 3162407) (lf 8781713105571002810380) (lf 401421)) (node (lf 97318390243469) (lf 900825489529700416) (lf 9076861030542101807152) (lf 97318390243469)) (node (lf 8486466154191170060422) (lf 7896071241543333707806) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6510288977) (lf 1044920335768289302) (lf 6510288977) (lf 6510288977))) (node (node (lf 7896026205551489900690) (lf 3359055) (lf 6125057704176870785044) (lf 7896026205551489900690)) (node (lf 8929043885775664726162) (lf 83568118431768) (lf 9076861042636729712710) (lf 8929043885775664726162)) (node (lf 59928551661581) (lf 7895990184446622285868) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986798631) (lf 5534653800828964536328) (lf 7986798631) (lf 7986798631)))) (node (node (node (lf 2483200005) (lf 7852679221) (lf 7674737322161552801800) (lf 2483200005)) (node (lf 1400995) (lf 1008895936929988632) (lf 9076545771971115532324) (lf 1400995)) (node (lf 106115288719541) (lf 918821190502694940) (lf 106115288719541) (lf 106115288719541)) (node (lf 134704470204565) (lf 9298059833138968330294) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 13624270987) (lf 135255903944894) (lf 7969741114352389636108) (lf 13624270987)) (node (lf 128104984289447) (lf 918826693899681832) (lf 7969885243834116915238) (lf 128104984289447)) (node (lf 1581121) (lf 112155421147164) (lf 1581121) (lf 1581121)) (node (lf 123709622395033) (lf 738675560435449868) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 7748434236364146507923) (lf 3408175) (lf 8707601871202370748430) (lf 7748434236364146507923)) (node (lf 61026049777679) (lf 1135012670153392192) (lf 8560226100085774745656) (lf 61026049777679)) (node (lf 57730333745221) (lf 9298113863140357341214) (lf 57730333745221) (lf 57730333745221)) (node (lf 942187) (lf 1098968479434702884) (lf 942187) (lf 942187))) (node (node (lf 5972893717) (lf 3539287) (lf 8707655917696434176020) (lf 5972893717)) (node (lf 99517816152213) (lf 6346436649659320827928) (lf 9076861052532334362712) (lf 99517816152213)) (node (lf 8707854109071898132620) (lf 7896107278036934131756) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15638257865) (lf 7231763262812585050120) (lf 15638257865) (lf 15638257865)))) (node (node (node (lf 2617319431) (lf 2023543) (lf 8707908112678497615880) (lf 2617319431)) (node (lf 125906229502117) (lf 98966985670684) (lf 9002839860469435924516) (lf 125906229502117)) (node (lf 1007677) (lf 1134999473395925020) (lf 1007677) (lf 1007677)) (node (lf 103367511405016791359471638) (lf 8265060184905422045248) (lf 103367511405016791359471638) (lf 103367511405016791359471638))) (node (node (lf 112161729912964) (lf 3178761) (lf 7305739392490930634764) (lf 112161729912964)) (node (lf 8560081976655523119240) (lf 918841537910636588) (lf 7969822198936891752496) (lf 8560081976655523119240)) (node (lf 614467) (lf 7379454321087469649950) (lf 614467) (lf 614467)) (node (lf 1827019) (lf 1071941932861472780) (lf 1827019) (lf 1827019))) (node (node (lf 99516071190661) (lf 3424567) (lf 7305739393590442262542) (lf 99516071190661)) (node (lf 8781505959783715651750) (lf 963882476215304259) (lf 8707755023276515573828) (lf 8781505959783715651750)) (node (lf 114912455614601) (lf 9297942731852075089960) (lf 114912455614601) (lf 114912455614601)) (node (lf 8929278100447367282850) (lf 1044931880975925296) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 119309428007049) (lf 3309929) (lf 8707754996888236507156) (lf 119309428007049)) (node (lf 34638441930791) (lf 7084333434206809341976) (lf 34638441930791) (lf 34638441930791)) (node (lf 100949364644899552838074382) (lf 7527136368864564609070) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13429788191944845590572) (lf 9076464691784659927048) (lf 13429788191944845590572) (lf 13429788191944845590572)))) (node (node (node (lf 13355901063) (lf 974937) (lf 8781289767206029213708) (lf 13355901063)) (node (lf 8486322024707295297670) (lf 123151745310748) (lf 8781587017975575740452) (lf 8486322024707295297670)) (node (lf 1400987) (lf 95662746484764) (lf 1400987) (lf 1400987)) (node (lf 9076798002144061571270) (lf 9298167929425630068808) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 95668115988618) (lf 3375389) (lf 8707754992490189996044) (lf 95668115988618)) (node (lf 24741897609229) (lf 900827139937992756) (lf 9002902917461288992816) (lf 24741897609229)) (node (lf 117111747289221) (lf 7822203200455068467230) (lf 117111747289221) (lf 117111747289221)) (node (lf 16980386013) (lf 1044920335231418382) (lf 16980386013) (lf 16980386013))) (node (node (lf 84023517546404981246148614) (lf 3293509) (lf 8560226076996030562318) (lf 84023517546404981246148614)) (node (lf 11879702701) (lf 1135023665269669972) (lf 9076843027138708570180) (lf 11879702701)) (node (lf 8560226109437932765320) (lf 8265006128515753967656) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443613413) (lf 1062958374113345606) (lf 16443613413) (lf 16443613413))) (node (node (lf 86441664369572064459407374) (lf 3449251) (lf 7305649325995941199894) (lf 86441664369572064459407374)) (node (lf 135802505339063) (lf 8264961083723387158552) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728595) (lf 7084369478396991160372) (lf 1728595) (lf 1728595)) (node (lf 13503516619794991923246) (lf 6789149491433807593480) (lf 13503516619794991923246) (lf 13503516619794991923246))))) (node (node (node (node (lf 1597579) (lf 130857723101360) (lf 7969822176946659196936) (lf 1597579)) (node (lf 6509797401) (lf 810731500307120152) (lf 8707908120375079010326) (lf 6509797401)) (node (lf 4362543159) (lf 8265096191712208519192) (lf 4362543159) (lf 4362543159)) (node (lf 102762974726248130400518164) (lf 8265096207105371308084) (lf 102762974726248130400518164) (lf 102762974726248130400518164))) (node (node (lf 900803497552822404) (lf 114852565098911132447113276) (lf 7231862344203410636812) (lf 900803497552822404)) (node (lf 57727649128457) (lf 963857187447791646) (lf 7674674288259443916838) (lf 57727649128457)) (node (lf 4228309023) (lf 918839882200645660) (lf 4228309023) (lf 4228309023)) (node (lf 6510288921) (lf 882790748243132424) (lf 6510288921) (lf 6510288921))) (node (node (lf 663561) (lf 3309863) (lf 6051207674188580175886) (lf 663561)) (node (lf 103915460010125) (lf 918841539252813888) (lf 8560172056890246201400) (lf 103915460010125)) (node (lf 48933166964805) (lf 900806792127774750) (lf 48933166964805) (lf 48933166964805)) (node (lf 123710025179345) (lf 747687706351681572) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1253401) (lf 3539279) (lf 7674584206371291693076) (lf 1253401)) (node (lf 29140480991253) (lf 6198817661073102192664) (lf 8781623070961850581072) (lf 29140480991253)) (node (lf 114912724082885) (lf 7822230229749414133804) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638257863) (lf 6789032397843495747592) (lf 15638257863) (lf 15638257863)))) (node (node (node (lf 10000343173) (lf 7852433461) (lf 9002902895471056437256) (lf 10000343173)) (node (lf 88253503491431971867082756) (lf 1134990677303123992) (lf 7674638258362913259556) (lf 88253503491431971867082756)) (node (lf 101717107875993) (lf 1008893184392282140) (lf 101717107875993) (lf 101717107875993)) (node (lf 9002984002601856041108) (lf 8265105215404137693238) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 5167489035) (lf 3162371) (lf 9076545758776975998988) (lf 5167489035)) (node (lf 101716705222821) (lf 1008913530189774888) (lf 8707800042780114944038) (lf 101716705222821)) (node (lf 532529) (lf 1135019264605519900) (lf 532529) (lf 532529)) (node (lf 1008925627905540248) (lf 792710503452598284) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 29139004497941) (lf 3522863) (lf 6494001589552452780046) (lf 29139004497941)) (node (lf 97318524510375) (lf 918844288233209928) (lf 8707836081472738623544) (lf 97318524510375)) (node (lf 48933703852041) (lf 6420241649148895789096) (lf 48933703852041) (lf 48933703852041)) (node (lf 1990885) (lf 882796796832153638) (lf 1990885) (lf 1990885))) (node (node (lf 5972893705) (lf 3359067) (lf 7969822183543728963604) (lf 5972893705)) (node (lf 101716973625493) (lf 7379454317788934766616) (lf 9076861061328427384936) (lf 101716973625493)) (node (lf 44535523106831) (lf 7896125292435443646508) (lf 44535523106831) (lf 44535523106831)) (node (lf 15638012073) (lf 8559928836122088685576) (lf 15638012073) (lf 15638012073)))) (node (node (node (lf 4764852231) (lf 13798700558169410289718) (lf 9076861008551869251592) (lf 4764852231)) (node (lf 8412526037914533249156) (lf 109955995164700) (lf 8560172045895129923620) (lf 8412526037914533249156)) (node (lf 1007667) (lf 864785690750451740) (lf 1007667) (lf 1007667)) (node (lf 119311441748119) (lf 7896161332227578953792) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 3154370575) (lf 3326217) (lf 8707691942095406694412) (lf 3154370575)) (node (lf 1400875) (lf 1008900880973979692) (lf 7674728336952530599984) (lf 1400875)) (node (lf 1663171) (lf 8264898036627138740254) (lf 1663171) (lf 1663171)) (node (lf 1663131) (lf 698139315632504846) (lf 1663131) (lf 1663131))) (node (node (lf 954846693886673028) (lf 3178809) (lf 9002839848374808018958) (lf 954846693886673028)) (node (lf 1450033) (lf 1135019269370642508) (lf 7969930296323065118788) (lf 1450033)) (node (lf 119311039013061) (lf 7822230227550390878248) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047258181) (lf 1062950677531951160) (lf 7047258181) (lf 7047258181))) (node (node (lf 972878684850667656) (lf 3244397) (lf 8707800032884510294036) (lf 972878684850667656)) (node (lf 30239992635415) (lf 7895990173451506008088) (lf 30239992635415) (lf 30239992635415)) (node (lf 5436465229) (lf 900815588220796974) (lf 5436465229) (lf 5436465229)) (node (lf 15906726093) (lf 8707538817509052563464) (lf 15906726093) (lf 15906726093)))) (node (node (node (lf 1677795335) (lf 7986683961) (lf 6493920523659648335884) (lf 1677795335)) (node (lf 22542605918217) (lf 138551552344092) (lf 8707836070477622345764) (lf 22542605918217)) (node (lf 4094074925) (lf 1135002771930857500) (lf 4094074925) (lf 4094074925)) (node (lf 9076798002144061472918) (lf 1135023662652096590) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 122893) (lf 3490077) (lf 8560226075896518934540) (lf 122893)) (node (lf 59926672416781) (lf 963869282075697204) (lf 8707800048277673082928) (lf 59926672416781)) (node (lf 8412670170696942895236) (lf 6715425577628246376478) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6510338135) (lf 738671711003901972) (lf 6510338135) (lf 6510338135))) (node (node (lf 118207768879251) (lf 3227975) (lf 8707836058382994440206) (lf 118207768879251)) (node (lf 11879686313) (lf 1008923977362178134) (lf 8560226107782356140102) (lf 11879686313)) (node (lf 5302231115) (lf 8265042157312772997160) (lf 5302231115) (lf 5302231115)) (node (lf 16443547813) (lf 1071971070926241872) (lf 16443547813) (lf 16443547813))) (node (node (lf 999886538786652302) (lf 3391869) (lf 9076536757075279380502) (lf 999886538786652302)) (node (lf 135801968418983) (lf 7822284261949826400280) (lf 135801968418983) (lf 135801968418983)) (node (lf 16309199059) (lf 7896071253637961613364) (lf 16309199059) (lf 16309199059)) (node (lf 16040911023) (lf 7969741112153366380552) (lf 16040911023) (lf 16040911023)))))) (node (node (node (node (node (lf 1106053) (lf 16040960177) (lf 7305703361494888349704) (lf 1106053)) (node (lf 253981) (lf 3539325) (lf 9076680872263355498518) (lf 253981)) (node (lf 9076653869361651925158) (lf 7822320290746845429784) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1744981) (lf 7822320306140008218676) (lf 1744981) (lf 1744981))) (node (node (lf 4899151881) (lf 7852597305) (lf 8707529812508821061644) (lf 4899151881)) (node (lf 31338833174537) (lf 783715955963707422) (lf 9076843009546522525732) (lf 31338833174537)) (node (lf 8389107741) (lf 954862082686615580) (lf 8389107741) (lf 8389107741)) (node (lf 53332287348809) (lf 96767426125872) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 5435940873) (lf 3522847) (lf 8707836057283482812428) (lf 5435940873)) (node (lf 90673421238059478307651596) (lf 1135006070465912884) (lf 8781623053369664536624) (lf 90673421238059478307651596)) (node (lf 98530627489893313900199942) (lf 9297969747952281223198) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15101321431) (lf 936833944576983060) (lf 15101321431) (lf 15101321431))) (node (node (lf 118209782161559) (lf 3408201) (lf 9003056021156922195982) (lf 118209782161559)) (node (lf 3691421747) (lf 711652306021744664) (lf 8707836089169320017990) (lf 3691421747)) (node (lf 15772246155) (lf 9298113868637915480104) (lf 15772246155) (lf 15772246155)) (node (lf 7986815079) (lf 1071986464089030764) (lf 7986815079) (lf 7986815079)))) (node (node (node (lf 872488965) (lf 16577896691) (lf 7305793433487435923464) (lf 872488965)) (node (lf 794649) (lf 900803493190197272) (lf 6789149506826970382372) (lf 794649)) (node (lf 4362543157) (lf 756691601501437980) (lf 4362543157) (lf 4362543157)) (node (lf 117112149942421) (lf 7527136373262611120182) (lf 117112149942421) (lf 117112149942421))) (node (node (lf 1138699) (lf 139104060407996) (lf 8707601870102859120652) (lf 1138699)) (node (lf 89464347826477860678565896) (lf 1134993975838007326) (lf 9076626837863919976486) (lf 89464347826477860678565896)) (node (lf 1581247) (lf 1135012667535654940) (lf 1581247) (lf 1581247)) (node (lf 119311441764505) (lf 1062934733338279944) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 1543675923) (lf 3457321) (lf 6493992582353198022670) (lf 1543675923)) (node (lf 8707709976289488486540) (lf 954870336271843392) (lf 7969885253729721565240) (lf 8707709976289488486540)) (node (lf 44535120453641) (lf 7896125284738862252062) (lf 44535120453641) (lf 44535120453641)) (node (lf 123709958095056) (lf 936838887815544859) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 1677910025) (lf 3473749) (lf 6789149498030877360148) (lf 1677910025)) (node (lf 93089501971846011145191444) (lf 7379409281792660979736) (lf 9003074071839315427408) (lf 93089501971846011145191444)) (node (lf 114912724033677) (lf 7527136367765052981292) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577781959) (lf 8559919828922833928200) (lf 16577781959) (lf 16577781959)))) (node (node (node (lf 13221601413) (lf 139104664461493) (lf 9002947931467330224136) (lf 13221601413)) (node (lf 99517413531813) (lf 107213658325020) (lf 9002803831672416895012) (lf 99517413531813)) (node (lf 864792845495992488) (lf 819747494782369820) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 48934106488855) (lf 7822320312737077985344) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 5167751181) (lf 3318163) (lf 7969786150348663422988) (lf 5167751181)) (node (lf 128104447385737) (lf 810742501865848876) (lf 8707908129171172032550) (lf 128104447385737)) (node (lf 106115624304824) (lf 1008923970718318620) (lf 106115624304824) (lf 106115624304824)) (node (lf 614427) (lf 891797947766325260) (lf 614427) (lf 614427))) (node (node (lf 83417800140907063963435012) (lf 3391797) (lf 7305703364793423233038) (lf 83417800140907063963435012)) (node (lf 105015240155279) (lf 963880284506996808) (lf 9003056044246666379320) (lf 105015240155279)) (node (lf 99135754491495030974873608) (lf 8264916056523206393896) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1892547) (lf 1062940781927301158) (lf 1892547) (lf 1892547))) (node (node (lf 119307280507029) (lf 3318163) (lf 7674728321559367811092) (lf 119307280507029)) (node (lf 6936804533563976614036) (lf 7379472332187444281368) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 52232104501263) (lf 9298167914032467279916) (lf 52232104501263) (lf 52232104501263)) (node (lf 15906726059) (lf 6493920521460625080328) (lf 15906726059) (lf 15906726059)))) (node (node (node (lf 10134560903) (lf 16577650871) (lf 6789041407241773760524) (lf 10134560903)) (node (lf 88859811120682653817520134) (lf 5235040284) (lf 8560181053094384680996) (lf 88859811120682653817520134)) (node (lf 1548459) (lf 963864884028997660) (lf 1548459) (lf 1548459)) (node (lf 119311441649815) (lf 9298167925027583557696) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 43433863536651) (lf 3195157) (lf 8560172032700990390284) (lf 43433863536651)) (node (lf 11611234443) (lf 918841538044854318) (lf 9002893910262034235440) (lf 11611234443)) (node (lf 97926090784102505085681668) (lf 7822194193255813709854) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8389369941) (lf 747682759824424974) (lf 8389369941) (lf 8389369941))) (node (node (lf 1237015) (lf 3473723) (lf 8707745986390446866446) (lf 1237015)) (node (lf 3288719401) (lf 123158389325902) (lf 8560262135479863541828) (lf 3288719401)) (node (lf 128106595131529) (lf 819747496393097256) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852564549) (lf 972885282054144068) (lf 7852564549) (lf 7852564549))) (node (node (lf 1302683) (lf 3309935) (lf 8707908119275567382548) (lf 1302683)) (node (lf 93696104730989123407855638) (lf 810731501045317656) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510223433) (lf 963865983540903982) (lf 6510223433) (lf 6510223433)) (node (lf 16980484269) (lf 7674584199774221926408) (lf 16980484269) (lf 16980484269))))) (node (node (node (node (lf 1597573) (lf 15906709713) (lf 8707655911099364409352) (lf 1597573)) (node (lf 4362330137) (lf 83567380234264) (lf 7969930271034297679894) (lf 4362330137)) (node (lf 1515577) (lf 7896125281440327368728) (lf 1515577) (lf 1515577)) (node (lf 64327403610133) (lf 918833285265195060) (lf 64327403610133) (lf 64327403610133))) (node (node (lf 110511187370119) (lf 729145) (lf 6493929530858903093260) (lf 110511187370119)) (node (lf 26940786647049) (lf 878307491057238046) (lf 7305703377987562766374) (lf 26940786647049)) (node (lf 12685058221) (lf 900819985864507420) (lf 12685058221) (lf 12685058221)) (node (lf 5973401625) (lf 698139315229851656) (lf 5973401625) (lf 5973401625))) (node (node (lf 106505) (lf 3260709) (lf 8707908114877520871436) (lf 106505)) (node (lf 130304007577771) (lf 954863182198366262) (lf 9003056039848619868208) (lf 130304007577771)) (node (lf 1035945575462789314) (lf 7527136360068471586846) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 14967038111) (lf 738675561106538518) (lf 14967038111) (lf 14967038111))) (node (node (lf 118209782210711) (lf 3440973) (lf 6789077440436839301140) (lf 118209782210711)) (node (lf 16308936883) (lf 864774695634042904) (lf 8707908146763358076998) (lf 16308936883)) (node (lf 59928820162629) (lf 7084333445201925619756) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449927751) (lf 1108015258960576620) (lf 7449927751) (lf 7449927751)))) (node (node (node (lf 1409392645) (lf 1108019665060905138) (lf 8707745983091911983112) (lf 1409392645)) (node (lf 352291) (lf 83568118751256) (lf 8560036937906308562980) (lf 352291)) (node (lf 4362543129) (lf 819741997224149020) (lf 4362543129) (lf 4362543129)) (node (lf 134704738771093) (lf 900819986267308086) (lf 134704738771093) (lf 134704738771093))) (node (node (lf 11476770955) (lf 16510730430) (lf 7231871351402665394188) (lf 11476770955)) (node (lf 128104447402149) (lf 878297596123529256) (lf 8560172046994641551398) (lf 128104447402149)) (node (lf 12819226783) (lf 963880277192015900) (lf 12819226783) (lf 12819226783)) (node (lf 123709622493385) (lf 698136016963354636) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 14161191059) (lf 3457325) (lf 7674584203072756809742) (lf 14161191059)) (node (lf 26941189316623) (lf 1008911880586788928) (lf 9002902921859335503928) (lf 26941189316623)) (node (lf 48933703852101) (lf 1134993975838097438) (lf 48933703852101) (lf 48933703852101)) (node (lf 876645) (lf 1044925283906158628) (lf 876645) (lf 876645))) (node (node (lf 48929945346057) (lf 3424599) (lf 8560036929110215540756) (lf 48929945346057)) (node (lf 101716973740197) (lf 7895918115857467949080) (lf 9003056061838852423768) (lf 101716973740197)) (node (lf 8707854109071898132676) (lf 7527172396562072010796) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7047274537) (lf 9076428662987640897544) (lf 7047274537) (lf 7047274537)))) (node (node (node (lf 1105927) (lf 1135041812513849524) (lf 8781623031379431981064) (lf 1105927)) (node (lf 125906229469349) (lf 95668450738204) (lf 7674674287159932289060) (lf 125906229469349)) (node (lf 864792845361676440) (lf 92364211552284) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 103367511432038939215151174) (lf 918839882334961728) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 918828891447050372) (lf 3482023) (lf 9002803818478277361676) (lf 918828891447050372)) (node (lf 128105521160329) (lf 900827139401121836) (lf 7231952435987167510576) (lf 128105521160329)) (node (lf 1597507) (lf 6420223629252828135454) (lf 1597507) (lf 1597507)) (node (lf 1810635) (lf 1044920335097200652) (lf 1810635) (lf 1810635))) (node (node (lf 83418980840616371656237060) (lf 3522869) (lf 8707655914397899292686) (lf 83418980840616371656237060)) (node (lf 131403384938639) (lf 112155421147203) (lf 7674737355146901635140) (lf 131403384938639)) (node (lf 110514274869385) (lf 783718699374067752) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925283) (lf 891809493645049904) (lf 1925283) (lf 1925283))) (node (node (lf 101715094446217) (lf 3342691) (lf 7674737328758622568468) (lf 101715094446217)) (node (lf 9002857884217955877012) (lf 7895981166252251250712) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 100949364581849158054887438) (lf 7379517380278345973806) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1941613) (lf 7969660047360073564168) (lf 1941613) (lf 1941613)))) (node (node (node (lf 11208351879) (lf 7986913369) (lf 7969633027961332547596) (lf 11208351879)) (node (lf 8486322024707362447522) (lf 117653516083228) (lf 7969930278730879074340) (lf 8486322024707362447522)) (node (lf 1564827) (lf 864786790262095900) (lf 1564827) (lf 1564827)) (node (lf 135804116164759) (lf 8265096218100487585864) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 783713206178758790) (lf 3211543) (lf 7674737324360576057356) (lf 783713206178758790)) (node (lf 8633859947400709554314) (lf 1008913530592428078) (lf 8560181059691454447664) (lf 8633859947400709554314)) (node (lf 117111747322053) (lf 7084333437505344225310) (lf 117111747322053) (lf 117111747322053)) (node (lf 8389369885) (lf 891797947900542990) (lf 8389369885) (lf 8389369885))) (node (node (lf 47832447049751) (lf 3195205) (lf 8560181040999756775438) (lf 47832447049751)) (node (lf 4362477609) (lf 963886881576763476) (lf 9076770969544670511172) (lf 4362477609)) (node (lf 128107668906121) (lf 7527136365566029725736) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443580645) (lf 936857584546742342) (lf 16443580645) (lf 16443580645))) (node (node (lf 85837127663780156267462668) (lf 3473779) (lf 6125057705276382412822) (lf 85837127663780156267462668)) (node (lf 101717107957911) (lf 9297969744653746339864) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101206733) (lf 8265105211006091182126) (lf 15101206733) (lf 15101206733)) (node (lf 1957999) (lf 9002749773083725561864) (lf 1957999) (lf 1957999))))) (node (node (node (node (lf 1597575) (lf 130857723298000) (lf 7231952413996934955016) (lf 1597575)) (node (lf 6510092319) (lf 878288798956634136) (lf 8781623039076013375510) (lf 6510092319)) (node (lf 3825655861) (lf 963853888912998424) (lf 3825655861) (lf 3825655861)) (node (lf 102762089264516544363790356) (lf 1008905279020580916) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 110512261111941) (lf 1007723) (lf 6125057699778824273932) (lf 110512261111941)) (node (lf 57727112224777) (lf 918841536971112478) (lf 8707655927592038826022) (lf 57727112224777)) (node (lf 4362592311) (lf 1008906378532012060) (lf 4362592311) (lf 4362592311)) (node (lf 48933972287513) (lf 747682759421771784) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 663565) (lf 3211559) (lf 9003074034455920082956) (lf 663565)) (node (lf 130304007577765) (lf 900825483422752832) (lf 7305793459875714990136) (lf 130304007577765)) (node (lf 1035945575395639430) (lf 8265006123018195828766) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6510288977) (lf 1062934734277804054) (lf 6510288977) (lf 6510288977))) (node (node (lf 7896026202252887867526) (lf 3408207) (lf 6493992585651732906004) (lf 7896026202252887867526)) (node (lf 1482805) (lf 963853888912588824) (lf 9076897071433748742214) (lf 1482805)) (node (lf 100344827939109294114947140) (lf 8264925065921484406828) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 6912794663) (lf 6051162634893771505672) (lf 6912794663) (lf 6912794663)))) (node (node (node (lf 4630683653) (lf 8389566549) (lf 7969885227341442498568) (lf 4630683653)) (node (lf 1466531) (lf 1008889885857701912) (lf 6789194542823244169252) (lf 1466531)) (node (lf 101717107974297) (lf 86866653331484) (lf 101717107974297) (lf 101717107974297)) (node (lf 9003002018649834406084) (lf 918834384776822838) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 1155085) (lf 1024097) (lf 8560036924712169029644) (lf 1155085)) (node (lf 101716168335497) (lf 918841537642201128) (lf 8560181054193896308774) (lf 101716168335497)) (node (lf 4362543153) (lf 954875276826345500) (lf 4362543153) (lf 4362543153)) (node (lf 1008925627905638600) (lf 738667312957390860) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 1220629) (lf 3440943) (lf 8781388847497343172622) (lf 1220629)) (node (lf 91276186993368266130636814) (lf 1135012667535679552) (lf 8707800052675719594040) (lf 91276186993368266130636814)) (node (lf 48933166948361) (lf 8265105202209998159902) (lf 48933166948361) (lf 48933166948361)) (node (lf 106994141370981130044981282) (lf 792724797103849499) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 31337759285257) (lf 3178841) (lf 9002803822876323872788) (lf 31337759285257)) (node (lf 103916265447589) (lf 6641584554839210524696) (lf 9076897081329353392216) (lf 103916265447589)) (node (lf 8707854107422429315212) (lf 8265042159511796252716) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15638257833) (lf 7305550239107557474312) (lf 15638257833) (lf 15638257833)))) (node (node (node (lf 4764803079) (lf 7986896983) (lf 9076842994153359736840) (lf 4764803079)) (node (lf 6641602578041397330052) (lf 105564055535644) (lf 7305793448880598712356) (lf 6641602578041397330052)) (node (lf 516147) (lf 783720896249823260) (lf 516147) (lf 516147)) (node (lf 103367511432038939215052822) (lf 954868679756595264) (lf 103367511432038939215052822) (lf 103367511432038939215052822))) (node (node (lf 1171471) (lf 3211529) (lf 7674674273965792755724) (lf 1171471)) (node (lf 8560118005452542083208) (lf 94568939372588) (lf 8560118009296671146032) (lf 8560118005452542083208)) (node (lf 680003) (lf 7527028273677414498334) (lf 680003) (lf 680003)) (node (lf 1826971) (lf 1098963530625744908) (lf 1826971) (lf 1826971))) (node (node (lf 117108257235077) (lf 3473719) (lf 7674674275065304383502) (lf 117108257235077)) (node (lf 8781442908838841073806) (lf 1008918473160097859) (lf 8781541999571487998020) (lf 8781442908838841073806)) (node (lf 128107668906183) (lf 7084360464600666636328) (lf 128107668906183) (lf 128107668906183)) (node (lf 1876069) (lf 1062946279485440048) (lf 1876069) (lf 1876069))) (node (node (lf 828746454143238280) (lf 3342697) (lf 9002902902068126203924) (lf 828746454143238280)) (node (lf 31339772698647) (lf 7379481339386699038744) (lf 31339772698647) (lf 31339772698647)) (node (lf 1712209) (lf 864786791201767470) (lf 1712209) (lf 1712209)) (node (lf 13429720636300764741676) (lf 6493929528659879837704) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 13356032135) (lf 974905) (lf 9002650696090946486284) (lf 13356032135)) (node (lf 1384489) (lf 123158389325852) (lf 9002947946860493013028) (lf 1384489)) (node (lf 855787295240175770) (lf 954858784151683100) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 8191327264458147414166) (lf 954875276826361932) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 95668115988614) (lf 3391773) (lf 9002902897670079692812) (lf 95668115988614)) (node (lf 33538393350181) (lf 98961281540148) (lf 9076689893756261417008) (lf 33538393350181)) (node (lf 8412670172896167502018) (lf 7895990176750040891422) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14832804045) (lf 1062934733740933134) (lf 14832804045) (lf 14832804045))) (node (node (lf 84023517546408279848181766) (lf 3342661) (lf 9002947934765865107470) (lf 84023517546408279848181766)) (node (lf 11879702697) (lf 1135023662652096579) (lf 9003074065242245660740) (lf 11879702697)) (node (lf 8560262138234951729288) (lf 900812289685913640) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906676933) (lf 972891879123910736) (lf 15906676933) (lf 15906676933))) (node (node (lf 105014031999119) (lf 3187075) (lf 7674584207470803320854) (lf 105014031999119)) (node (lf 101717107859607) (lf 7379562404179991855128) (lf 101717107859607) (lf 101717107859607)) (node (lf 5839167571) (lf 7379517383576880857140) (lf 5839167571) (lf 5839167571)) (node (lf 1958123) (lf 7231871349203642138632) (lf 1958123) (lf 1958123))))) (node (node (node (node (lf 1335443) (lf 130857454665904) (lf 8560117987306438590472) (lf 1335443)) (node (lf 532509) (lf 819738699561877528) (lf 9076843001849941131286) (lf 532509)) (node (lf 3825655849) (lf 9298113859841822457880) (lf 3825655849) (lf 3825655849)) (node (lf 119311307530437) (lf 8265105214304626065460) (lf 119311307530437) (lf 119311307530437))) (node (node (lf 900812293645844612) (lf 139104664527037) (lf 7305649320498383061004) (lf 900812293645844612)) (node (lf 57728185999369) (lf 1008895937332641822) (lf 7969822193439333613606) (lf 57728185999369)) (node (lf 4228243487) (lf 105558351282204) (lf 4228243487) (lf 4228243487)) (node (lf 5973286937) (lf 891797947497889800) (lf 5973286937) (lf 5973286937))) (node (node (lf 5436219401) (lf 3326247) (lf 7305586271203111387150) (lf 5436219401)) (node (lf 130303739076749) (lf 105564055650368) (lf 8707746009480191049784) (lf 130303739076749)) (node (lf 57729259987013) (lf 7822320294045380313118) (lf 57729259987013) (lf 57729259987013)) (node (lf 123709890961617) (lf 792723704772952100) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1677910037) (lf 3244369) (lf 7969732111551181389844) (lf 1677910037)) (node (lf 31339638464533) (lf 6346391613663047041048) (lf 9002983999846767853648) (lf 31339638464533)) (node (lf 114912724082829) (lf 8264952087519248678956) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638257831) (lf 7231754255613330292744) (lf 15638257831) (lf 15638257831)))) (node (node (node (lf 11074084997) (lf 68727329169461) (lf 9076689871766028861448) (lf 11074084997)) (node (lf 88255274414894044227608610) (lf 89620801110044) (lf 7969786163542802956324) (lf 88255274414894044227608610)) (node (lf 106115288703145) (lf 1134993975837704220) (lf 106115288703145) (lf 106115288703145)) (node (lf 9003002017000365523092) (lf 9298122883533751631926) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 42333143932939) (lf 3187075) (lf 6789194529629104635916) (lf 42333143932939)) (node (lf 97318121808009) (lf 1134999476013858856) (lf 8560262118987189125158) (lf 97318121808009)) (node (lf 106115691389105) (lf 117653516173340) (lf 106115691389105) (lf 106115691389105)) (node (lf 1008925627771322520) (lf 792718755963994124) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 46731190542357) (lf 3178801) (lf 7305658328797149446158) (lf 46731190542357)) (node (lf 97318524510351) (lf 109956397858883) (lf 8781623057767711047736) (lf 97318524510351)) (node (lf 57729796874249) (lf 7084324435803647606824) (lf 57729796874249) (lf 57729796874249)) (node (lf 1876163) (lf 891803996086911014) (lf 1876163) (lf 1876163))) (node (node (lf 5973155865) (lf 3391835) (lf 8560117993903508357140) (lf 5973155865)) (node (lf 134702591025317) (lf 7822176175558769311768) (lf 9076897090125446414440) (lf 134702591025317)) (node (lf 61028331806735) (lf 8265060173910305767468) (lf 61028331806735) (lf 61028331806735)) (node (lf 1049465172316979368) (lf 8707502788712033533960) (lf 1049465172316979368) (lf 1049465172316979368)))) (node (node (node (lf 2617434119) (lf 16577880279) (lf 9076897037348888281096) (lf 2617434119)) (node (lf 8412526040113556504708) (lf 109964249595932) (lf 8707745998485074772004) (lf 8412526040113556504708)) (node (lf 352283) (lf 900814488306286620) (lf 352283) (lf 352283)) (node (lf 122610110881991) (lf 8265096213702441074752) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 5301854223) (lf 3391755) (lf 9076626823570268815372) (lf 5301854223)) (node (lf 3154485291) (lf 1008913530458210348) (lf 7969876242132420296752) (lf 3154485291)) (node (lf 1728707) (lf 6420241643651337650206) (lf 1728707) (lf 1728707)) (node (lf 999920077649821850) (lf 698140415144149006) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 954862087250813074) (lf 3277113) (lf 7305793436785970806798) (lf 954862087250813074)) (node (lf 26941189365801) (lf 116553870327875) (lf 8560226106682844512324) (lf 26941189365801)) (node (lf 128107132035269) (lf 8264952085320225423400) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047258149) (lf 891820483057057819) (lf 7047258149) (lf 7047258149))) (node (node (lf 972878684850651272) (lf 3309933) (lf 9002947938064399990804) (lf 972878684850651272)) (node (lf 34638307581975) (lf 8264925054926368129048) (lf 34638307581975) (lf 34638307581975)) (node (lf 5436465225) (lf 7822320302841473335342) (lf 5436465225) (lf 5436465225)) (node (lf 16980484325) (lf 6125057697579801018376) (lf 16980484325) (lf 16980484325)))) (node (node (node (lf 2751537159) (lf 958569) (lf 7231790286609372577804) (lf 2751537159)) (node (lf 57727112241189) (lf 756694358199435294) (lf 8781623046772594769956) (lf 57727112241189)) (node (lf 4094074909) (lf 864790088797028380) (lf 4094074909) (lf 4094074909)) (node (lf 9076798001593970114710) (lf 1008923970718318670) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 3288457229) (lf 3522845) (lf 8707800028486463782924) (lf 3288457229)) (node (lf 59926403915789) (lf 1008905283517022260) (lf 9002947953457562779696) (lf 59926403915789)) (node (lf 8412670172895966150788) (lf 7084360459103108497438) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6510338127) (lf 747682760227078164) (lf 6510338127) (lf 6510338127))) (node (node (lf 87421443301511) (lf 3260743) (lf 8781623034677966864398) (lf 87421443301511)) (node (lf 12953460909) (lf 1135024762163740739) (lf 8707800060372300988486) (lf 12953460909)) (node (lf 7181295691) (lf 918826688195428392) (lf 7181295691) (lf 7181295691)) (node (lf 15369543845) (lf 1044953871208480856) (lf 15369543845) (lf 15369543845))) (node (node (lf 999903581552459926) (lf 3416479) (lf 7969741119849947774998) (lf 999903581552459926)) (node (lf 135801968418967) (lf 7896071238244798824472) (lf 135801968418967) (lf 135801968418967)) (node (lf 14295916691) (lf 8265006135112823734324) (lf 14295916691) (lf 14295916691)) (node (lf 1958063) (lf 8560036922513145774088) (lf 1958063) (lf 1958063)))))))
set_option maxRecDepth 524288 in
private def p39590 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x214e429873d109d543e392856b0e4d543623188b2aa17280c497c9eb125d398641c883d1cc12e9604c85610aca2e94394838128f553ae4e889f729bf24544bc826501c25302a4bc2df06752e965d294df0aca159c2b0809929d6525ca3d55098efe097a313c6270dbd525e24684891042207c3bb87c30fda13bc2d68853292d541e05680caaa0b209c426420188d2118c385820084eb12ac2578274974b15842b287291749540e2548404a9ff22448384ba581322e9416494fea2b74564445915aaa0322348bd54ff8e5651eca7ac4a5098d53a64b489d6a5671e243c592b2848308ac01882ff048153560958160a92f525c08b81212192431c44290cea92f53a408a949721f6221488154cba9965354836811522912e9604c8ba529e953f63e187ec974b129c5d254fb815a03caa7cc0ad01dd53d604c94f4a9ef02b406754f5899251eaa79c82710a153c625284c8a7d3079c9f486dea9b3079c36594d8a9df08cca76c7a904e953ae2b285610e5153a697f92fb110a4be2a73c0f305ce02b419454e589b21bc437984fea9c7122ca70c4a70991537e2b085650e520264a6f947a974b12cc5d254df8ac21594394809906f6122c26484a50e5751f4a6f47298e561b2c394495593ea2552a6fd4dd1732081c5d854dd841a086461e4ba5a9ba537c11482151749537ea6e8bb104263002a6ec20d044e089468b54db86460cac17380cca9b303cc100547ba8f6535e114822704422e3a5c3d4d7044a084c10f8b86a9af535c5c782071749535e10682191861535608480fd2189534e05680cca9a307ac06654cf8bfa20baa66c0ad01e1532e085811702424192a64c23505ce008aa63d3cf088a056aa62c3d904cd530e00a8754a9831e5ca5fc4d30a114d369a68887110a4d0a9a6d34d11224edaa5ec4d300c6142aa5dc38d08ed52e6438886f267552de025815ca96b08cc3d28754a96703dc46a54b18266197430254af88d21b7aa56c9f911ad250e4f88942a9571ecc13294a981ee274249fc9f7127d529e08a9102a94b004c00c80f0934b27d44d254a389b2159402084fca94308aca058244a93f1344274450589a61412a4ec909293727dc4bc549984560902a4bc115024243f2a4ac0670139524e087811d023643128c7c1b1034e06ec8c75491a7c62fdaa47c4d10eba14c4274482990521b7aa46c39f0ebe00d4121548b922a27dc4ae484990922292a44c12b02b9035638884b311650346068800901a94f7625593dca90f1c3443388b0a90b2114420875483ff079c0ff5483894e1c2445887a1091a1bd445387c302c95206384947f894e22caa3ec227044208545c3547ba8f62e6410f8c00a8f708641128ca4a8f31bec4534165914a229c41387750ea9057e0af800b02c91336118803f0efa0efc161825c8997133423184ca814b029400380a2a8ef019c0515475809613e2a39c6030042004c33c86770f4e144a461c00511862302a38c7c90b11145e03a8516a7ef0dcc9fb451789b619cc3d38516a8df12c445a546d8ee213daa35c23307ee0ae413954698ebe0902465c4db1195519e25688ae91d724440a388c7918e23aa318c6650a29189631286310dbd5196119879f056a09c2a31c403287d51863d3945f904e51761fd8868a8b70e4c23b54598dee16d2a2bd457257e21f49655457912221ec9624407871a101aa2ac04b02c1514e1d19276a8a300640c9544f8922124c12f544d8256065a4afc9e512bd50f626d943ca8971364118804d004551262fd86dea88f1534489544593f2239a4f0c9f713c13be677c86dea8871dfc02684faa883271c4ba490b93f2242aa1fc82710d150f633385510a2150ee2a989138f3a50da465c6670aa214521a0c8cb12250cf61a0833d08ed26ee4f289baa873136c288543789b6144aa1ac7a328671eac1aa542989b650a2a18d4011dd150be1248022920b17344678904a85b09d43d2942b8f5222d2a14c7ab0a25509e3d48272a84b08cc13a54238bd61c8a0abc15302ae008aa10c6f70c71507e3d3941d89b6145aa0dc44509160dec261541989b61eac28b541784661eac13a5415891a13224caca091329504e4b988e993ca23a24b8c4e912e21f4a4eec9f113b9253e413884a91a7234c4a7541193f225ba4d5c7ab04e525c64ee89f112e1266e50489aa919f233c4cd492b93fe24aaa07d40d0cb126ce4e489b2919b23344d7540d936627244ac540b92ea271c488540992de27e44dc5407929227d447c53c9a79225b2a02c18303b9500e4b789f913a550060f381eb01e14ffe39b93c913b14ff64a489f514014fee1728354940b23f450253f9840e34729fbc48b09854fd622284c2a7e711049e653f1846a08dc23b53ef85ca0c9a9f6c065013e002407848f7892e4f7a471c9ff11ed234646888e2a7d7091c2478320a7d304cc0ff494793fe251a9f3c4dd09be1b7a30cc6850bee18629f2c38d05ca123c23b53e3844a087c5c853e1867611641f353df870e0f9a9eec1e7030207fa9edc77b09f9272e48480f793ee245207ac0f5002203da49ec8d3127922fe45f89cb0e6d24e64f589389267282449953d98256008a9ebc1e704014f562fd863aa7a7093416b49fd93fe27f29e8c06501e124065048900a79f10fc9e6c48909854f2e2478322a79327dc4e548fd91a223f29e3c09903bd4f163e684750dbd) (ReplayFast.packedGroup 6 0x141e0e0879700aa0f5c32381752a8e23c44f28506ab7349cc1fe922b00aa046c91e959d0596493cad081bb011556ce309927687fb1e6c79482332b66498c318926f2bd609c413995d507f20ff42019259249e47dc268802d0382014c04588d713f225bcadc956109d6046c93b8607247a1dbc413884b09220cf2318c4db0f36155c31855b3846649cc3cd84d300ae57ac138827307a60fe4201924f23ee06b4ad9808b00065684937864702ea23c44f2897f2566142c91e878f020a49d41a7912eab670cb402b88dd12d2260c4f492b3247a0414897834f24ea1f043c787f2a5674accad992750f1e52faaf5c2b52bd3046c91e55e78e1a22ca187c33f061e02cc17755e589b2158c315885128da212c2489478abc71efc2b189f2abc31d9c93b55df80ae563aaeed5bf24dd10061fe840108ed576e43b924ea8d71b5439349f390ea49ba42ec9f9139a1cda39ad5d924f21e4c02b84d304ee200c4089275247a0a64141924f245651ac119827304e247dc1e9832d2a8619344c089c713ce27cc3f9873510b9576613b879b102248f414c8283249e48ac1fc95d7846609caa23d44724b157563ce854d2ba71dc43df55d1ab6e493aae7c1bd24dd573643592768fe318d41e088508cfb202c93a87c101aa1fc42e4867cab9749dc4359278ab9306c48ce55c787f6069c8fb559190461cdc405959090af49e440592750f82215c39b54c58f2a5312ae2c3f904e5570e40188112b8649d2a26c1c52899567e26c959eab4b209cad254d58cd25132399c8d713f225bc39989130a9a4964268802d09d613a4ab0860d2b82181c2ca9277233a49e485083c107c2010c8fb81c529a9570e198923cab831344ae0473380aa08b446b88db13f2271c4b7891d04ce1ccc3ca92791226153492c95c1805a13acab0860d2b7249dc1e0919cab7f21d493c55bda4b2153428954ada95a25baaddc02d2ac156e601684eb2ac2181c93b876f29e556de447926eab6b08b43ca83e104cd56ce959834324ea172489755b1896e10caacfc04b2b3d569642886070c565692ad7c87724f156b6116879704cd56ae3cf946aab53220c93b55a78c0e18b4ad2c4eb24b1568e0b8800503e2029c07280f9225d5686012802d0052467492c862d09b21dc4acfc56309f956763cd8797045a134c46b88dd11b627e44b489c7101627344c1891d24ea56643e088230e6d566e4409276ab33134c116879704ce142c1e9864310d1565e19680f8ab2b2604abd8264ab231f0493a558f89a61e4c322850aa5670d14a32484f909e4acc28c95911fce01ac0329263225e14a4084926f247a553cac7559383aa0292ac8c1030a5a44bc0389262a567213c9598fe700ca44bc084923d111649bcaa785652b1f49dc443924f2b1b0754ac5c2c901494ace0278103225e01bc038806d24564acc145958b13ee27443d9558b845a2454132832d01ea562625995738e2207faa6fc22d29bd550600380170ef618ac27e484f809e49644278fe7005a14e4081912f00de01c4036922b2566498c8fb828b2ae6069caa0558786320c3423b54eba82225ea427d4eb109d56164b48982a9d7496401b919d009e01a403592b300ce47dc915800300ca44bc0f994eb249e073c3d68109247a0b2405285712b02560e43f9276ab03001c009957d8c5e55de1e08160a9d708b40d483d7051205c4a938266909f496403592630a3e019489780692456019c8fb92b324e61eb402794eb04ee0a24142924f247a55dc85081f32af202942b8884f2aeb21cc93c484f809e01ac93180692566019c8fb851f00ca44bc0f99579014a134400380111e5255f426084bf03f621fc93b884f0c86142c4bd837f13f255d2427c72b104e005400b86af2afe10d4428884f0e721cec37a8164aaff21a43d09480aafb11341fa81fb170d55ee4e3891caaf306740ea81cf24de467432381272a8d55de11684d101521654274897512da271c4fb891d117a25e400294bf0a1605b40708268aaeb25bc067858b09d153ae116851f29d655ce28f87b2aae30c6c067858b0b5a496401684e8aadf001c008875924e61d7418d92590b5a033a32ec6630cba1b7aab6d49b13a155ae1fd9278aad300a48ce812b005a496426c9549004a3ca408d8103247a44bc0568023046e08d4ab2847703ee559e1a394f8aacb0c64a83556386620992ab0c4d10ece182c275555f87460532283c4d303e225fc46c85070116037caa4867da99a44ba33dc67b0da619f2aaec0772851556e35395598bf619e2aabc8270ef61d52aaac60d09d5554e26880610a3e1934aa8d5432a8b55140ba554f8ef618aca5153db89b24f6aaa6c1a70115552e1f09536aa9300ac01390a0aa8f134c28581732a8b54944bf55438f261934285554193aa022ca9fc9c711b554f60e58067014110363d3806b0a29102e205846b081954ee01d94f6aa731dbc3df548d84565232a9bc22d2a5954d63338514aa67001c0c95531845a0a1c132952fa966022aa96c78b00be099aa95c4db0a1d54a6116812703460f5c13381752a4f246ca92c9e511e1548e167856f01490f460388512879b0f4423283ccaa431bc4a8fc7070e4526ae03b89aaaa3b060c3878678aa37199428755198d96545e25688b0833300ec04d8011019d06560cc801303295456118804504ad544e218842d17c5544637886af0e45)) (q (ReplayFast.packedGroup 6 0x8b43cb850b12f627e44b788c111ce0eb404d8025007a00ec8ce90a1024e18340028149017e139a1d6c64709a60184285897913ee26dc4bd89f911ce073cabc919d024e00dc306814904161a82094d26324de47dc323806124e201f47f382cf09a648ac09482330f3e09cc0e783d307f2467493c81272aa10a9601981270c1a07b40a44129a4c649bc8fb864700c249c403e8fe7059e103c269922b04661e7c13983d307f249e433d9543178225fc152886f13ca249c93b88f113d605d44a58129024e0eb48ce83c117d5537e26c84fca98b55ec285487190e249da6b6d22b249e48f414084b71aca1ccc6b65447aa0612a4238835293e753e489749e78076027a49fc93f12291cce250840508ca130a398c56f2b6d18c63cf82bb0a0f159cae943fd806e183409384eb02ea25b4040c9f711d901f693885070e6201f48fb95fb2b9d01f604085070e620ff4927808513e648ac318927900fa56f439995e88c630ff4927819d0c6249bc0dc81af233a47dc095867307f6065a398c9e70a0e1e7404087570e6209dc3df95d50aae4964937876324e65764adf4731ab7a1cc439689f32456015404588db138e247413295c324e61d8ca2349f38f3a1d5c11982b913561efc1fc85572bb9279e92780810a0e27ccade8103023644bc91e89e72bee022c91588db138e2474a6289cd23ee537c93c49f3850e0a6491589f32479537eade879d09b61cc439686730a2a153492c876724ee209c43483d3080648ac02a952f04cd27ce15a88112baa27caa62c7310e5a51961eb82668cd71364023866a8a0f141cae7819d01021d5c0dd924f021e069c0d890a123ee467409587b50086567c0b0925907825782959c5c90fe91ed6316862f2bc2496239ac66907f6065233ec3c10c5e2142283c0810a0e046c91e95eb24560a1c9278103021e44bc850867d24de56fc937827724c6015c3ab872d00f61e6caec87bf24e615cc405876124ee209c3f8919d28ca47dc1fd88690e1a0354ab388b28cfb0a1c927827724c6015c79492b324f219f48fb81cd0e6a1e643da844d097e22baa48c33f08ed1ed6a7d84a907de0cfc23b84c10f6a524239ac2770eae1cd4af189f393e649ca959c2770eae4acaa32c647024e5144aa352b38f3657643df92730ac627ce3b192588a0f498c02b80810e5a57a428389f300065524ad0926f020655a4ae3912e93e7015c040872d011627cc46e922b12d251944c192b28a0f020439682b5059648ac927850713e7015c04588d513ee537c89795f3015a1e524f3c05500a257e491549cd845a53124b8c0fb21410ff60d681c123ee57ec937408181021e521a3c7c10fad02061fe827701020d1caee879d2bf90d1e1fe82770102575492c95ff24560a0c91e8287249e5764318927324de57044ba89c713ce0d1ca6a485787e20fd4ac34347a9f60cb41a492750f221f043f9408187fa57fc9158283247a0a1c9278081010a01fc13b8103225e0d1c93c89f324c649e433e91f71e52073442b844d0896130425f94fb067e11dc1d995cc90af498c3cb84d3045a0f4ca7d832d04d2245c48f89f912d227344c188110a16215c939467d8f2e134c11683e10c9a550c4c0897f138e279448e88f104d205dc19681f129f10d1e1a39262877720b423b4347abb249cc3cd8283247a0a1c92782771e5219f41a384c1097e53ec1a4833f12e10d1eaec92730f3602b42698283247a0a1c92782771e52111cb02834706920cfc93a87c106ea0eec4b8c477105a579c43443bb8776034406592770b16011c44d897124b15816a7c96039016035233ec0ad1e520f4c1f883f52b0e19f42608477067e03ca33ec797045a19f2b00c12702e919f61c1832d04d2247c4b489e90cf957fe1fe827704661e7c138811b2b7248f2afec5570c6254e4ae5545183e253321fec3fd00aa0144915912f2bee57a23cac10f21411cce3ca822d0f3a0f84133891513ee235404581af035a49bc9278557059654e4ae643fda8a2498cade83fd24f257ac9158795045a57f48fb95fb24de06f404588db138e2474132826707b2493c39995c324e557f63ca822d07c2099c48a89f711aa5532afdc79d09b657eaadec79d09b600b4ade55fb8aae54d2afcd12f2bef0d0ca3255f18e8e1d24011545180ae0ff493c95eb245657b48fb956907fa49e402b95eb245657b48fb822d0f263ca408d923d0206043c89790a1015a57cc045819d037606c4927919d0086559409594512be22602a28c4d30a16514432181f701e6065c19f95f587de11daaf9c22d11b657c64e3891d04ca57be19680f2a8a3134c285864328a203c2af6c4d307c2550cad6957baaf62602af5d5e928ca56e61a194d5820644ba1fec3fd102257a2283c0032b4255a4283926e8cd716b427d43fda4e60ff4915805529aa498c318926f0cd656e492781bd0e66022a335c4db0f363ca4012802d2a9249643b8854d0a2a13ec33586710b5716ac2d086deab7318c4adb559d8cd61b7aa6ac3fd2456015493987972b725354937811b247a5674081810f037a44bc850808b000655a4ae3d1f70c8e551c0f88213042a53e439483791ae9141e28391f6a9ab0ff4915805524e6568408d923d2b3a022c0ce81bb0362069c927919d23ee571ca6a55b987fa48ac02a9273023648f4165924f2b3a56e493781c10116000c283956923ed) (q (ReplayFast.packedGroup 6 0xdc049803b000a428435d8607017205223dac07924e21e6c318922b00c6493c91e828123ee028c48b89f911ce23043cb822d09a646740d19529006e049c3218503000a029c3da89752ad51ed68fb8127249e068c91e8607029a0e8c93b882710d212b420284b9046e11941c884c51646008a330d23d00f21464938807b0a420b4492c84d90ee21efc3cd92790f6a21c2318c6310cc249ba318c07924e214ac28e8fe70c624962330d2710f3e493c03c85190cc20ad4398d5392b51198691e8661225e1cc44db92710f3e08cc2018273057604147f34731a3ee1984938879f0466493c03c851927923f9c15d86310f7e09c4139953924b21db4254927724e633fc050803d007646741e690a117ae0e8c2ca81a317d21cc45f24cffa4ee47dc897923d249e3ca40e881fb233a0f340f984b70746132c67f53c9a25e041491e49b7abb649e24b0c62d2b3d23ce504896108c11ed63da924e90e313f4023811121411ed631588708cc348f4938879f0466493c03c851907620aec31887bf04e254e492c876d069649dc9398661007a00ec8ce83cd21420c945eb83a30b2a0bf46cd8d9d0e631bdc2dc466180f2146404f43b182363f9a03ec1272abd01e603e807900d63f9c19fc07129a901e603e804f24e2498c269873100f2019c0348065059e47dc915912f0f2e0ec4a91926f0c8e142c4bf89e511e207cc0d5954702ee049c1e9833f23390ec60f9957880f349c403e94c500f10cfe22583c12b3501e67f391f7034e0eb48fb88f324c648ac3cb8fe70e62134c027807924de191c285897913ee26dcaa2833f2b0a467219fc0292b4d01e61d6807923ee498c9158797045a134c027833f24f21934aa183e1130225fc4e389e5123a23c4134944702ed0cfe7f3811b247a043c85095912b420eb403c91f711e6498c91587970e62134c027800700263ca49e486430cc2142c4bd898113f2271c4b7891d2b4e4674ab287b502c20ec4ad9844d097e11dc0ff833f01e956ce11683d310ae10d4134832d0705569e269850b12fe2794478897b13f2239c093954702ea081c1e98147072e112a9e4c79b1fce56844799263075a48ac3cb822d0e62134c0038f2927925594ad380150022112c2268869076212fc3a5958708ee0cfc17755a7802a00441fa83f110ae11dc19f82ef01ea1f2c06a53c99e5246749e488572a0d56467f395450e6123ce7f388f300da5352479c19d24c60eb491587971fce1cc4269804f23ee01e4479926f0c8e142c4bc89f7136e0764ac2d5bf24de1c6435088810c0e49dc3b783c129e5551616595e891e747dc0ce84d32b42074c8ce812711e6022c13b8283021e48f4850958524f21934aa183e12a8956160e9919d024e06743cb822d09a61e6cac293c90c861a9c35586ad2a8e1efc10a8bd71cdd4f263cd943f10d249dc39e87bf0ac6204492c92730c261d9cac893c909d556163cb822d1e520f4c21d88570706202c408832d24ea49cc13494518f82247c4b489e90fe523ce0e9919d2b4247dc0ce879709a6235c46e88db11aa27e44b489c713ee25bc4c1891d11da550c28592790c861e6c479958507a650fc43492770e7a1efc2b1945124b156160938797045a09a40b89447865a35b60f880f497af1dc43b795b324b123ce8fb84d311ba25a44c1954324f21e5c28588db138e2474116827705961114ad68265247a05bc1989275115622a43de81ff097a34321d6c3ad1fcd1cc69318731249e56dc479806900ca019c8fb924f0ade06a4915924f23ee0f5c8978bf3014a0b3491e832f288e2f5a479c06900ce0194897804f011e023492795b7033a48ac92791f707ae07446b6919d03e6202c093817124ea23ccac295688253191c0944731a4c63f9cae8924f009e1cc4039806d245644bcad081bb0f2e54c41978335247a202c93a4731ab42493c02791f70e620eb49154731835a1cc23dac7b52b4d55ae93b83a30c26053206cc0d9000955a63c785c9297d531603694b3a9aa3f9a094c4d3025151463b3861309d525d63b7882710a2212c434838d09220f1a094c28702511cc6143808b2966028a1d6c06f29a904a63cb94c501470f5cad6407da4e201f47f39551014502ee0e8803d0139028e03e8fe724e2498c26980bb059e1cc4a9180a3013649bc2b3800b004a00f401d9259233a428430681292b560eb491580630f2e5144285923d12f627e44b784e70b2a2044939412980fa3f9c93880bb059e1cc404d803d233a028c2b392592a4649bc8fb81a502511cc6938807d1fce02ec167819d039207544ba809f0ace1cc24bac07d1fce49c405d81c903aa067402087318252496205dd24f017625d492782cd247a5144398809caacf129c9e754518076045485049758e62028a05dd24f24c61cc405d91f70396574205dd24f28a2027c01e919d024e00ec850804124b2009403084d3022a03f491e912f1022202cafb927324ea48ac2ca87630f8208b4274897512da271c4fb89df117a1f5c05d8004a8a301840ce84d304ee0aec166922b247a08b43cb83d704ce247c48d896913ca260c478850b0c8e49bc0e8919d02120454093912f214251440b8555189b61e742ad85128c8308cc4d5463d8c7a1b34320552f83e644ba5f5c70b0e4d2f060cf919c875b190c322956b032d04a6937927100fa3f9c167926309a647dc03086470252) (ReplayFast.packedGroup 6 0x18b402584fd0e721dec93b850f0cca514a3e3cfe700f2099c29c92590a8249bc29692630a321f1c33384d92af11f1e7f3919d2ae201e4133854124de14b49318519076248f48fb81270342213c321866524f21f1c0ba88f113ca246ca9b955d2455213e03c8fe704ce1504937852d24c614e492c85192b2a01c4aa0912f24ee1d6c427559580f23f9c133852d24c6146429c925909b21442a8dc7a72a35213e42780fb0eee19ac850558597ae49d2ab8d24f1fce099c28c80790a72496429692630a8255c493749a393fe268aab8c4d900f2221c43d927724f2550433287a70a295556268875d2aa9552615894e884cf099caa2d59b24dd33fe269958493571ea41fc943e91b720a436f81330c0918ce1a194fa8c4f18cc31347c787a60f8491582b10c81099e03c82672a8a1f1a133c7c7076248f47f3959d04ce0154a9182b1245519f6116833504c9099e03c957504ce1f1c33e91f700ea56747f387a707f65654aa442678f8e19f48fb80752b3a3f9c03c88d711b626ac4fc89c7245625bc48e822d0f16099c1e9944d233a00a467f8075289a467403c87a70a1a50fc2a5927724b21d6caa5c61313af1344275467daa9649e47f3959d13ae01e44369277034e022caa480290e8a1ce433e919caa973f9c4eb87c70f4e069caa449d78f8e01e446e88db12d2271c4eb891d135648ac3c5954b2a6e49e41e987a7287e49dcab7c75b0f6526ae46e896913ae56743e384db076248f403c823300ee1eac15885151356152c1fc925924f21d743c387b2aa931f1c26d83b1247a3f9c03c808b005a00a4aa49259233a152c31694750a2a16b4ab7884ea8cb08b413347f1845a1e2ca3247c780f21fc43e389f38cd255d23e3c0792aea47dc7f3926300ae567403c878909a61fc4321850b1302271c48e897b13f225bcacf922b045a09940d389f2861f1f1c18749f3865a01e43c484d31fce015c285897913ee23544bd89f912de022c01280032a92551cab881f101ba27caacfcfe724c6134c1d8923d04660ac41fc87a904e625c6003806f225e55c44b847f199fe56743f883fb17ae567406a8630ab2b5134ae44d85845a55a419a95948fe30ec491e92632b3a361491591f71fce069c8fb959f2b3a3f9c02b8079011600b401487f124b1567e1168fe700ae01e43c488db138e2474a9b826507a62f5c1969275066a44bc06a80f497af01e43d08bd69b0b47dc9318f2904660ac41fc87a904e609bc258806f068a44bc93a85c91b0a359c0b781fb19b153b60398233080653b2ab8c3b1247a3f9c03c80112ade55c4427559d80f22234927559b911601e2a74c23329d1564601481b901155616323850aaac708b4ab1557980ea1442ab5c62d03a61aeaa91c0552a4608cc915555f8d9226be4d789f5138155163329574aa5321b493b552380aa014c91591f729d30fdc4d554c58eba1e143d9545390da49e2a23c48909911fc68ce9583104e1dec3f853c98f52571246fc5d10156265c4ff88dea56721ec93c5271911a01e267fd27910e601e25f4c8dd29d21eca5ebd43f2b0527a6a56808a93c7049c0d2817492c3073c4b047958ce25672398c519286d188e03a95fa8a27188c36f450d89b601d43398514867f017ca9441498f3a01f626d833e80f301f4938879d00f2146426d8149067f01ac28941499fce01f419f807d00f21464489927080fb01f4027926309a649c43988fe700ce01a403291f7245644bc116879702921e643cd927524f20cd42e4864d07c214320a4c07924e21cc47f38149059e498c28392590a3a26dc937414980fa1cc47f3806723ee01a4915924f07ae1e540a4923c8f2b498c03e87311fce01a49158797045a0194897804f24e2202c408927524e60cd43e082690f2a4aca0a4c07d0e623f9c03281488e6301e4931852b24de148492c873113c657a24edc9f913b51cc603e926300f2148492c85190a5649bcaa092771106493a286c2692af6143203ed26300f21464938807d0e6249bc295851d1fce49641678041013d1cc603c85190e62278c92c85212b1a3f9a4f1d27100f2146416588110ee21efc3a2879b2bca572a4e6c9f113c51cc69388731136f0754a91473585fa1d8c2ca83468e6357a47f34631839a1cd203ed5d124c6493c03c851924e201f43188fe7059a26dc3cd873092eb07444b0c03d014118c6931807924e2148492c86610c6253524aec62b0d7521c63fa8795923e25a44f446618ee22582318d2630c6248ac93880790a4249643b8924f050e56840318519233a06dc33087490f3649e44e6891713f2239c3ca84d9008e02b427e80230c0e18ac092945302991986931927100f2148492c877100fa14643df837729f61e5203ec6310cc23f9c03e924f00f21464ad781cb0cd21aec35e86f101731c24393407d8c6219847f3922b249e48f4140806300f2146493891f70146245c4fc88e701721ed43b792770ee249640d18bd7006e01f205cc6312456018c927923d050247dc3308fe70f2e01e428c80b924f21934a9487b5817646720a4c109225d02e603c85190c6248ac031924f247a0a048fb80a3122a27dc4ae83d70cc23f9c05d919d034602e492c954f24ee0e8cad840b9a3ee493c31886611fce01e428c9271245648f4031828101461e6c05d919d0346049c3cb95290c861efc48b89f911ce230411684d30f6a)))) (q (q (ReplayFast.packedGroup 6 0x17c11689e32a4e54b2476c5352aa91ed606c805f017e01ac2ac88ed033e1ed2476c0d900be02fc071927907c207542ac80792b1a48f414295371236279447888ed02ea0494093919d007a55f4a9448ed81b2156403584db0c861442284c079249e18448fb922b249e01e402f80bf01b2038c95943f587ea574227ec0372aa90fd606c80bf00f214242ac80e324f21e1c1fa88c124ea13f491588e72b1a48f2473c28512f123062ac884f80d618c63d1943689fb1564035942887eb01e406c80bf01c649e443d924e81c7156426d8665081902fe06c807924c6038c03c84fd24e2493c1fa80bf033a01e4427923d2aea0364164866907f618c4226871117ae51fa427c0792aea1424938924f07ea01e4931878901b213a433483fb24560a144bc958487eb02fc8fb83f5178118bea7594be87eb566c93780bf033a49c4927807910fe0fd4317927687eb01e443f83f524ed038e294851f01c649ba3f8c0d900f249c492784e92ae919ae3bb866a895312a49f24663872e0582284c0d900f21d6c3ae92772a9e496205fc079017e13f6445926e89d301a415b850e817f02fc03c9271249e13a4ac144eb92d2247a274c0d903a218bc1fac3c102bd0fc614487f084e71b3433a40e587a6190c0cb40bf80f2222c93180d900f249bc05f851f01c74964aa79582817f567493782732456467403c926309d647dcac1884f01b2075403c87892a9e496401b80e3050a48f405f83d307c2098c226927901ca569c0b780d506f22e82072c7a1287e190cad340bf81b2553c92c8037024e075411680790f12134caa9927913e60fc41fa80bf04d2245c48f891b13f225a44f288c1130623c4002850902e2029c0f880e527a244ba05fc0d903aa08b419680bf24ea0cd489780e780ca2d8205fc07901b2553c92c81272aa649e401b875d03aa1e2426980bf01ce52fc4bd89f912de13a4ad28b9d0eea49ca05fc079024e00dc3ae878909a60364794839701ce52fc4bd89f912de230447384e9000a051c2c580bf09f9039e19680790eba03644039273173a13a44b689f7117a23b400295a301ce198a5cec0d91e52162c2ca84fd89fa42824f9c82700f21e2422695a70c8650fcabf87a117ea035410a8ba281c70364aa79259006e213c09381d500f21e24af6927901c6569c1e9864302de50fc5ce87a101a9038e06c80792a9e038c92c484f80f2036413b82c9247a560caf69279024e01e43c484d301b2553c41392590eba00dc4f983d312f249d43d088690c86213a4bcc22d12f127ce03c80e38eba1e2407187b289d7467493784eb00f23cac06c81d500f227cc7934f2b87f655d2793c0d900ce3f9a275c16724de08b403c878901b209dc164923d09d649dc3ad886d24f20fec3348bd724ea25e619894aa922b52a43d944eb81b209dc93780790f12134caa792590eba13ac427c3db0a1513ae06c82c9247a09dc11680790f12190c27595ad04ca0f4c42c83312b0a49e2275c0d924de553c92c80790eba1e247958f2710e613aa071c22d00f21e2426980d913a627444fc89f7118223b448a8979000a05c4134850901c60cb4ad1866380ca44ba1d9c197003203ca139d59d00f2036403482b70a1e49e442780d92b3a0adc034926300f2075413985190a3e0284020925884e70364ace81d5056e01a428792790466467403c92630f123ca443692772a9e496413991f7024e1934aa3955307a609b4225844d09120ecc2518477069654ba139c0d9056e01a428781d504660fdc13682730f4a4f24331946ea79303647f3c1970016026a6b6c0b501e51846448926e89d700dc2698917123e27e44b4896f130613aa304c03709a6274c4e889f913ee25bc4bc84eb89d213ac28585090c2218244d7c7010afa1b244d7865296c3026c4b8c00901e513f6ac38198880708cc201942687b755b43d943b1918625ea0bbc3db2aa5036603c8fe709fa09dc14f924f01b2015ca91926281b33f9c03c84fd04ee0a2c91580d9076248f411980770f5656e413840d980f23f9c27e828b245608cc14f924f04ee0ec491e8b611fce069c03c92630f12134c7f3852d01b2190c285897b13f225bc4b88fe700f213f4931878909a614b406c86430a1625fc4f288f1051648ac13b83b1247a53543218233068609b41e98d6d02ed25c603c8fe709fa0a2c4b8922a96c347dc1fb807304da0d0ca5940d981b20ec491e80791fce13f4145922b04ee01cc119829f249e0fdcadc826c875b08cc1fc87a904dd03667f3807909fa0a2c91583ad23ee01e47f384fd051648ac14f924f04ee143c93c80d9109f21e493740d99fce069c06c47c7846609cc13883ed067903667f3807909fa0a7c92780d9233a074c93184d30a5a09dc145922b0a1e49e4aa1897f13ca23c432682330f5a30242ba862d00961f1c13683d302ea04940ae47c7a4c601e47f384fd051648ac1d8923d06860d1489792750b92305a06cc0791fce13f4145922b075a3f9c0d08127005201e4931852d0f12134c27e828b245608cc14f924f04ee0ec491e850f24f2550c326897b12fe551c4fc89e5118223c40ba83d304e609b43d2834324ea44bc2e48b6101b1143e11993c889fb3f9c03c82670a3214e4296854124b2498c93784d909fa013c02a8053245647dc3d5953489fb3f9c03c82670a72496426c854124de14b493185190f8e) (q (ReplayFast.packedGroup 6 0x44c2a43c62d29bd1036035840d227621ec89482c9139e2584830911b033e07b45c84bbda90e54845de54b3a47e19249244bbd977a35ec0b48cd4a90f2ef46bd816b1ac9520e3ae88e6a8ef0cbc13243a38bce01e49f283a3224a01a450494b3290e010415d80a08747179c052942d27ca447403c85e728ee520ca9194b30cc2446caa79139225a1e5c13b82cf22520f340d183a3067e140c5f35483a90e44cca41840d2a9e44ec4369138aad30aec0525557808255163b884faa9bb1e2c3cb9266a8ef01e49f294772262548c291912c9c0b1e6c3df45e7aa8a4f94a93942d0bce537401d80791c0a01a4a34809e9c0b447403c912513fe01e40ce912d03a20754894955522660b34702880b282d381689483d72236049c896806123ee25fca9281750c9a44ec3cd9539079a44e41d18e04aaab1e5c030828907e2221c07b913913a2553ca46912aa8eb0f5c1449474aa8f12940fd5545aa4e4f94896942d223a44c432385e700f21c5c3948e72aa8700dcab051fd8c9a4a028fcd1f90c8a47f2a9ac3d728e9543630694c08bcf01e42f39527021652ca2f3d4dd007601e49f2950d290e44b43b8852329be44c435881d103aa553c88d912922720f341d19535282e179aa9ac80b13fd543603589f72a1953ae15d8069013d179e2f38e16a7cb042c03c51fba7ca494c9138285246d47ce019878928e253ac285508b856601a49e4462fa11647ec8fa91f30f1216f402e80330c5e51c2936c6470c9249b2a98c70b03f954be093802f0152230aa96c63527b554a666a841f1a11549e0359438aa4701ac4fb5521895607eaa86d13328ee0754aa79129110e44e2a84cf250dbd0016a92800499fb107c2148cfca9bb509c03c54b3a25a146c895542d80f250b401d9426a807500ca4654a9a9525232a16c06700f250b4a59809c92bb44cc4ae94d590fe44e22d0c0b10b4244baa60d48d0eba00dc4e994b9a822275aa59c1c9021644a2a58c789297d52ae02d832f0f160992a46c75d0f65521e89985252259520e8998531225551de898853b226551d68fb957b24b151c62c8948ea7ef4fdc8fb546f8eee13eaa36c403227550b6033942d013d51a615989fea89f12dca275453a4ea1e5c19793f6a89f132c5fb542da85a510e4ff8078a87b1c2c9eb542d859a019c03c809d0396042c89888912265509e085811720c1505e2de85bb226d4fde4c184eb04c94f969f29241050248ba9f2c289053648929e4c34525671e941385279a4f2499428d925aa4f314bc2919256a4ef051c47480049b0b081c6584a098f5614524ffc10b0242449a4fbc79d0a29236e031959887fb06941fe47c7a7ce236a158c2b10f8d27d6030954693e30154a9848e78f16239a4f7c78f1b090a960da82a48253018c09449ed846650b205fc4d9017d27ae03780d8939f00ec4b749c983a655f24e3c4d92aad271603195ec8147018c05149c390da52e24e0c22b28d1264e11394dc92d7520ca40489d9126227211fc22b047d09161158244847b08ac11e42438456090a0f7c1e303dd139626884e489cf134427344ed89a213b247bc41111ed07d60f281f484d308b4134450b89a6142a132c22d04c913f629a84fc92b725ac4ad490792d6241a47fc96b11fd25a64e48992919325a446448dd92d223724c0c9c7130102ae4f580aa932327ac4c8498b93d6262a493c9eb124d26264fa8988929327d44a4492593ea24924dfc9ff137d258e4ff8962918b27fc462498d93fe26324b2ca0912c925465048950933f27c44cf48bd93ee22f2412c9ef104926fe4f688248e6f273c39b46c9938a1b224dec9c10d91259e4e186c892cb26f43644963937e1b22230c96508c123864b38460918b258c23040ab91c202aa002c8c5000922f645e80049193232400252758f2e018c2de94bea4e71e8ca95527180ba55a2937c1d32b01498e3519520a4b3018cad6440d89b61032927c52b2bbd0f4626d83d084eb08cc13a523d84625422120c765048148ae26f94b0a3ef018ca60519d8e125432897c4dd28e1428614a948c9fcf1364a3a4f2b89464fda794c07528793c9e118944e97af1364a3648cb80ea232a09ac1e902690bbe11a82ee84e308cc138426f846609ba2c4c4dd0b11097e118825e84bb08c412e42598462096212dc23104b509b6119826c89f3136427c44ff89b213fa28ac4db0a290e5611b83948c0b137c30242578462095a0fec1e703f9080e0f3820283f7079c0fd44fb89b213ea27bc4d909ed100e03984028a1b1e9c2864bc180e656aa187c235061d2e8e03795f6973b12b4a4349f980ee505a4f9c4d928851fc602e8063224902fe2d384fa80f301e493180bf00c61fc491549e58896122422645118bf619d2195c17900450366159809e80f30364195806709b601e493785590cce14424bcc1c9059251da308c2b729d101e61958079112221e4442924f24f249dc33994608a1304acabb432b81b2142403491f70656018493187ab286e01e44bc924f01b247dc195806124c6156430843f580d208cc159834304e10cae4bc80d90a1201a405f83f50f561cc2192c32508ce0caa4bcc9f301b225e4937850900d247dc03089e524c527ce06c897924de142403480bf13cb1eac2ac943692f3036428484e92b7d1ed62a794368a1347dc91585090f6a55124b7c2c90135247e035941c91e3) (ReplayFast.packedGroup 6 0x15942a793b5272a1e243d989d12936446c67f92cd244208cc1a1818904d955deab8928900ca00ec04f85190c6654849d494a92ada4b343c183f4aae3019401d809f0a3218cca9093a9015a0c54067825b0e7213c41fa937929524b32319c0ad007618caa90c0ad00765484319c633251255ae18a80ca8c67019413f8632aa4302b4032952127821e1401d956b013a27ac04f92cd05920afc9a592892ae255d69bc85a729a555c6032956d0a6a147c9da939503960744a1c922123d6190c19f556d80721d7c3d989d32822242ca4f94990b160bc4a9d556b815a019401d85550ac215ac9ca9379276a537488d86338c664b32a6ec06512da13f4a6e91eb01362244ab4c1cf2695555644893b4aa430d2407954dd85924acaa6ad46d262952a63c5941728d202b404f809b291a274c4e8941101ee446c9ca8559276a13f48f581cf03864d2c8f79220a8db0d24a7d5469822e4462a0bc03b07464462959c8912695198e01c89d70486181c33151fda31647e608593a89cd71e2c735513ba5124d2c2669137910a4f0a898c78b051609921cec8d711aa242c07b824329320994a32847d073a0b7c24d88c50b73254c1f345b38b661b3c2dc440d81ee446c92c8019081944ae3cb8063045a134c07b949b2236496428580a702da22f288ec79700c60cc42dd93f6a2371e5c0318e7f81ee25feaf7826492bb0d3c3d294248c530d3c9594513a3f2191c8fe41898046062407743a3a8062ef20d1c78913a62744a08949b291e1774a5f41778c52144a0b8c127034605c2048c09100d24f940bb9419225905de9f28091074601e489b817722622574a0b897f223a191c38b87291cfd25fe0e494d492bb422c4ff41778132067403485190ade15940ea81cb03a244cc8959129223a446c3c489ff00c2049c01b93c902ee505c89d94bf0f5225ec4bf949b2bae5114a9289d107a625740b88429040e051a89bd3e5012201a41d1851900f251a404d800b004a010401d803d2256418488d85910232449c9e49137282e1e3ca5491330ade44c430684e712da526c2828cff0c8a51b488e54a98f1e2ef44b6949b297e018488e8403032e52a489d5469812251a403c4cff80c233faa31c7a928c553564479128a9530fdc43d9128a8e310ec2615461925e2382a27c7a904e1507e1758754a4db48dc43d9248a26b223491b49e386661fd2057c7cb015e0bba42bd26d23e9024603c809113fd1fc614080a281234f9489280910746146403c89e3226215bc2ac856522665374896912b0fe2507ca138ee5226a513ca0b888d225255b444691291dca019c88e801100763b8c88d819f006e569c326913b0f4221fc89c943f10ae032aa27c75d28c247da89ac58b0b1e066418d9134a83f072c0ea911d2aaa44a24f1d3e5224a02441d180790d021c5ca0f912d0fe2223c89489e3289e447432381ab0e5230824f1c7970a32067404a81c9039e447488d86470a1625f44bf899f2a4a26ec4f186a107a60f84303860d0c1e44ec89591390ef650fc27f87a10b16505c2f4541f8746156c035913310f2507c89d546192fa267c4bd941109ca17a430387130d71514e2c7948ea89f019c7729426a85b12b423b52358dea22821f7c3ef032d47be02f83f09dcb00ec04d4ee18f465072048c3a30a3209dc048856f0ab60b341678ee1244e223c9164ee19dc244a444791309dc301e402d8ee124ca514c91f4ee180f23014399888f249930164479236812301e460280912266043492048db8de218e2399c05b28a5024660283a304ee14640488733224a449c02f878b1dc244b44e2913b111644c42b2912b0eba523447389d1226e03dca4d87a111b6209ca6a4ee18ab2222c898473380f20e8c6028ee1246a1ccc1d14ee18a3215642a78ee1111648b2770c2772859024660282d30746024413b851923de513c7728ee1223a4494896878b0fe2222c898856522561d74a4689d101ee526c92c850b07a62164a2686092235513e03c83a3180a0b4c8f78733246b0434912473380f21464445878b04ee043491d923f24ea1594a4d8733247147be13b85190ab2153c8f7942d223a44c443c88852276518489c51efa3de48b443c8885246a5184919542d8f16222c91f925b1cd752a4a554c0585924f94899888d22511cce4e8948c8c5f12cc2f3c71127ad10361e98196874750b42f383a3081a18bc88e80a5056e0acc399495d8f6652343ad8891225644e4aa791308e67449c89481a9289d18be20685e72ad2179c0528079285a179c1d1840d0c5e01a450482b70566257491d873324992ef601994708e6707cc0d484b7174e551c5fb462f80d2282439980a1008200ec3174733856604348f8440d8746179ca16840d27ca2ef405282cf224a447489483d7224e06a425b8bf30e662fda4aec0790b7a25746024c098ece275a5dec5e7081a0b34052495d9cd605ac0b48e2f2a423472206c3a30bce50b49f2911d224a44cc2069127050a2ef49f29125081a0b4c8999127050a1e2ca16911d00be0e8c2f39527225a25740cf81ab223644c4ab5912b291a274407b949b2a6e05ac285495da23a44cc89382850f16017c604864722621af44ae953122562e9ca46816f13a203dca32440da7ca44cca1683a30bce1034052556da4de5352206d11d224a1034896878b00be0b2489483f1123a260428586472aaa))) (q (ReplayFast.packedGroup 6 0x273c8f580c1231606649de83fd00ce55a49bc80370c1a38bc2b6855b27524e5493a897b2822275c27387570ed616449449119007e0c5412d4e2f87fa019c09d80c128d2462a1fec199277a48841fe89cf23d6029c9da81a5024e0624060918b0f2e373e32381f313e90ec609380a9005e0ec24bcc0670392026a477c55523f90ec626983b119fd0666053953a8277029c4bc93b4814f0624060918b00b608b44e791eb11de15942ac856b0ade4de49ca93a9277a134401b875d0b7a49d44bd94111216523c5de89d70b16446401d8dcf019e029c4618e2f0276066413b82bf04864a22717c1d503964d2ca3a92209b9f0bc418a928904fe27025b0c03f04ad23be0c482610182462cac6934b11de02940e59221081607cc1eb8d0903f612bc71780e11b9d23beac6934b059a231e44693bc831303048c5805b139e47ac28c818927522d84ac6934b118e4de401b88ef25121dac13d839f0486242407b926f014a0b349de878b07e2147c1329221272a0cd446587a3278149be4779289118e4de43b5851916c256349a5827b139e47ac01b839f0486242404080c12316016c0e5922103e605c61eb817091df273c8f588c726f200dc268851916c256349a580c12316016c116803f057e027ca9e806b24424e5409383d703e6147c0b893bd11de1dcc461825b01520c5488c48c78a3206249d480c12316231c94489f30b4e49ba463c9cf23d614640c493a916c256349a5954f2786010401a876904f655e49de82cd0ee2231ca90c0bf22312d8628c80c12316016c4e791eb276a2d849de85290f1614d49ca937900d6010404f827705920afc9a592892142242407b8265066a537631893c0a8d3027c01d926f81fa44625b0c189102a4ea20a4c1492729273e5b093b5139e4e5403585590175273e5b093b503a200f493792cd139e02ec052958d00ce09dc16682bf2696102c91093bd2512028c3af8917121651a4292851f27524de4a96862d278613e41d085a7048600c488c546987ae06a45f9526f80d20acc04d49cf96c24ed42b793bd0ad64ea4060918b00ba1e2428c85bd297e260c27589cf00ce48841f8934b24de505e43f93c2939f2d849da856526f215bc9de856b275203048c5805d0f1214642de94bf12f650445de9119130613ac485875d03a200f404d89cf04ee0afc9a592592512105c01c8242a827242c1214b6183124ea444589eb902a4ef24bcc2cd059225ce95993bc91cb01ac2ad809e87fb4e54152c06b2aa10626060810b2315030603280c104ee0a949bc9569277a062488c8041013e158408b93a8854b030413b806511ca14644f5934b07fa4b345b0809b039e07540e491eb276a4884a09897b12f225cc47482a5223206249de855b272a1e5c67f497993d64d2c03280c104ee2d8404d81cf23d607549da860d006e239428c84fd13ae4ef43b589792511504e4f5934b00ca030413b8b610136072491081d5276a073c8f588e50a325044a2294dd054a44625b0c3fd259a239428c80c100ca0024012803f007a4a248f5876b04fe4ef42b7855b0ada4ed49ca93a90c1a275c4b6949b23ee16ec079834927810ff64f5934b11ca1464060827700ca2e8c1fa8343277a1eac136875d272a0f4c1fb922116c2018426881cf03aa47ac9da864707f927ae060827700ca3e344f59289007e25e49de8289259a0fd41a1873904da096c12e838d06260c2c23b84ab01e925e60608277007e23942b687732752096c18a946891cb030413b8065014a027c012803f007a00ec94491eb22321dac4728979269627ae14a827b277a2e8c966497983aa25e49da92210c1a0a94a0989d691cb01940608277013e00fc94480a511ca4ef45d192cd04f64d2c0ea93b50a5e14749d488eba8764e52472c2950a6a4d2c0ea93b4818355ec03280c111ca4de40208565013d239606089eb004a00fc01e803b251247ac88c876b118e14642ac856f0ad64e549de93a90f12505a463c0a52b1a06740e5934b24420e7c0f6812711d6090a45ec8e9121d030603293b52a4247aca9d93bd17464b34ab49379006e18344f58009007e00ec94491190ed655f4052819d01824d2c1cf8243121e23a40f6814e81831dac306803709a208b44bc9221024e017c15288e5118e23a445e891112e6526406084ecaafb019428c855b13ae55c49ca49eb80ca027c28c89eaaad301042b3809eaa77222c9da552180ca00f404f809b0a32073c4f5934b26f2159c6b4c891277927ae032957d13d64ef45d182cd259a027c2ad856d0ade4e549da9521015a446c4b694dd23d6070c910867b0c8e55a4207840b07ae35a2a6ec0370c1a139c4eb858b0ed654ec18a928893d755f426881890eba446401994dd276a07440ea81cb23d64d2c910812713d64b34116805f07e2245ca0888c3017b02f4a4f49eba9ba4ed40c489eb28d215ac9d454dd83125374a90d46927515376a6e939500ca1554a90809ea9bb55f43c494dd293633fc91081c9256555f6032809b2af70b34a9093bcaae3446c4b65521859218ce446934a831300ec0569521275218cc0c482b305920afc96692890f1655c49bc85312ad955c69a595710a764ed4abcd54f2aef221c9e155718ebe1e2c9a580650f66274c4e8890b223642849ca91eb0a9e54b405d934c831318cc056803b00ca027c28c957125121d7cabb937909b2) (q (ReplayFast.packedGroup 6 0x6649d489eb823244620ccc8c70292001498a89eb259a0a04937888309724f0c3b7819923160194a1d939500c6099448c894306e20bc46b4911905f24a2401f82c704b549be0029315066220249e04d698076541a4f5c059118e15bc15d879f24dd0f6e1ed94be92e727aca4f48c18a620e8c88c803b291a2744a4d805900d235a4a5f806100ba48848c581cb12e5052602c8149277a1e143c493c111824e520a4c0590ade1e0c0a492cd057649bea9c88832785052602c856f0f2e05228fec03105f252628fcc06300ce01640e58005262a02740048025007e00ec944911905f2526489dce7f121144de02f83d728c9422e02c875d0eb64de4aa793c292e755b44b9809a9ad31e2403485bb0b7a4f048c5956d0c5225ce156928891df1df412e481b8d9619e23f8c739286d1cb639c825a8c23123c9f7450980ce0724050440d8ee6096a1fed13727690a6e48588ee847b1b4c39140e58bae4de411c931522320c942d982f90b222f22060c9770682090a02cd3b5000a4c541fe8611272a030414d928900b20094020803d00764de48f591190a3a183417c88ea80b34ed41fe8611272a0a6c28493bd000a4c5402c85190a4614749d493790ee202fc08a911880b34ed41fe8611272a0a6c28493bd251203040338005262a016439687570ed61da49bc93c30ace206ca96809d29d6537c8f5819d259a181c01a806301ca08f4484890f01ee23a4a3b814f231607b488d80ad2231039617c9119017e25ca02cc509277a4a240608067081a44ec0729379025600e48f5897b12ee0d0412187f1073e016404d440d8a124ef49448397081a0724447934a92f718344eb440d8182019c00293150136027415d856d0ace4b349d4937900c61e5c39980392316090c206890881cb0304033908b122e25ec89d9379007235a44bb834104861fc404d82bb259a018c3cb925901ca142a3f8c1c303921fc289dc005262a159c3b88121022a54849d4508b8182019ca08890b1ad24de42b3881b013a090c0e1803523d535a601c89d70c0e18348f581c302c1206e03385672ad2027416781c30fe34d2c1cf91ea8a134a243f8850925651fc60029315004a010401e803b26f247ac88c860d05f2206a284c1c90ebe14a43c480c100ce001498a8979013a0adc9668063110a4f0c28493790ac24ea439987f10f6514266b486070c1a14248f54d6980721d7c4eb89eba82223be4e987b285370ff49da803f05364ef4448934b058625e23f8d18b13a21036a4d840d0c86142a14dc03f07fa019c0029315058e027c2b689728183019c00293151f1a09dc3f89289007e25e49a5829b050203023f8c29104f20a349de92cd17824d2a308c3fd00ce4ed400293150c220094020803f007a00ec9bc928923d6446430682f90fe20be4477881b852214d447547f1800a4c5428c855b11d60a449de461187fa019c9da8005262a206c8c5861104ee027c4bc855b26960a6c9de461189b6019c30892cd0fe214642a7855b0aaa4de49de93a90eba1e2c3d983a313a64464a0880ad2ada13f494491eb04624f62477c9132779184603387ab286e18449a5855b1ad1206e1fe93b501ae23bc3f8c067013a07249a58d6900ce244a254c31d04ad0ff61fe84a889cf4ea49bc8771017d12a60cc918a87fb0ff488c803b24424ed4002931500ca139c04f809b0a32067440d92cd00be27ac9ca86470f2e142c4bd8983282213ac3f8934b039e47ac09389f503e253e4196826504f212a494493bd099a159c9e1954326f127ae28c8065000a4c542a7855b0aaa4de49de93a9050a52a240dc06507fa446401d84e7013e001498a881b272a15544b9c1212751206e03284e70c524f041fe91190076027c28c9221276a3e3403086470f1e142c4bd89812822275440d93bd0ace029c9bc92890ed600e4a4f858b29a5206e03280050f5a12a4a46881b03124de2273c3fd223248849da84e713d64b3415b82bb12e527ae28c89eb251209dc84593950a9e156c9bc93bd0f1655b2845c05f04ee02b403286470f2e142c4c184eb12fd139e9da922107fa44644f5928900ca00ec0029315013a0674447934b056e0b3c22281cf259a4ef48f5805f0f161d7c09384e7272a19ec29486471c92084c4fa44e789ce239ca6e44e789ce14ec9bc93a9017e1ce41e84e2f8c8e148c28549eb85860b1c4b949cf807e0c92475c76b2932502c4eb44e78a5e14d428e93a911d64ef2254c005262a0a6c148913a87fb001408a931483330014084931481834ef496680a78f3e1dccaeb827104ba12a412d4059859e4d2a017c46d064d001605392cd00d20acc002802f03124de402c93b50a6a27aa02cc0c12316001428c80a7259a0acc034802f013e00ec88c80a9007e4a24115818926f21344052819d004a273c8f5958d03964d2c910839f03da01640939276800b001488c80c101fa462a0c4c0410ac2027a002c0c12316029c966908b278200149ca927112f650441598069139e47ac01d809f005e15b42b58561277a4ed427e937882771dfc12d402f818247f2002c0a7259a0acc03480c12316001488c803b013e15548fc4005814e4b34159864107a601a44e791eb0182462c054802f02761554504809f014a190c020803f033a061c9bc9289244213441158059024e00140ba413b8182462c08093a8814f04ec05393b50312) (ReplayFast.packedGroup 6 0x2354a9f805913c2275498a948d0f664de4397875713c627242df93a882e705248f58045046249bc2e0939509b653ac9de80a1000a4174056807100460494a6681f12922506404588d501ee02042e28643031605cc9105419800a4174029805524424b340c59418a92300140d8905c829317049ca81492806462a2e2c071000a4174079941d065a1eac2e25403808a136c1188071015a008c096800520ba3e34a6680f3095e046c98a956529210166002905d00a20114a7593bd2782235407b8059259a0cd4898526f8b824e54002905d005600b494493790efe49bc4e4c549017d1706002905d00ae4f04a7593bd0f0a02847c58f8f0b820094023804326f247ac3ae87b329822754306953f0c12068404548c18362022a2e2d13125991706002905d0b82230202cd4eb277a3e3418a82a904b601643be957726951706002905d05324ea42e0802d2ae917069e0800520ba015ca7593bd0f0a2724a5f85c50b82142c14c93a9016e02847c58f8f280647ac0d8808b11ae5044ace9574a8074f04a7593bd0f0a001482e80571392142ca5f85c50b820a649d480ad016e02847c58f8f2ade566c9da952d26f2500cace552d8aba54b2acec75d2af9566e002905d00ae4f04a7593bd0f0a02840de8cff0116488446a953f00da04ac4ea911b259a08cc01184d9291a4de2ab7d3c1000a417402b94eb277a1e144e494bf0b8a17042858299278655bcaccc885276955bea7593bd27861d6c9d480b71f163e3cab789d3282255f49bc85a70aba56563168fe6aadf53ac9de93c30eb64f043c280a10f65272614c93a9000a417402b93c129d64ef43c280a11306260446e89d52b2a022c0dd81a7036206f49a5922123d64ed409589c92ade4f0aacad4eb277a001482e802b005a00a4944937923d61dfc2d380bf09fe15741fec63507f9564e15e949526950f6e3c285bb07b553ae002905d29d6561608d9314a9ef1daca4f94990b160bc4a7b55838ee2157c05f5581809654b205fc047017d55f64eb949f2af71b942fb859b1322259a053c2af014d558e3c89562aaf3001482e8025005600a494491eb2adb0b143b99551877a0972a9ec3a12a79552e03a8912aa871daca4f53ef8f3a4fbaa9ec769048554ee0de808aaa43043c88c54fba8d24462a7cc5830f9953ae40a926ea9bb001482e805500a24b345d1918a917b22f40a654a98c1a23aa19ec00520ba0cf4290804726f1525600281bb20b9522e2b187bea7ef0cb49fb4d6584c24d2c910840b07ae3592a3ac6f5114d49be9d48299800a047482e40a1800a4174050926f277a51a488c8045251209f414792cd262a2e8c8c58815053151a6002810f20b94fbe2a983d0a567001482e81a10372488431193b4a4ef001482e8bc10c464d2c0e093b4a4df001c004800520ba0a2c14e8297259a4c5494480452232001482e80fb23160d0c07943edaa964f0a050c0a107da4462845c00520ba06b40d0934b077a47aa4f5c1132751139e3d5827087db09dc002905d1f1a044c9d480fb2316139c9de828b053e0a7414b92cd26964c54944806f068609b413883ed07e61ce412e825b076e231e185847689cf139c40a931489cf09dc002905d1f1a0a0c14792cd251201bc053433d800a417428c85270a42139a050c00520ba0284944827d259a0a3c98a8297067a4ef2460c103231512a600281a720b90cf65d182b18292462a14cc10727510526002810320b9028613b800520ba0a649a580a1259a0a2c1418148853309dc002905d05320a7c0a4d315277a0c5420640a184ee001482e8f8d00b24c5414e8121277a4ea43b9879f04ba0efc9e187bf0ad222049da405980b20c5412d95150e721cec1d782b1067a004413782ef07e611da02cc3b70951001602c88c1118e00ec050827702924d2c0ea8005262a15bc9de8285259a01a404d48c1814209dc93780588143231c01d805902924d2c0ea80a1272a01ac2ac809c8143231c01d805902924d2c0ea88c10f121e5c9de92cd0ade0b3c03480a0918301640a4934b118226dc9de48c1918e00ec02c814926960754002931521162304008806900ca4b348c594ab122e03dc48589d123f24ea42b580a505864a244f5851f26f2169c27c80cf0c5a0bc48f58035138127ae00293152116230403492cd00ca462c48a94aa9183231c01d805902924d2c0ea809d2116231c02c8005262a14642b5856527524de48fc88c113a24b3407b80630e6609948c5832d29f5231e0a4934b00b2001498a9119118e48844f5827705860b3c15b9289277a4b3417c80310f16017c4e0890901ee51dc8c5806524ee14642ac912b272949de4f5827702924d2c15b92cd000a4c54463922100be0b3c9de878b05864a2488c803105f2270448480f728ee462c0328265065a01640ea927592e202728fcc5250f6527ae02c8149269607544f593a90ad602924f5c00513d64c52463d11900b2001498a88c70ad647e2463d11900b2231c937c1492b264d2a463c1492696001498a827705860b3c15b9289277a4b343af878b23fa242407b94ab2316231c8fcc1192751231e02c856b23f23ca49ca4199839652520a4c199275205248c58005021a4c520a4c059118e15bc0a48005262a0194937803b013e53ac04e80bb04ee0b1c966819d039647ac25b928924420e7c1eb9137291610ca937c005262a))))) (q (q (q (ReplayFast.packedGroup 6 0x4ea405e92890ebe051c002905d005601641588629259a0154050880d0f664c544e989d1121603dca4c83632261051e1588059000a417428c8173272a14b40a393bc82e701c4318414780b20014a43905c817b0164002905d017a051c28c8631272a14b429394192779051e05e800520ba01641588629259a01540508147272a1e8c318941d02e647ac8fe93c3035a4ef40e0854b0aa2199c35693792752488401685e112da25dc07b88dd2a6e0fc404583d32696422c22545e185622ef41f6d403223107060b991eb23fa4f0c002905d00b20ac431492cd00aa051c9ca80bd0c6206b4acc93bc835b0124050800520ba15342ab956d26f24ed49a5802d038227a4ab04173817a051c9ca80590f460ac4a0e86430c62001482e8629259a01540508029035a4de40b993bd27de155c95993a9276a022c30688d913761c543504173800a41740148059056218a4966805501421e2c3ae81f7276a199c91081a102e507de0149591295a23b20d6c0bd028e4e5402c8631009a1dfc2a6854b04ba4ef49da888527860efca74934a828f02f402c82b10c524b34002905d07da4ef43b985e123d600a40a381ad03ee0efc1db93c30f96096c460864b26f21364a2594c9015a202c19348c1800a41740148055014225dc46e88c08f97001482e802901420ac4004804d0f964de20fbc3ed277a1dcc12e804503ed1f2eab8864a83ef446402c800520ba20244f541ad828e001482e85e123d600a41f693bd0ee601643cc82b10c524b343cb80bd046201540508f8d001609741d783bf076e4f0c0d69221026a06842ff808b11ae2354a08949b0c9633fc9bc93b50ac6537a0d6c021003204cc41787550f9611dc1a881f701f1051e002905d0bc247ac01483ed277a1dcc02c82b10c524b343cb80bd00aa02847c6934b035a06dc04589f111ae0cb4a2288df0032002c092813101f2097412d81f7072e123c0a348df80b20ac431492cd0f2e001482e80550bc247ac01480a1269606dc04588d52936142c32180f724b20f4c46b9411035a0fb49de8799017a065c0ef88df26f2192c9e195390ad21ad440593a9262a132c38d84b71ae9237e3b9948a8c97184c60445e187da4ef402c80bd000a41741588629259a0154050804923fa55b49e1934b035a04ac2f088d5292a192c04545e1825601641588629259a1e5c002905d00aa028407b949b24b2142c1e98643032e071c44493b487db001482e8059056218a496680550142178431983ed23d601248fe83bd278609743ad877f26f200b404588d7110a50449da89d703a620f45db43ed8c66178402c82b10c524b343cb800520ba015405080290116235c46a80f704ca0cb41f683bf282d0fb6002905d005250441f680bd056225c412e414788ee051c18881ed2231192e016802726f24464056944a8bc31784a4891ea8bc347f4a0b40bd800a4174158806d2442069c158806d00e24e54002905d29d64ef429681ad00b218a496680bd2752178405e800520ba0ac4038939529d64ef4296800700b218a49668055014209743ab877f0efa4de42ba93c3005a356404588d7107a52e22f0c00520ba14b43cb805501420ef41df91eb278600a43ad808b2a7e27548fc440b8ba2233c4b340bd80b20ac431492cd00e24e543cb800520ba0154050806d244253ac9de852d08162474132832d24b203d40f885e1017a000c01689f526f2191c2ae93b4817b175c002905d0a5a1e5c2698055045a02847c58f8f0116235c46a9411293647dc67f850b276a192c0b6855d11864de42c0875d017a55f22f0c059056218a49668071272a1e5c002905d00aa0284036922129d64ef4296840b123a099492c85d709a608b406b87ef1f1635dc2f0808b11ae2354a4d850b0c9605b4461858105c2043c46f45e1800a4174016802726f244643bf80be88170284002905d2a7e26040458cff005a009c9da937922321dfc2ae80be835b01641588629259a4884002905d00aa02849a5840b1aca028c0d683d72a6a04a448e8bb9276a54fc35a808b1ad600b42f093790aba4ea2a96c00520ba202440593a9023e4c52314c06f0c5153a6443889127864ed4315854b29bd17063bf85c0a81b0f9ca068652a90f149ca0cc8092751198e3b58662a7831c3c9eb43ed8eae1dfc3be83ed26f149be03983f72bad47f6024877d078a09728c5c9ad0c9d428602384f89e53152ca434be98ebe47f24f1c77f009a13fa45ed41d0cce5552397c02d01151cb615594e88cbf199c2a58a088b8b0af41df825c8b830134a6f405980b253ea2dfc65f0cb61b7a02cd4eb277a0284002905d00b2146429f852d0a8214e49d49395276a4de402385a7139227cc27c87570e721dec94486070c5a232c9e1802b23d648841d281a1024e052645e824280b3001482e85c1272a0524029805524424b3402c95492b090166002905d029201448c594eb277a0164944875f24de4f043c280a126961ecc4e9890b1382428417891eb0086541a0a4c14929d64ef402c92890ebe49bc9e087850142001482e817397d2022a0a4c00520ba052408e93a8829317049ca800520ba06f40d393b51e52488202cd26f0b824e54050800520ba01140a491eb02e6462c0288059011656440d081b7276a041c082922126964ea498a82bd11960c54396405982e6462c2e09395278253ac9de87850142) (ReplayFast.packedGroup 6 0x1f2c68651f98872130a1bdc37b099547ae1bf91318882132a88cc8b71a41422e1bf84caa0bb124c3984f8f8daa16d26c2c3871b093e2e3bb94de93530eac469c8d31351361624e86810d561ac46578cad0e0605bc42c85f72819240e24e870302de21640fa83e712aa240a6bbc6ab0e5135963bd84fa9ab31e941374c098e120d424f8c7cb13d7084c1038c9a93d31c2439141358bfe04d24ddc27d252925c6384872492bf23fc4d4495d87c607cc19b493d8d565204253870911621e84a1f490589160dfc2644581842a36121b9c48b06e6160246fc5fb0ced0f9613183e491b31c1c3558724918320dc41c8e06917b24e44ab47cb89160dfca7047318dea1cb63f388a68e2b1c2c9ee46638f4e54aa319c70502de140c48281f48bc311b419145a1934a18522c0c4a3099110ce281865687fb18e41f9c6d30e490f7e1c388f2867b1c1c19e43dd88fa1b9406483d5828a07ba1a8c6f10e490bce17981ee867b1a8c392431d8f3e09ba17bc93d13390bce4c888fa856b1e9c03e42b18efa0962154c5890dbd0a6650189910b3507e60f691c882a3128421a93cc828f012412b412d8ee60962094c07528710396250843b098d02f63b980ab807e096a050c55b2a4501660218162800b016415880bd025a0aa40b99395000a1e5c96682b505724c540fc831c800b0ff40a3833d0252016415882a902e64e54072812d017a028406b800520ba3e2c7c782992442054498a8111063a0ae4966954d0456134c46b88d5121603dca4d949924b252fc28582f705e60f7c1ee816d11c2230c2c080aa863b0ac4002905d067a48840a89315022244640568239017a016416882f580de23020a8c05905620aa40b99395025a02f40508ba305960544966934b11aa03dc051429987fa0cf4094805905620aa40b9939501ca04b405e80a101ae1fbc7c58f8f00da0fcc46b88d5121603dca4c824303f211f498a8ba3059651b4966934b22324964132839905ea0f540d641f980b20ac41548173272a0fcc46a80f7063a235c4859411053247ac095806d028e0cf411c812d017a0284002905d1f1a0d740889119015a010c07c81f906a24de433181c5030212a4168435180861dc42d0835087fb0a648f5833d05521dac3b493792b024f0a1f9c71502a3051c094812d017a0b2c0a8934a8533016405e812d07e64d2c1659315000a4174404829887e7051c19e82390252016415880e5025a02f4050800520ba0e7c0db808b11b2257c1f9812d00b2202c25c931487e7103c21983d30952202c168433d825a02f494482c10e2904a602c82b1055205cc9ca812d017a001482e8025005600b401480272af24a249bc91eb22324d2c11882af09b21984056833d259a4ed4094922107db01b49ec43518c4e537a18ec0e501420ac402c832d069e4b3415ec79704c90aa609687bd0179054607280a1000a4174a4a808a81cb01640968799017a0ac4002905d009e014c02a805729ba4884966939524ee0d3c15789f902e6154c2a69289283a237c9d48187015a0392096c059000a41749de83f3251204b4027805300aa015c91092cd272a1cb43d288bd269504b69de812d272a0aa48f5815100b21e8c15880710e6205cc050800520ba15242a889ba85534ef431983f3251204b49ca80590f460ac40388731017a001482e82bd262a0aa44ea953f063a009c1f6431d800a41743e5811122310aa69de80bd07e64a2415592cd0f1604b49ca80590f460ac4038873102e60284a4693790a9205462f093a8825b0fcc94493bd000a417428082a9004a00b4014802726f247ac88c877f025a054418e94df13c6074c2d38578863b0fcc94493bd025a05441de815e82a318b41fe412d87e64a243bf93bd017a0ac402c80051f1a4d2c44393c3078a18d412f831502be0b6403780ad0efe13641188023025a054412f831d062211dc1a880f2895301bc4ae42a987e64a249de80bd05524b34155863285534ef4002905d0a5a0fcc94484a911aa0aa407b80bd0142028c9a582bd2b090aa61f9928924420aa44b8934b017a0af438a49bba6f207dc9da4971856201b4002905d017a016420782d928da5482154c3f3251202f41548715a62a001408d905c89530284002905d01165614ac980bc87e74ef405e80a10562035c02c87ef000a41747c58f8f047200ac1f9939500ae14b44b8806f259a0b541ae87150952022a38ac75f0056235c46a890b01ee2704121913108fa0b7c38a44a9856201b4254922092e353ec0028239017a0ac402c80ad28da0b54460c34f01e50fce11c80bd0562016400287a300e25074a349119015a51b416d82d512ba0d3c46f83f301f21c3c0ff47cb856202b403880590f465074002905d0f96488433393b51182015496688df92ba0d3c0c780f891830284002953b20b91f2e02c82b102e60284002905d00a6022c2f081af275215449da47158f1601548989465070e126c0d6c33b1272238205ec059056206b40b98147000a417405e9289005618a49668055014217849d493ef0a9215449de9379276a07dc8f58715065a0d248989315122e0444a08890b2232010ca7b4715856206b4038800520ba03cc05695208bc30ac40388059000a4174089811f29aa44621f8c4b30e2222c20d6d39500b206b4a9693bc8533047c9d441c18e1222c20d6c059056218a496687970532)) (q (ReplayFast.packedGroup 6 0x3d5c2348475064e1b740f486d103d608c4a2580230b6e3d342ca8ad5018629922c6c1e903d62472019c03308d211d419394eb03d207ac2c682fb05fa3ad4118802305fa07ac0f482fb1d6a512c36886dd0b6e3aec23a846f28020d4c7578ad9065e1f445734ad99d7611d4234846f0da20d4c757832f114e2bc248ec25b04621cfc011458d88d211d419394eb0066163436886dd0b6e500448e4ad183d207ac5688ad500452a1654285930b1e3b12542cec90b2a3d9248ec47503d211bc0f581e706a65374542802315ae2a0c48e8ad0950b079c56c8ad5150a24760748eed0b2a3aba2c6c46908ea0c9ca7586dd03d21b440f584d92896008c56b8a490b1a24742da8ad10bba03147644be997d209e41478e9697d33c6c1418e92923b157c2b082d515521f663ec8291050a3c6a3eccf2f04f23d122c6c46908ea0c9c0f581e909b2008c3a0803329d61b7423786d109f616d448e8be90b1a3aeca0094710fb23aba5f4c29104f220247a2491d83d607a4a258f1b280207ac0f484d90046512c23794711dc61f6619794dc8b1b07ac0f484d900461d0427d858b0eca090448689dd0bde1f6445b8ada806711a423a832729d61b740f486d103d63b4c7a38033004608c43a087491e620be413c8aa9123a3dac5298f7529ee13ec2da858d122e242c5f488091f0553de1188ed308d211d419386dd0da253dc56885b50abe158416a54f7818a2922529d4370a9e153416a491d88d211d419382311e623b4c17c8a490dba1b4427085b7018a2b422c6c1eb03ce1e5c031891c806711a423a832729d63d1c76987ef03d6079c26c84db1ed63dd4019879700c6163479882f90ed609e4a4c8a531211163639f825b0b1a3e0c16394fa94a703dc48ed47729ed163613b8f4709b63dd4031879709b23dac0198e8908ea0784237851f0eba2474a20898113ae527c5de94bf0a161b942c685f70e02258c4cb85d101ae0cbc1a98a5301922b1248ec0630f2e07ac0f3891d295653de13295971ded53ae36e81e90da207ac119802309b21cfc2db94eb1da653dc798825b055a53ee0888ea6a9ef0be4a7d54eb8da21b7426c85b709b653ac17d876515aa53dc7628ec70072548476787890a3e0a4414d89c0aa431b4436e84d90b6e0bec56a94f71d8a163c4048ec8a9ef0beca7b54eb8e7e136c26c94eb05fa53ee56a94f7818a2932a75c1e91d8a3b1c75a876304b609dc15582ad055e3b0c7458ecf005a14e402b87890f66274c4ea94112a7e275c0458607033a06dc0ae8eb0a9d3018c28f88e6a9bb07a40f58ac51586008aa6ac2fb1d6952e601f8e8b295b07ac0f3810501e23aba424c6f9092221226c2c2291b0952561df8258a9231f743f08754a9171ddc3ba8636a90f1f2436f5471846a08cc1a9418b83160634011546989b213742d754198fbe1f6c3aa48439086211c3aa541789561c3c0c781fea7fb1d1439c8850a75312ac0c081faa72b1c3c0c181fca2bb1734228c8cf13610c26387818303fd0c161848451060936161108215186132061108a5698974d7c821852126f9281628d8533203127ae3e2858885331bac14c89f086b73fb4941828b24610d5e1ad846d06ad16062c089eb140925962fb896492bb1ffc25888b2927b1bd405c4731870e037c4814581940a1cc44ae93b50b0224f423c848d09124574207843b2752312c6408d8510721ca42f7820718be323c654823b070e33c44f84d859902103c1038d849ce320e441e8e70a2bb28144ae93b5127a16046258489190210a4690915c9897081c6254c81840e32028aec93d091a12244298a0509964ea446093fd06f24e5407a80e922b9503696c82b1246d24f64ae893d2807129c88c4d859b0a323a49ec95d0e6228142c09289094e5384a408709127a4de426393fd101a1c9c9d480d1272a03d439486f1118203a4ac688531f82043c83b53fd86f2081c63853f989460d529ecc43b09954f363d4826ea7871234a7053b5888a4b3249ec48d0dea22944b893b512794ef601e809ea76b123407253a9840e32ca9cad3f9195547f624688a6a233122422084c69a4701bc1364d218d62302268fc9490751346e386947e9a1b1de412d42f786760bdc2e84a0789060f7441f88ff140e27c2684c82b0c09338e24484c692bb25745024cd581d2240a181c8f312520c0a5d3c07304d92e463bc825892bb08341038b9091c3098c24e81e508c223844aa893912b92a461318336940b47f46868a05081e2a445d384cb070210c466a4a91940a103c8fe8d0d09960e0466a84292a52340424480e4940b1cc48fe8d0d1522348c5028ce3223133c69fe83a899c72e9c671848519e21104222843b1a0233546848387047620e41d48949140227c49bc8d1a99e3338c26583791866030c6788d1d01ea0384833937901a128163988ce31522348c24291fd1a1a22dc69094810ffe4de468d87d10dd64e5405c86f11a3e30cc41b80c9027e27c450281eea72b33c468e8805101a03d41b180e1229d4de62f786f301710cf6378833ca69711641d45315926223f40f752cd8702132a959c4a7098d49de2468a958fca51e2548d1fd24ee34846868a91152a25aa944c4a306f2132293bc221186547f610f8c3293e31f44375889c8b3715f42cd473193e247f439888b91a451cc68fe89f109261cc41148d20a4431284a3851fd93e2) (q (ReplayFast.packedGroup 6 0xd641aa8edb15913ac6019861328a62ab4540847508de5004318835315930aec5644bbf83ce2e1a564cec51d9e147c7634ab995922ae428f85351ee12b267b08f690a523d9a55cd5291ee52ab63bb80410ac22b22540d523010211d42348a81046208cc19087d915522ae417c940104663aec23794711d5e0cbc5564ab9948a08c40618eb49503184c0408a81007e2ae408a8eb49573184c540846908ea00fc1908ab929aa00f40408bbf05f23ac25dfcab908d211d43098a81007e0c8401e952d28a602040f394ad1d8a2efc04a85810a3e3b1c3188edb1d9b04247574bbf9d8a1b4436d80a50ad618e476681b50c1a2efaa6ac1e7199a081c62054ad85f252b255cc613150200fca9680810522535475a4a81aa46184c04081e903d6079c011873f1502026c1b78ab914b654d61038a8e9573294c234846f27e6488412e95d70fb12a06a298613013e079c5408a470bda2adca008ab9018a037c757552daa463b3c040940101fe3bd2a94c51d1efd548ea29880f0065548629285311ec1350e0628d428b1b00fc2c654dd83d207ac26c80410045514ea6e80812802514c0868eaea8a7514ca6e54fb8a363da29e2c47508de4f12a7bca3914ee081455154eb846200fc01154dd9d92535608a8080a973079c5418a49040a2862a56c1ed1881514e08c80809df3500477c54339c0a19e2a15c1e900920ef40e9815a9dab157476a53c586aa24727c2c46908de13227b6c9cb04c93d267a4852b0a423d9a7a4cf610a6e3dc276bc5190c623ccc2a085390a5a3b5a799ce9f0a3e3a72786cf0d0a7214fc7b24f0d9d4214c474e4edf8c5621fc7554edb88ea11bc0f581e701f250cc1e848cb80a2014c77988cb1dbd3b5e7b388ed1ec13b5631584f69d671d2c3f646138c265004040810502223aba309c0810c263a2a6cec0570a15337e1e2816295cf09fc78f40819d7e50040404ad78eba1d7c7a6804d1e3d2b463bb855d1593169427d4a859552030c5224a5383d207acaf8408181fa3ba2019c03301023afc5298f4d00822a12529c0811d7e3d5c0198a5305fe3c7c01f8a8494a71b4436e84e10b6e020475f8f570b2a00cc2348475064e294c542c10f1d31294e630803d03da3c02040c0811da603fc4ef49f983ce16024efd4011ded250607d8ef691db154431847d7a8023b72309d40101fe3a32040c46908ea0c9c01980810fae045401286dd08d21b442398e8b008200fc01e85b71d8a2b4475a8eb111da3b3c3cc861310122a144a0856f2a72024c1678bc91d860f1c2158d9a92833ac476286d10db63b3431c860d1b75184e7588eb51d8a11a436884730db63b5c1e7863f0c2523b63b1829113822444485944113a6514c4768ec91d9a15ac3188ec70a3e1e243d947d7822252b23c6d4011de9197e0f581e7069e03e2309c613074a3672157c90b1281020623a846f010250041ac41b783d2079c0ce81b703423c8478783f70321020604089df03d6079c07f82af01f23a32157c1110103277c2348475064e00cc1578a5315a21b4436b86dd0db64f140128eb51d161d941479499121203dc56b80811d760154ab140818f823ad43b28025051e526448689dd0fae242c4e98909010208ac006800f0cbe3b3c3cf82b9284a1e347628a8509a227e445f88230f761d524fcc78f1d8e4fbc573478d9d863ad4115800d001e11a4239804b0ee23ac41e38755073e208c56488bf0f1a218476d465f8f0a1ecc28c85390a5a15047628ec71d9a012c32f8a0913f23ac4759864307a62bc602981a12c012b5e2348475064e07ac0f38ad71a79277e2348475064e00cc1578a5315a2277c0f3891d1d5e0ccc62b820719bd277e36886dd006601042db846908ea0c9c1578a5315a207ac0f389df15e2090448689dd0e6a03fc0778eec95e301040f581e71e4616546c8833301de3b8a4efc04104ee277c79185951b220cc45788f1a93bf09dc020829104f23b542ca8f6913be3cf276ac3671b21294e56886dd0da23b547998f491e1a3aa402085b71eda16546a1829104f2294a786cf491daa1b74368828f18823e14786804b0b6e3db42ca8d429f0b07b476a4f498eca3b5413b8241122251047a480411d521b7436b86d10db607ac0f3810501f23be27a4ced5004a1b7436885b71eda165463084ed02223aa401e80931e1a04fc5e442af806611a423a83270dba07a436881eb289601242db82af1eda3b54786859505fa07b46304a539e923e144efc79f04e10abe36886dd03d607a4a2585b7006600fc2348475064e0abca5c81eb03ce0bf44ef85951b222bc407c8a5295e31b5c237942b04e10abe024803f03d607a4a258025049a52e415789df82223a72157c2fd0b2a1d8c39a8d9118c2366c4ef83312882527c27681451dfe3a3c15785391e112b9e0828eae806700cc56cc6d708de22ca56bc33301f23aba568cad129aa3b4a568c2f905fa3cc2529ca5306660cbc7a44a538dba1b5c36886db1dce0cc477c491d83d6079c07c403388d211d419386dd03d21b440f581e700663d5c75f891d1e3e0bfc56885b50b6e136401182330e922a0c79c8ad904ee294c1208f4f12121e5c03180f704ca0cb407c8ad701d23ba256cc2331e722aa413f88091ea92b4678f82ff03d207ac56885930b2a3d447a684d9004608cc3a08f3909f615842af8e9905aa09f4554491d9d7e) (ReplayFast.packedGroup 6 0x2e8c0818ef6873b00cc03d805902921a042bb8f751ed60d14798876b0072146423486d111ae2354a08949b2b76275c9278f890c0e3e343b7839c875b040c77b806d280101660a48f6b068a3cc401c80330a320d247bd85510aa63e047c18297075a54ec1d88f0b068a3cc41a48f7b0066154c7c1829702923dac3b580390a3207a446b94111216275ca4f82431382181c1cb8059018e3b4a1d8c3451e620d247bd80330aa63e0c14b85511f0205247b5851903ee0eb6027805113bd0d161a2803f1d4e01140878ed2873b209c453884a868b0d247bd8033068a3e0c0f588150bda0334309434586923dec01983451d4e15ac7c083c100660d247bd83451d4e15ac7c084cd05810d160a48f6b0eba1eb411880330a320d247bd81e903d600b41a28f7509b61544a5680231f023b34027807503ee3c5c78581af0116235ca0889d72b76181c66f8f88868b05247b5802d00f61eb401985190a0215dc1ce82771d9a0a7414f8f571eba50ac78583451f0e0eb47c4864b12da526c9388e8b1ded0eb63be85c4868b05247b593c90f4a0d14039826f075a3c5c1e98005024e0684aa9439d8f1205247b5875d021e015c0a48f6b005a00cc28c81eb03ce3b4c1ce8ef7019a50042c5806f293e03d47a3896d065a54a21ceced303d60414a91414986923deca9b83491ef600cc2a48f750ac23a9c02b855f1f061e242ae8f810a3207a436b86d10db607ac0a48f31289601343bf839d1e161da4766829d053e01bc0398f571eba3bdc78b86770b8a191c1d88f890c76183c5b5476986923dec01985611d4e15747c0839d1e1606e40a48f310efe01340f581e92896009c2a48f7500ae157c7c187890a32079c04588d501ee526c6ce8cff110a190c78b8f8900da01cc77b8f47295649647ab83d30b8a077c0ca439d82923cc402683491ef600cc2ae8f810abe3e0c0f488851f1218d466f414986923dec01985611d4e009c0a48f0b00960d247bd80330ac23a9c013855f1f0615747c0839d078322147c4439d82923c2c1a48f7b0066157c7c1855d1f0207a431a816307820b064488f5c82930d247bd80330ac23a9c2af8f83052e1d7c2a48f7500ae1e242ae8f810a323a240f0959111aa2214448887929363e247ae8f8d1b3a33fc321839d13563d1a019c3491ef600cc0038f6d1ed627e4a758f472a923bdc038806500da3dd47538f170a5a14ac7c18f812b061dc433095411da6537c7858f890582009c303812703423cc413e8769074a0522160c6612b0611d423482c12a5a04ea160c47508d211cc16082c5064e0f2c91e55499eda3dac1a48f7b29aa03f47695537a9aa3b4aa75c9f91eda3dac01983491ef601bc03b80691dee3dd4753852d1f06560ca75552981ee09927b6c1e70b020d247bd8f6d1d4e14e42908f831eea205401980711dee04147ab4f6d8066001c1a48f7b08ea11a4032806900d6019c77b8f750a3e14747c18f811eda0b1c20695292a5b20541935529aa5204247ab4f6d9e2e07cc7a3847508d211bc23981eb03ce3cc407e8ed3136e032c7ae8405064609ec1eb82cd19a100ce0198ed3280203f477b4ed58ef63b52019c0331f060d247bd81e729aa3dac7b6803b1d4e14e42c04f6d80663e0c1a48f7b2a5a3dd43188f870f0a136ca6a8f6b0eba07a40f58a53019652b401183d105e23d1c1188ef71e62016c19a803904fe3db2a96c0331f06079ca968580a9ab011ca6a552d86923dec296851f1d4e3dac01d94d58b4e53424a0c47508d207ac06680d1008a0c8a019c3491ef6079ca1d80331eea3a9ca6a83491ef600cc7538ed328022502a75c0fb1da55356ac18f6b0a421602019d4d513ce205401954d588ea11a40f582c7059a0204191803b01950d261a4810b1ded52b60f481eb046601dc01153f7807603321a4d4ad06913db67b6949886935354798940100ca3a9c0378f4704fa54b47ab81e727ee0d2407a53f79eea1e5c031940100ca3a9c29381e71f0e16ec9fb80f4a95b52b476985d72a5a3d5ca7581eb03ce01c41ba80eeaa5b5354a568ed30bae11d4234835d064653ae36e86d103d6034406580470b5d5356a568ed30bae1b740f486d103d60114a6a94ad1da653ac77b9529021a3d5aa94c04503d655aaa75d4ad1da601140f594eb2a4755ac7ab54eb80ca047c75354d5a89616bca6854ada95a044c7534e8b86863a2aa56c1011d8e3bdaa38c1e903d653aaa29c6b50d5654aa7c2ca53286d3b367a3828b1f052476038891c9d63001c07c4eaf8eb20a2c3d94e8b83d6079c7584a8183d6079c7578a811d160d0c758c06f01f13a2e540881310223abc75886d10dae1c9c0f3872b1b0a3b3408b8ec71d153b360f581e71d923de47a08ea100ca073c0778f0706ea07b42c68c5304fe01e2763c06528013ac608e810f1d912a067578eb108ea11bc040806f06aa2a02757ceaf1026184a762caad00d602940ea8ab89d5f3abc76480fd1de13abe08581171d5d3aee77a85251ddd139e03b84e69d6b3ad475d80fb02023a8275dce8b020e3b2275ace8d1d5e044c7784eb1900e184a564c5951b212a060f380f48c2702043098ebf021e03f474c80651dd1184e08d811502123a2c0328eae8103514c309808100662ab4540809903ce3e145c340818102045404081e70b022b2448e8ecc959300cc3099453155a2a0423a846f1d62)))) (q (q (ReplayFast.packedGroup 6 0x1c08f81072861068e160861307ea00cc0f5811f0196068ca0581e087eb534430942c1816e136c309807b006607ac012802d005600a4a5683410eee16b433584ff01a6152c18f8f2d05823bea1a0cf231e0a1de41a2831f04be0ef416c40b78c26046c05b8f4e83c3162c2d485ad1ea2523c7a641a3814200cc178831f13823c7a05bc057006607ac1fa80a1006607ac05b80cd0322032c2c585ad1ea20bc418f8f4d291e3c7c4bb8341138102de3c48e87016e02840f08047008a2b5c7a68f1f0346034417889c112122444a4d9441297e142ca4f857d0e021774ace41a3808e3d343c480a1006616a47a881a329190d260f583490199130e4e0949d297d11ce2d485ad1ec90fd6012802d00563d3478f85ad063e034a1d8cf550a723d320a4c3351dd10286019814904ee0d0c05083b107ea3d5414b8f1e87eb0a741478f2e81430d0c05082770c263a64752834505223a4a1d8c613068b01141a2434388de1b5c40188b2862f2fa479c8f1f04fa3a620a4c14900650b0631a88851e690526050831710220b04745814885830d0c7528e9705123a6a0a4c813029209dc02c804501423ad20a4c3170142052474d82c110223a920a4c317029220442394149814220440a443179026028418b881107610f06065800729990c5e13b86d70da21de402c8317008a09643938a8108821da21d8c3b11d160f04750810b1d190f061e0810b00f20a5c7bc43b187ea0ec475243c19dea0a5c771434386860f02239cf5b052e3c820a4c29f02910fd61fa8f4504fa3cba1fac28b052e3c6a1e0cf5b05163cea1d8ce9704fe3a4a1a1c29f050e3d12160c295053e3a4a0a4cea505263cba050c27708d211bc23981e701420b044d584c3076216040a4806910220f044ba83c707ea1ea405283430396102467e87b11dea07cc78a43f584ee0b040a480690762079c2c0881107ea279c3d887168b1b277c7bc43c1846601a4a6e9429157105262618277058226ac050814910221f621d8c4c304ee0b044d580a10dae1b441d881490fb215b42b787230b1a09ec03c8769011e50041e0458d8da21b5c3918f410ed2023ca00810b1dcd0ec62c683b0868707ac0f3834301dd163623784690142131a1d8c069046607a40f581e7170e0ec404a8022898702840f581e709864f4477544c381420b040f580fd1d8600ec18d80ca85830284160806509863d2c0848eea89870b040348065000e130c309810b021206447a844c39dce0a0477443458ef20c7c12d42c1810200ec13b858d08de028423484c303d207ac46a802304660d1404f856f0581235623780a108d2130c1d845c58b8a082410b8a768b8b296c1058b328763079c1d843ad951e290c1118aa2858307a436b86d103d6079c2b687230582171401183ad15451f66797827b1e8905260a4829505123c6a0a4cf2104fe3cea050c2770dae1b6c0f388d503aa072457380a10466143ca6e867902921f645048ab90b011f6611981e903d6079c04a8a530046575c21d83b1875a2a3c10f8a42875b081c1098a5a8583079c6c241918b5253420a4c47508de079c3cf82711006204430994cd06b1028646a81c903aa09dc36b86db029206443b6855b286602820c8cae70292136ca3888d503aa09dc0f382c1075a06441d8855513ce50042c085350e2f3b3c07e8ef4876351c416081e90dae1b440f581e70e460ec42c080950046171438b87d88b8b079c2a4ca73040e2a7a1d8c52f0a6a3de21d6cae704ee01041cec54f013d0b061d88f2c8323064479e414995ce500457388d504ee05241608095102207ac1ce80808583027c01d88110101052657388d5039207540e7819d04ee0eb428c80950a922ab40a480590b1a02020a4c6dd0dae1b4436d81491e1e3b8c79795091df63cb478d812703e6191c3c589f482931b6c36886390dae19dc2e283b102923d147888f3f1dfe1e240938dce8293079c160814904fe064478a860d03e6191c698454983d207ac2b8944b0a910eb646a81c90dae1b6c0ea867715ce07a40f581e716d6160455c8aad2896024416083b10a460eb2573c8d503ce023c2c0827711aa0754047806500d201ac5738007039e1b4436d8ec5157215247c584cd0c752dae0f38f451e7e3d0c294858095cf1db44018e0508de1b5c45a458d863e16324efd4fb1ee526ae01f805891ab09dc0f380a50da21b5ca87872a8fb30eb403c476983ce1caa2a4c549075a042c2e2cef504fe3b9a2a4c0790783042c77143b19efe09fc7a143ad9e8209fc7bc439da9a20d263f480ca868b1f647aa8ae71e710b067b9827f1e490646791827f1ed10526784827f1df5016618b8d0c806700cc1a48f7b00b23a9c2aa8f750ada3e0c3c4856b1f0214640f481e7029225b4a4d8cff10f23c5c7c6889100ce3d741fd81c90321052601983491ef60164753856d1f0615ac7c081491ed60d14798876b007214640f489d712f6181c785803d02ba073c160405980b23dd402b81491ed60d147988039006614641a48f7b03ce0e747c085691f060a5c1d6808b132600cc1a485f11ef50eb61a28f3100660d247bd839d1f0215a47c1829702923dac3b580390a3211a436888d72822242c4eb82430c0e0e5c41e8f89114e214a1cec0591eea015c03d81491ed60d147988039006614643408577075a3c5c0d7839d011609f41478f471eae) (q (ReplayFast.packedGroup 6 0x31c18347fd92d224c23fcc7f90ffa1d52319c49d0c6518d62d686348b7b1bec2de48d58f163aba1edc52507b50e8e29883a2919714948f94897807223aa44ac03712f50fbe09883ee904b016ca3b47eb912a20923ecc895137d1f5e01c9542857b018c15e47ab8efa52523c6c48d25651e1e29b95ba8f0b12144f847698cd2518a399c04b1e511c8e26d951a8e2f1294a1e46dda69a21b443d8879268104ee026813a8d931234a3a40bd858e02f232fc5672aad192e026923c8c6b1c4406a83f127ba1e8443445bd8b4a1674a5788a68b5b1294184458da6960c022a5c70b0d621c92275c9f30cd60c82261c7092a2d11ce37985ef0e4111762c084b308a5116e2be86e50d9111560c084ab0809114e9eb858087eb11c4232824706450fae03794ee87d31faca3c43b189621ffc45742bf896607ea06cc06901b1016601f82bf00b10d261f5845707d10d0e13a81fe863f225444b88be8583117422d896683d311542298966836f1c042fb915d0ca10646033812b0386065a03bd18110fe45ea028c007286d013e48a8264805300a41a180511d423a64027810d1d190146019804f08ea11bc028880506b10146019880f032208cc03b80290686013c74680511d463a6430980a100663a940db8ea906661e140f48e9f09b652b416080431d3a3a3c29a950c83d307a40f585010a5217245748ddd0046011c2bb419180520d0c0278e8d00a23a8c05080331d2e016c0c88e9f063e3a9429489ef100a3aa218fc80f0065064674b86131d320b044028e9d1d5206444078ea483231d7429a88e680ef184c01980070321013e309803300ee001c0c88029068601dc0388e9f00a23a8c0368e9100de3a5c3cb86d70db619dc0278e9901423a84291911d1c5e271475489831d5a13ac3d0925907a650fc4408eaa84cf111416841e1888a28d2060c0c11ee23dbc2978f60818303047b385231ec9030628e851b1eed0146060805100d615641d88f848293027404f81d505a5030602884db005202840198613029214642a885570a963a847528e9d0eba0784a568025008601147478e9301823aac3ba826713a653143d98ea90f0e1f0ca5a88271d59099ea08890b291e0d042c5863483c3152c74e85571d4a3a6428c8e970f1639aca468e8d13a201c407b81e10f462474a0e832d0cce099402f8e9083c301c49e2414993f200a430980330cd63a6402881491d4a3c340c8800711da3b6c0848e8c8293184c1a480b7800e244a028c0290066079c18f8051016e184c3358f330b0102de028831f0066079c05b8149010219ac2c095211ede147c7b24149816e014418f806503c205247b7810d1ddd052618f8051016e01940f381491de214942c0414981420c7c02880b703c201a4033804f076200cc0f583f50c26043433580cb019a099c7b282f10b1601e43ae814887eb134c05080330a3e14947b28f411e261ddca51866b045a52ac3168ec9122e54bc78341e188de01a423a806506a6079c7a78f511dd214942de8ddd01ba347205bc3b103c10146028802900663a941d880b700a23dcc0148ea51eaa0c7c05080331ef211cc03283f5021a3aea239c1e7010219ac2c6858087eb01a40328f450e663bd21d8c007007602020a4c0390291030632583a501810c7e28c8051005200cc18f83430c263a6474f8ea51d2e018c1d894d5100a3a74a418ea8876300a41a180511d4a184c01985750eee011c2d68edf09fd0d0e01983430c250c7e019831f00d202041a1c03b06910c7e28c80510052028401986131d3e3a943c4831f29aa16a41a48e9d01a20114a4682f11d26274c4858340863f3a9474f878904661464050803303d207ac2ba8ea109b21ddc02385ad004613fc069804f00de18b4178831f1d1a3a3c74985bd006a130a1a0c0390ed652620f0c1e10c25099e0f5831f019507de03794cc8347005ca614149a93e502ca4c40b78322184a03bc08103ce5332014c02900a30d0c019402980f600cc30980290a3219ac1d880510a5a14e47868f6103c2001c76b8edb07e9014601486130066146433583b11ed214cc7bc8191000e0142014c02902363d52028c1050f1900a6309807b014200cc0f580b709b6068c0288025005a00ac01494ad08e60d0406982c1063e099a028c1a30c2601440fb81490c2602dc0d1805103ee136c03b94ad008e197a03bc613016e068c02881f7006607a40f5865f28960b0403c8f7d1ea23d043af80768cbf50047a683f5820a3bb2160c777139107de0198473000e5342028c1a3016e184c0198051000e01c40c8872280a3068c0288149829206dca008716836f20140194149806620147a8405180a21d740d180b70c2601ec050847508de0d540db8f391ea23d6402a81e10086011478082d503ee3d4c2a88edb0292352a0f0c191006506dea0081051dce078403bc05511cd01460d180b709b6184c03b94ad008606dc08280510fad06de03b940102063ba2028c05109b652b402287ab00ee1d74050810503c20fd43c289d313aa5304485953f0c1a06dc04594010581014626d94ad008a010c03b865f0dba0144391cf510e2f04147784051814200cc2d488ed01a20bc438b8051020a07dc7a947179dc652a477946dd9e02041476e463585e203421fad4c503c10b0602888cb1de1078636e86d70da21b6c77c41b7836e050412141a38346) (ReplayFast.packedGroup 6 0x3ca2a0fc1c903fd502e004800701e127169f389c50dbd501ea7988b0a803068c00e80eea7eb322410f8dfea7c342ac7cd828b21914f4691f888b248104c60988394a78b332c10f8e66849b110c126809305a10e56416839491c70e1c23f81e305be126c19d81ad126a24dc36088e3125625540f78301073e0f9a1eac47f07a94d3611d8d7487ab1ba41ea437b888a0dea9a5c26d137e01cc0eb52b383c6079461e5295a52a087c1098c3ca52b32941038d1699c733e41038c7a99bf10fc671439b8e1e337a0a1c1e302860e6c0f74f7d827a3df279ec2b1172254543258147828e3cf2938c8371c3948f61588b91114547e6805900d0a52401a8f9c5f709c618525f4c6d517d1457616f847d118945262b580baa23b120444e4fff888a132a7fac6b3278d3f7e12583249f83006c00a80ee880b11641c28405066d3e3e00c801301e53e3624d8dda9f1310541f346c386760bdc49a86c311893e1e2fe88689f0b20f474143df89360f7a7acc7e71eb2228a7b7cf851ede37fa7c2c427082e38aa7c1c38707513e062aa809c87d3124c1f44f7d8282330a7bdc23104660b4a7bcc57d0bba17427aec1451eb93dde25293f49eeb1f944504d1f8ffe0d52230cd1f08c107de23381f69ee712848fc4835906a20ec39b4f71828a20f41d54f6f883a37e21cdc39f07365184180414388fa050a753c94908c123d613080d706a50d361a68ea691930e041ccc4390995050e47a88fb11e624bc22c8399060104e609c814311913db619180450ee609727b5c773064933f62f68cfc9e3708ec78d4f65807a056a7b0c739109935669e68d591169108e3b7884c883310646fc84231c55106620984191bfd3d76a0383aa9eb7002c009809a9eb30c9c1918f57808a23ba7aac5550ced3d4e00d800d01993d3e26f84d90c6d3d2e251837928293d1e2488a949e8b436444590da86b345cc87d80fb208107de1ac81f706a93d0e0088007019d3d0600e800f01953a861268ea09e7b1bdc2db86d90c7d34c66988f3c9e7f122421a84c69dbb3b7434f86991cdd3b7660e8695181534c66988edc9e7b34c47154f3b8ee61dbc1e64f339e6636b279cc74b0e8621a279ac4ef28413cce1b58d7486970d2ca814f3186b20d4c3d295d69e5f1bdca244f2d8e2212cc7354f29800e03ca089c4a7288d0406080811301f6041c8624ec581ae3b124e0c9c10139101613084049e3f0f2c78f882910953c7e1e3877d079539b62ee85e31cd90c1e24283072a16227248ac38d12292a065408f1f1bb53c9606387d106093c8e16f8f0e9e4300f40ae4f1f86d20d8c6d64ead82aa3ab278dc0c31e2f0b7c1804f1580ca026a789c5d10d8a194a788c86912e93c3e24287852a16239a786c8590bee1a140b786529e1712949f94f09852a4a52783c7750ede205a782cff51fbe0a547ff47dd8fee1f72780c6cb0c713b36772803b1d9926ee780924113764032780cf0105160a5c91249c9939235d41b38dda9e033f8413f8ff29db7123c1298eda9dff003c010815c9df71c3c0c682029df3147c81a4ef7871a10124e0c06713813bd61b382631fe53bce809889b201d3bc60ff806d27ad044e7d9906502264522080cfb31f3604048044eef90960f22776c263083e4a2a775c03b013924ee032893b01353b9e032809f1277002407748d191a224ea1dac3b508ed3b8e7e0889b1f7d2e8e1c687a98302115420487a917453b7e03381969dbb10846004edb80760c8276bcd59279a22ba6eec7111bb93b4e03495d69d9f431c80580fb22953b3600880cc9d930b6c169806929dd3b160b3820293db1c4425989ec9d871c4406a83f103fe4f5c3f7885502ce035c9f04ebb8306076a3eec7dd29f13ad60ac83cc9d5f4f9c0b24ead849a0f32400c4b110020d54755c7a912e90c76945831d25ad3aa623683289d4f1fdc4d54ea182aa0f1a74fc6cd0ced053e032806d03b1052e0e681fe8007053c001814a9d370dd417284b10ffe0ec455687a927f53a5e2ca93189d271b2c7c74e918fd2534a195c17f06553a3e032809e9d1b21541f84e8b8bbe140c2e64e8983be076c033809e96d702243d882a681db03b45b54ba388aa06045d182709d0f094ca694e6ba7ae02b44634255891e1f8c12a83289c5f1c449ee4ddd88ee373e9eb80b3118d352e42583cc9a6310bc20e8bf49a3b1bdc2d7426b8f7a0ddc1354cfd89de16ca48ec6eb0fa2247266fc18b03fd2fa62c288c6974701bc15f49ed93da01bc2f34a9f84c61064945447588e2119c23a8a9e96d703ac0114ae783fe4fa40cb438f871e20ba4b4c6eb0dde32ea2cdc36305be121437587d1018e239c49889690b36396a4b3c86512cd2b5e48f8007008250742bc4ab986de0db46a34aad86aa294c1ac4a9fa7e2507c23b4a8186d20db46cb450f80de143a529c06f2bad28263ff80d493f30e3c23b49f58e7a1ce443448eb91d60f3a4f8c9dd121927be12a8324918f07fc9eb806d01e50ebe24783af118d277e00c819693930dbc1b48d52938b20ac3aa49c180ca0afa48fc57b123e15c24dfc06904d916be27785ae935702cc1774983875e11da4bdc7ef12eb1c4425988b492cf21843aa426b84d6026416c491d818e166e2ee859a91cf1f444734915895611da1fac37d048e0fd41e349118db216ba476c3770ff22062278c4f10f0123ae238832891cf))) (q (ReplayFast.packedGroup 6 0xb6c855833b0f4a01a444590c70e3a160413a8452867701a4254834f01ea1c5493a42db909e430c130833b05b6222c863871d0b020e2c259959e8717431c05d907d00c61e2c7608ebd02ce06640e58041014a430413b948d10e6182216dc06700ca0b6c1c5433b909e430c75f851f0a52430486389f300821c7438f814909f2004430f912f0dbd0af62f780d11012201440685f1057a046c86490ab21960cec29685390a82430c86090c70f4618c4a9586a3000e13e219dcebf0fde0cec86187a30c6254ac008912f19fe0e2e44590c686770a2c3c5805511aa274407b94652936274c3ac804f045a175c26991f7297a49bc380849b13b61d640708bc705be0cec17b89390d8a15f42bf87d310ba226c1c5885b0fd52f1e6a08c5f043e08646d28445178d33fe38f85be976b1dec9ea42bd8bde034440685f12aba0af408d90c28687222c87842bd8be217bc406880510120344aae8343176a1e24296811b21961d643d989d113aa526ca9f926f19fe0af48634cff9b3a190c02b958f19fe5644868908f20fa0fe4039944c857b1e9438e858102060af4832526f911a42fa5dac11b21910d0e3d282770c520d0c838810521910d0e13b8297053a0a7c85f909921861eac937852d219e221486382db8e3a07f42c042ab901a17bc0688f9b101217c438581091f222ed4155879905b60b5415ec4a900de0fdc1a142ab84ee03447d38f9b02123e440b98fa10f1212f44f98f9f0a3e52344e880f729360af47cc84a9069e0aac38a84cb17ee0864a8642bd84ee1c2c13082bd24b252f416c832d06c60f4c3218da5094a56742228d3f93be231a5dac5ef01a217c44068f9b02123e440b98fa1097a20147d488091f4e1d643148f99050a018c5da82fb06c63e5c02789f30a3e3e7a5dac70b1882350469f82190a5212942658bb502963e92ad0c15d2232058a3ccc7990f4a0b52027c78b009d567e0ff8580ab3b1c2c25281fea9431daca504f57877e3d5a338c6710cc5183e3078d5c927f018c1989563127e0dc2acdc0650139566618a813aaabf557c32c54bd8f2e52f2acbd3250a3a4c62ac9c78f117d561699393170a6e4062abec503206d55e680b860b204555de3788636a497492c28e924caaeb401428e9006aae3405c28e90189fef3fe428e8ff6aadf226c7f7556daaa6279aa50d4a109d955ae0348270aacb413444d9050873712941cd53d58de21a8c9ea5561895e1c4431781ff02f203b2aa4c79d2a553c36aa485390a5a4b6a12cc25704b2001c39c95d69cdb1c0c78645e58bca39b2135c43d04d5525624e94949d5b110c75649698dc625a22a5c6f10a954c1e01580788b1b11f42c642118422290c10e8a168423082c1088a10a58740ac298904a96df1a448a0917f0662452a348d2c3260e4a4a343c6870d222dbaaabd00904fa4a42536ca6d106e29f227fc77b09fd5556080810501fe04347d14119823e04647c855538022001c0654ecf9d9e54bea978fbb022241baaa6c4030ce90bb617687ccaa934b8429092ee91d723ac27c554399c2545e8159517209554ee03a81fcaa6f4034802851f200d540ea81863eaa5f03fc0828fa4aa5b1b64367863aaa5311ac23183c8825f04bc0ae4ffb84f20a3c7fd552184625482743c48f06463a1c19355238a724d7248ac1e7122927c64f887d499c333849b385212709548611a8322aa37338481595178a3e40da670c52d0a724d42666cce106de3332a86d50d18ba0da462b550d86da0d8c637550b93e613dc7f3877b0799524e3b894de91d70134475544ba896524c08b81211f353ace39e8eb2aa1354247fe82791fd15426147828324593fd622181591fe9540e4f983cc9a4f03146144ce999d234e43e88d26aa031d043a787eca99f11aca674eb180123ac2a7dc975096614340ff4e979d2e4cdaa7cd37b273214b482054eb9126258aa6ec77709ed53562358463079d50b601e83cea4a7031c0618c34930700fc74743b7876e260a917c38d28593fae4fa894e877b07641de81dc97732ee420e8bba9e0b070c0ff4293852648bc7f5827f052e3c12917c293053e0a247824feb9fc60a2c91342939fd648bc13d82931e0948be950827d203d3fae929922f050e3faaa62d4c529aa09fc14b8ffca9ab3fa4145922ca98b49ec825827d257d23ae2478047009623aaa61c7450c0952fe3b98e049def01b40378ef6999b0db466654a986c637626c7d4a91b1e0d9c1b18d3e9b1f363c1b58d48a5870ccc19792c2a60f0cd498354b58e8a1ce44254eef846208dc77754afa95e0da41b78ccea95f33bc1b38cd29ddf1d4c3a08eeea95b431c17f923e99c3334c1b58ce0a9570a1415e43e589360f928d9d201201606848d954a986da0da41b78d3c93bf00444ef42998fa2121414c54a38ea21d1c434549d8026001c0b154958e0605bc0fa54838ea21cfc428433986be0ce2a3bc1e728e2080a19cc2df067151d609d8b912a2a16caa00c23b24a9337e2538cdea4e3209c4268739287d3e169388f851c4549c641c9270a2b7456c44795009f833f04a008754a8e304c423b4419883235ac6af84111ae9518e1c382df035951867c7839487ff0fec224413187fe04c2a25d4931f4604548045441a882045c08e8f9ca883435c087901aa86729cc10f8b2ea86329dc10f8b32a85720fc0a28fd2a85300eca694f298012) (q (ReplayFast.packedGroup 6 0x13743a884d909be007434d902b206e27844078809209a413c3c787c113c60e5c267884b0c0e1bdca1085b7078a032c7f482f100725282267c4d9205641343b1858b099e1f5cab2905114162de43e9883327fd278e39f8751109a1f5cab2905116f220f458449e189b61364a8b48d596f2138c5ae46878d0e2df43418b72912b136446a88950a5614743978529205a205480285ef09b2003c08481151f6a534c7cf49dba04e24e629a9038912b2354397889509b613642a0853726a6205408d92da912b136c26c88d50e5e409c29a9039102a401c25e880929021a2c34a889491ab217443888d509b6136449c8ce1102a046c976493989b2003c00e852112721bcc066810f21c924e626e84df0dbe1c2c290801709b20074078810322c5235626d84d92a36412c438800f003a20542f7900b022a225e0668fa4912b2c9c19e8b2a90e3136c26c8871205640dc28d904090e3136c26c88710a4e14cc9a8487189b613649ae852126f5217626d84d91e923a8a42dc7470ea2060c788484f8de651a23f9c063066221c4ab1472f8e5e136c26c87f2904b14e477c47f38fe6409c29190288fe714bc28e90348e5f14dc397461186ea18423f5c4af03fd1f5e37b8f4e8f4b20dc5a9476189b2137cabb47598e124f9a397c4db09b214f4295934e8347068c07946c5866a2ba2001c1ed0366000a31dd30b0c9a4802305c06912c118264f0878f06621fca11fc76513b6242c3ea823f11320e5c42645c78bf63c0446f45c5a0963fa4148900a8b871c2c39244cd823604247dd43ad9e1a54da1c5c6391aca18ea1a1c5c507590cfe37a80ba86770bec1469498865f0124aa8431f99a2037c6b342f390da001216dc5390e5d0af635595268557361494a429b8cce04a213ac7610c16163c27241718b8217ac4f141498f2e09e441289cb068102ee24688a4804b17bc406880901a2009486480bb021241c205dc809004a17bc06885f1057a3e9c42790f3101a4324402910f0bae019419d838b21ce1d8c05d910502920bec85289830586223c86d41498a3a034485b806521920524852803904f20bcc6a0889712120b4c303860d2256446c84290950012073ca444149a192260c16190db0972132c6d240bba16e018c3cb85f10bde01941c590e72192443c25e82750b0207c405d8da50292132c16189828177019405d908505f60dac1b190a504ca00fc4c182c31236066486d952502e2425213ad0c9097a019405d9085216e1e5c13a82fb214a00fc4c182c3013a066413b90db09961ac484a833f0a06395c2718e4e84eb432425e80650176421485b80630f2e052401f89830586066413b90db0996425419f85031b51052685b8065219242940a48279001244ec1a04025857a17bc06885f104ea009414d81091f2205cc7d0851f0a523e7c7d28ed510fe3eb214dc5f10b02009415e82aa80bb0a14031804e804b17bc06882bd04ea2024402880d0be2213c02e82db1d8e01941c58025053643d485c90e900c60a143ae804f065a03d4385831f0e3e0cba14dc75901a20094032838b05360c7c44590b4863f019406882850f161ecc4e989d128220d0c18f90e121e22254840803d039e027218fc0f7050a019488d94ab00123a3c04e8445063d0d0e07b80d109960d0ca55831f897a0c7a14dc75901a20094032838b1d8e175c38e871f05360a1419790e1097a170c44690d4865f019405d878900c61ecc02789d1065a526c88d80f5297a002400c80b50c863a3c04e814903320b0c35881ff08d6118c4538f1f0dbe097c39e86048537034414d909713060b0c44690ac804b01941c5832f004a42c428f90ae804b0a14032857f017600948709081097a00dc26685c321aa47bc8498199039600fc16980a48b8701940ea80a5013a0b0c004909f01e60bec1968341055f0abc1b844cd850a1d6448b890b10fe223487b90d5099a171c84f4025850a1d64032851f0b86245c485887f111a43ac86981d5099a027484e80250b8f0beca4c45c38f160a1403294ab065a03cc004809d03320754848913721a515fe2bf851f0a5243922bfd0e10a6a43c21c5c9f3008213ec27c8189071602743bd86f105a6073c1f9863a865f43d428f852921d20e2c88342db80ba17c442785ef01a20af413a880505b60424197445390fe445a197d06b0a3e14a4834906f1daa21fc83b42db8bde03442f885d7065e0a443af829b0f160b6c3d9907313a60bec48582f285371d7c14890b921620bec3c4829b05e50cbe2f785f1065e42e483990a705b627cc3ae90e8865f1d6419790b120d60b6e02d82da865f1d642f8810920c60a14031804f097a160438b831f86c6369216dc285065e013a02ec5f1109e17bc06882bd04ea201419d82ad0afe114c02e810920c101763c484d301a2175c11582910ebe1ecc4e989d12822242ca4d831f05e60bec768907300ba52c428585c30b8e0b6c01c89d72af61f5a16dc2db1116441a179cdaf18be36c411f9499068215f4376847f006a0bcc2cc457f9116114c28f82db21ca010427d877b10fe442a254c2fb2145114e084906a855b01a401f82ad013d0b6e229804105b5114e034809d0d6213e416dc10920d109d64048805101a17bc2f88f9b21961d6442790c305b642ac03482750a3e14a486090c70717010404e86b109f109d640685f10bde202440290cb0eb2) (ReplayFast.packedGroup 6 0xcc415743c5859a0d0405184db09b2223c98b42cd8146136426d82cd11164d4a166c23f0a32005c007809d09b6028c29a83c5059a4ca21e2c0a30a6a08fc28c84db002e003c0e791d30c1a027c11f81cf0182028c2228b2701f20dc634d8b32859b223c05140cf8146136c16680cf0a3a14d4297937c859b08fc05182cd0a5e133c26d84d906e10b3628c87470e7e1efc26d84d9078a4d3c11f82cd02424b6a1e2c0a309b61364291823f099e0dc6167888f2b2d0d0611f82cf112d030611f8519002e003c04f80a3047e136c06082c9059e0d0428e8535097a4bba1a0c4db09b20d0429484bd25b50d0625e92e084c3087c1098a4281f3136426f88da8183030405184db0976036440a80f9097a4b4207cc0d9102a136428e84bd259d036626c80d90a3a14a498e40d989b613649948535262d0306051823f09b6030428e85350a5e4df406c82cd059e4bac25c932481b3028c060853509b61474297937d01f212ec99240c1814608fc06780d901f212ec06040f9801e005c11f851901461d1c39f84db09b214244b095391c0a19ec31e87290d0d036606784db09b20b3416780c109724b6c29192dc819f136c26c80cf26a614ec9a740cf8a52148c9af40c189b61364acb8523262d028e11f84d9112e098405187d5059a0b3c44a80d90972136413080a30faa225c067823f059e03641638871059a225426d80c101f2220c9b683710682227c249936905f62b321b8c73f0ea22ce442588b716661bc43ac434181f2136405180cf26ba2a542f18b1c81f3225c11f84d904c2028c3ea82cd01df0b3c26540cf84c2146c05180ef273608fc44b84d90faa0aec95c8063058e21c401c876b059e0364166889504ee003c3a8801d10060f1425c9563127e245c17882f9121643eca9e8243019e4e7c1cb87e5084503be13080a3047e225c26c87d50576146c95c879700c60b1c43882cd112a09dc00b801d06760acc4848e7f22e5036698d851b2665028e130889704ee08fc26c857f01b20b1c15d82cf01f2028c98d929f267a494419d8063121203dcab18809267d028e07c8897047e0364163857f04c209dc1b880630f2e028c93e880924fe0cc4a289562814703e425c826106e203642bf889704ee202405193b3127e0bc417c8f41220d028e06c8519101209841b8879700c603e444b823f058e15fc13b8017001e136400e82fb127e0d049b58909056603dc8bf826524b2028c19683d3242e027442d80ee86e303e411f889701b20aec16382cd0afe09dc00b84d9003a4ab491692c105f60cec25c890d12860dc419688090d2203cc8a04341a6d649fc19d93b281f3225c11f80d905760b3413082772526018c3cb8341121203dc132832d002e0074404869101aa03e48a5434189b2225c11f80d9059a4b7c163923f0afe4c1413b834104820bc47a090c686770bec1a042b385f6052206cc0d90b8e45ec15992bf04c2225c0849303101a0ddc36293ac8567225c11f82b302124c0a06cc4d904c2147c44b823f0b8e458c06c89db255a0adc19d49db912e13644ed810925bd276e26c880d06fa0ddc9b5833515890366130851f09b208fc44b85c722c615fc9b489db24b6146400782fb25be03644068377255a4dac362c5c90d89276e161833a93b31c2c36f47f3895e0c222e3c0170afe225c00e80f306ee1ffc40c45a98f1e1fca2bfc57f0b5208fc00e93f68aff203c409857f26060454882457f84c2136c26c851f0afe045496f433b911a4c6a108c21129ed098611f84db112e098495a82b7264e0aec4ec426189b6225c11f8519002e003c1309327013a136c167938509b21d1c0e48443087a073c43f887327164e34a4185c7287d098626d89db112e08fc4f0840f09b6499413084d926a209dc1ae82d3096e1dac01c812126f620244079389270e0cc417d82af0675278697682cd13b1276e44b823f058e0b0c26d932713b322349c248d585024ae244bc00f002e146404f823e912b4be428d92de90e3136c26c927900f1217617c91068fab1f549ae851f27311f56292851b26cd133e28c87470e7e1efa1e2d39d0a364daa11fc4d909b60f1430484cf102a046c11f83c509b6136439ad2df0a424bb211fc4d909b60f14295823f111e561211fc3c50a5614dc26d84d9099e18244049357102a4b6c40784d90a56136c29b93550f8214643a3873f0ea21efc13b82b9058a2204954925726b2015417d823f122e558a304cce10a56150429b9352878b133c44a84dd09be0f143048871101e1a6c345869516fa2dcc37c88a708d21c3436f4609878a226426d84d9099e14643a3873f002e003c00e885d205640dc4f0880f102a20243df904d2016413c3e087d5203a23547f480a71e4e3ff454a860913b21cd444b48d58ec600e417d89f106751f563e084d920561d8c26d903705720b147fe8fe90c120bec4ec87d490e3136c26c89db10671474294902c878b22541e28b8509b622e45998b6710662df4345957c9067136c26c84cf112a137c5ce870d162619d433b947f0ffe2024a768aef13c23fdc34f888f04c628e4ab887d3888a2af21e2c5190e8e1cfc1e287bf0d3627822dbc50316450f1634d84cf078a136439f875109be40ac4f0880f102a20242db884d2aca235445d863716721cbe365947e8b6f22dc45d95671671133e3978870878b162c39f84db001e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29343e89377274e164488b489590e209843a6873f100e538c3f648718d0e028c438826081b31a1c051826101b21bac3768a7d10e31b24246880729c1036634380a30182299437786e916ba2d4c06c86b1152e0814516426184c2296c00b801d0ffe03cc317953490b7005c04093e68faf4a2c13f92d68fa7439c857827f21391d863b087d304fe497c2c890a68fa74dc42c8910e8ec34ac42c890b8860f003c00e80d3156e2abc5238ac11556032416f830710fe443a3a3c00f0e7e096c03c84d90e5a1d1c17f8ad50b2a4aac13f935e8e8f42cc13f90fc8e5b2adc56087d11555098600b801d04c21ffc25f46c186d608ec84c45c78eba00e4148897286e30dc42e38a42898b123426246918a5a40a2343c619042a0884521461989661c4400e86188c771c44259861992ba231a2e2c70d0ced16de0708f7889bf0fec2654343894e11da051c3431666028c53b434386861c4453b821b14724f743b083f0868712d41a142718dd220f430c425d89261f9c451421189261cb2051c69109161f4c343863b0e7e136c010800f09b208440b1815b039e074c22280a30d8209745a487d70aee15cc40794da84231a443e9868704222bbc31d8b030b6e1d1c00b8271162650942e284450d822af426f8263236109c658185b70e8e1cfc00b800f08722af412e827109be1b048db91b104f2468a360c73f0ea2213442886f90fce47f2348c7d30d0e103c1088aef0c762c0c23f81e30b6e1cfc010800f15be097c16f885b088a10e40ad8b13070e126c43884df075625144a688f311fa1b0478182f903dd137e26c84df106220e441e8b850d222dca438cefd1d4e0e9a42dc73f001e097c56f8aef160616dc3a38021002e2af4138823b06be48948cb826302b610ec58947d38d0e0844577863b160616dc3a3873f0042005c00784c107020dfc55e825d04e23d0456f823b018641ec84b815b04c60394589468789960d743438b8504222bbc31d8b0308fe16dc1c0837f24ee2af456f8b591e36030c37693148d0f22641088aef0c762c0c39f80170ea2007441c884d16ce132c1bf8f4101e62b7c06180e120ed0846251837909961324233868714120842343c4a30e8e111421d87ff155918ee2448397043218ec51c45b794ee1a1c2db47618e8e1d4443486c589660c22348c6f90c7d1a1ea188687026e1cfc00786c50d2210ec3b08489071a05441e3837f0702096a3b0c6870d8a1a4421d8b850e7e003c3a88b03109a20e43b0837f07022b7c12f87d315791d8636287610d0d1a465c2873f0ea21a44581884d10721d845818b130e8e1cfc00b800f06f20dfc1c08aef284a2b7c12f8abd0476098c91946918882122434884c68fab107c13192a68d23129434847618ec2132a3e9c42928011d865c287470e7e005c007875103aa110421d84451606213455e95d704ba20e43ac823b0f962b7a3acd24724660a0c7f746c58e8e005c24692771e960394577942516262d6453b86870e8e003c3a8801d019a031431d8145082e2dcc3538b7d10d2216485e90df04c61f4a31dcb030882081c31d46878d221b1409b873f0ea2136453b943108821a1c58146c58d8a50c2343c14516e618f4343884c8d8b29dc0518b49026e1d1c00b800f0ea200742d693c703b62df455e8181162621a4aeb8859083e4a9c0f6826321be2bbc79580ca8d2329dc1038aa28d0f136426f86f90c7118eea7a8aa28b8f0dc4547821b142d171611085b7843228e22bfcb53027e28b2284ca1114e205a452143c9879e074c1e444cf901a035225fc0f30c5d116e47f845a8183030425cc5f10e510dc61b88a25040a296a1b8c20f04122842060c7290972030440a85ef06e21d6225cc0c10e52203c0518a5f0de62cf4062800f003a03343788b430dea2d3441b87510e7e212c25c8acf0fa2445a25cc73f01821d1c3df837d01461bc45a186f5169a20dc3a8884b0de62cf452f800f09b2007406680c5219e0c94885811b111e0b1c162957888470b1c12e40d98dea137426f80d8878b170c2c04371802e003ca68808086831bd44f4433b8676043c08d90ca8677403c08a8fa8852703f40818fa8847f3efc087907281b3079c4ec40c18e5217c405180c11632028c10f8a5e8183028c3a3873f002e003c06084cb259a0dfc1bc872904b609c42f88ab3013e0a4a060c72909b6003c3a884d9018212fc260833b0aee08fc164897908760364abf89710d9622c219dc0a3002e007494480f30e2e160211fc4db002e003c26c896f0aed03062f880c0838b0a4413c92be81f318ec97640d989b6137c067c7070ced030605187470e7e005c00780c1088a110421d8ab304ba575c2c0870b0b5a1294ace941f168e0714a62868501f22d0a060c0c10226028c51480cf1566021439f800f04ba17140518a290e7e1d44225869909422d0ca0a884d0ec1033e0518a5f14520084007843f15ea056c09e80f929062d0c34c883d23c5030600b800f0139028e00b800f0a3208fc04e80c1019e028c40a83410995028e051800f002e146411f809f0182111444780d8855f12949e040c18182028c1b880c101460abc3788695164d0abe06082af0e4a1c1c2db8b2a859b4bc491d82ff21850abe1e280cf059a0d0439f823f0e8e205406080a30a32136c26c87bf101e202413b82c70576223c925929b25a24cac99682fb0676) (ReplayFast.packedGroup 6 0x531c04e8a5f236a14644b340ef801a15b40778e8e8137003400a856103123ffc04e404f801a006c0658233002a08c4a80809b022e03f40f0944b00f24a4402792dd03464bec13f8a851ef62e942e341a3802a03bcab4404f801a006c06594cb2a02162c02781a301de23920d1c23100f21dac01882332522003400a92fb0f1609fc54289731ef614642e3404f8e9e1d243a0875300364bac0d182332522018c11880790ed608d4196835510064bec13f851f009d07862c58749046608d400a82310036203c40285a50bda0d54a1b80f3228e4514893913d229a1e5c28f876b007209fc4b9409b8b161d2411980150462426485581e1101e16942f690c9218250dc3af878b04fe00e404d90c283c31d3c3a48741046608d43a9801b299643140f083550345078611990ab0462426440184cb21921c6c13f8a73157608640f0405d80524fc424484db001a006c0658015022a048408484532a02162c53094cb28960cc440184cb21fa29b4196805d0a323a3c2e3c4450139017611990b30f1608c403c875f0e92171c02e90e30f4a43ba198c12104660454859823506aa0cc48804a618e9208cc11a80150462006c40788050b4a17b41aa943701e6418c838906b20c241a483a875f29d1114e090811521fe114c1198115217208d41aa911506630cc45758221149d114e404910f0e821d4c426845289b7003400d80cb046608d400a84db14c20454090810921fe41cc012835501e5136e00a801b2a021bcc2f78beb09b529863a08753109a003400d80cb21964c4c08b8a8f25fa031c06185ef14c12b5641c8a78959f441c08a9304959b003400a801b01960202563caff10722e02562c4a5091a4fc2560c28f04f2400a0dfc1b31f8506d656081b5037a06fc7e44ac1958240740d98fce958306ec0d891bc835706ac56081a703624642560c1ab1f9e067c7ed41ab836a06f40d58fc2957b1c2c00a801b2a6207fc25780f2956f2acc558cab114412ace112821914ad2ac610f8a0c85272aac545821f147d08fe149823e955f003400f86f102c52ab60a2908890af003400d80cb07d23d4a289c51310ae4992555c213040e295a551c5eb0e512a5e25693f0951f2b1c41c8ae09437286c41c8a3a94fb2b1c50c813d149129de384895c94e32afc45c8ab094db005400d80f294d32c1441e8b7494cb20dc57c4a5f941a030c50c4a5b917622dc59a4a4d870e3e223edc7db149a22cc36586d5114e119c3e64a4d88c611b445386cf0f99291e46094669487218c4564249812609241684a398ffe22d208cc0ed0c5d0406080955502323ee4088906c945b20cc81340cd8022001c0664a29894a1c2c778959d0e2e079c24686c9282a131c187c30f04c128960b7841710b212749ef4a1791261b9c4b14a11895e50f22e9c7010bbe140c2e9461d8d2a138c372861c941707cc8b149f18ede253a4f4c1651161278e3f7948093c3218c42f875493b73b7c005819893b31c2425388b0915b1c3445649798dea1c924b7c491114925ae38486f51162059445947c3812a023c011400f815a010c00741658f42229c3e1816492cf00d43d994c113a60504a09494d80e250e24a1c5b30c9601e247fc4b327d11446383851087db48bc43440b18f8a02c42c4400f801e0fb2476c00f2ac10e6e007839a8657003c19540ed801e03b223ac00f08e9230600789668ff3003c3fc4897801e23b20c5c00f0315055e0078156912b003ca0c4871801e5242421c00f1085216e00794c8909f003ca4247d7801e25aa0b2c00f02c91d5600787548047003c01147d389a6564a162c2c5297d1ed6a1b87430b111e9603587b4884700fc21147618c5a51523a8d3e317ee086464d474d808213e2204d44f081209b23a3c79f05763b4a39fc2791a791cbe01e806703860272396ce7111823832343c5fb0d4618da30cc00f064e0c8c056942e86e311c423383c6860b08ec18240c1a31e3f240cf8fd88147028c5dd8427176d028e215842f1aad00760059532801f028c060801d0d56003c1b8457f934a263a1b8c7090afd007600e861906e116c638488ac8aff22cc45684ad2945142625688b289bb052ca7a44d98e2251fa262c4a709890c1e252890485231284482426187de11da0c9d1fb03260a3414882792541064e3eb827b1e11007600e80a38d0e028a06cc72f23f9026e28f89728043149429f9026803b003ca40401780f23fecaab400f8d0e028c00785ef109e1fa426c84dd0de63d042d8400f8d0e028c13088710326008453280d910160dfc1c08ad50186003c3788508801f2adc00e800f019a2d74060873f0ea2005c35a884b0f4a2cf43d89110802f2adc00e800f019a299400b8a2d0afe3bfc04d80851f25036613081930042007400780cd14ca1a1c05180c10996512c0ea82191459008613087cb004221c406c82610e9a1cfc00b800f09b2007406987ed10b60d74405838106f24f2412d80c5060e1d1c2c787d30e590c1e007873f04b61d343f6801d01a6136487f8761060d216e34380a30182132c41089b72895142634380b90145136e07894ca804300840c9c68701460304007801d0e3e1c7440680cd10b50086534889510e21a1c05182610182136c0108017112e1ac435186af0de229c452f8beb0a06176428481932411225e53e873f001e1d4426c801d109629b4253890501a6)) (q (ReplayFast.packedGroup 6 0x9dc00f844f0772113413e8277003608cc00a82310e122a5c36883172a1e258200fc1b904fa09dc00d87490e8208cc11881d3039e26ec3a781a2801b06e400d823304fa08c40c982770e921d040d187bf14fa17c42a4800d003e1e2c0b041b9897e09f413b801b0e921d041198231034614540c985af037229f4133835b248d145613e827700361d243a08233046214540e481cd13761d3e39485f10f7d16be13e801b046608c40c981b90799145622683fb098512feac48966837309f413b87490e821d4c0dc435b84fa006c119929904f64b620dcc1a314fa212a0d2c1a503723f5a13ec3210a2a0d6c00d827d156612fc640896714422c2c59785af046608c400d82d10e162cd452b87410ea6152c592884b106e1d3c47295291e0a0f323a7c00d003e0e5c20b814502c6470a2d7cc81165e2acc5108967166a295c00d8741001a007c3a9844315e6213441c85af059e152c59281632856051408d91b68b5f006c119823105aa072455e4515864216ba283c6f10d7512fe5558c8115162cbc38a8ab686b70c84538801b04fb538c027423586b608d4963827d20a908d614b827f2001034e2b7872881971bc453c401b864208d425f87530e8214541bf800d0462006c065874f154a2a0c51f82190186284c2838a8901a608ec42690a88a0f08d419085068e9f08d41bc84bf0eb20c843a987410e9e1d247e0851506fe083410380dd141a292428387410ea608c452a823b15aa213489c4759949e081c5434515870229fc1038a44897f005400d8a09097d08d61908a5b046a50ca194c48f245d08d619082350b5e2cd2149c70b14ee231a11bc5ef0e4d08d645c82351566288211ac3210e921d0400680150ea608dc118801b0eb216bc52b8293046a0ca435886b50d56212ca6f8b150a2a0f2424780cb1596030c87591030a3643da194c729046b1d6419085af0526295c11a82310bae17bc4098b1f16363d4c2be80c505320ca45654293906e2c942a582928eb30a4c3a08753064221342a582670eb2170c3798aaf1ea616bc4728a57164a2c6c0a280c521111d6638a87490ea61aac3ac4a19aafe2762283c4890a0d18f62588a188347296c0d18b2e809304ec024863c956b1904aa64ab18d52547a554c79d00ea50724edc1cb13b50cbe3bf832e951f190c57842f5815a0bd2542c007287129f638486f10f7e29e635785f10e4128e630f86de877f0efc477405d8dee017247fc71111fd09c60a28270906714ac41948258a62209213ac52f04e9144635185108ee712c451c46878de21a1a305c2b70c15168e3b7950488eb11b423a40b18b4602c2211c773084529ce24d8ec28287120c0a144579de22b9a202c457080923aea6e88ea94db1c0474548e7890a239a534c71129f529962218ea094c31c344f088b094bf1284a0a4a3b8e1a28d624684a713d327a4a3f4967955616bc5454343846a08dc1a145498d6a1ca2190c549064250cc1148c808f4b08cc11a87a48a930c844b385490442085451f4a1ba17e435c40a8f4494331c2445942a98c0a0aa24b9c61f2455215e3558eba86431bd43a7875300360c841498ab303ce1c2c55e87250e4e17bc2c486df24561ac4558432190ae1b24190880729010c8611a8231091a0c84027496783ce2b12472c5af15e51e962588d1e8a0f1104283478b8e82003400f8753046205746a545af843e16ba3acc86907e1141e11b82310a0d171e38484728653123c19445af917229e2283c3c702b23bba26dc6a90e51114e37d8f7483c315cc1678570834722ec45c8b80809f129c02740d390722a2202ec5ed0b5d013e0068235002a08dc00d804f091a11dc01480810f9e51e4069404f8e821d4c027845309b6122402e884d001a08c400d81a31436226c10c8a7880bb017426584db09120784229804f0e821d4c0ea884d0b8e099c283863c8b8f1d043a9884d001a08c400d81a38196068a283c4cb088a01740278015031211143a485070f9e208226dc235046e136a229c4cb046a08dc2298441091252e423b44538996114c02e44db959a11da229cae10e821d4c524884d151e07842298aa9088a086450c44539492003400d88b715b64de4a4087ff01a62b0c1b38331a19e07b48db41e1801a007c0e7815a8347068c17f82fd248d068e85482fb219d017602784c90996122402e81e10e8208cc3a98231109a087455f8aa90fa22ad445b9379034507860f0845308762a3c3a487410ea608c444d8331160a20f4435887f074a2dd435986a70f7e21a4943445391362c1453c813d14750786006801f151e07840ad81d3066308cc118889b160a2afc440823b2a1248fa0f0c2330462226c5828abf0476465c8ca82831f8901763a0800d003e1d4c02e8439298e21340f0833114fa0034118801b09b63fbc92381b105fa28ec85488b708a6034a26dc00d00360bfc17d9013219e06c40698a3b116e114e9bc8a34866346dc08d8fd283c3005400f8a1b11362c1453c883d16ea07841028b81154a0cf40cb959c84cf29a441c8a64843b1d64560929904fa404a0f0ca1b043a2b520d1c23304622bfc5638abb04761d62077d22d050a49ea04dc53112e50176119823104cd013e01493f1001a006c06584890466005400f823109b60174027833b2196490c94b811701fa4bf48a7809b25c61dac077930d0f1609fc5428f7b088a) (q (ReplayFast.packedGroup 6 0x2cdc49e85d70a8a0edc58b868309ae134c26a85cd0c66266458688cd0fad16861078599166e24f42eb8545046e2ca41db8b170d06134c26a95890c5e059c06b81b716411666107859903c629622ccc5450dce224c107823716520edc58b86830b422a34ac481670b3221c22d0c545046e083c59483b7162e1a0c38185a08b331c045904545841e151452c820f0a8a2c8410785450b32081c5464599841e0edc2a28b170bbe08dc594870109ae134c26a95890c5e059c06b85cd1332233434586508a8b1664378823709ae134c26a87092902064c4ec87ef10aa1c9c39285d70d021ac42a281e5112a1e94382878b0b9629bc5bf89970dde53aa44ac1e51466283c51e87030dde224c36447a58de21c2439387250d021ac42a28193046e2da44498b6314ce1bbc0b44545846e151444b8a6e8a8b175c4ec885529021fbc3c58545145d1e2e26b84d309aa1c042e584510c9d15164ec885515320edc26b84d32b3a059c32a89b113162cfc2eb85448d93135c269878a8b33064c4ec885514d6230425381e30b32500c57d8b7711260edc5a0823716da135c26988530d1620e43648a9b0e061e2a364c23716da0edc5a0868b0e12134c4fb871527162c3c0a58417265d16660c98b77112629ac46084a70e120edc5a0823716da28c40b48985153515fe2508f3e846f26f435586a30d0208dc50a86c90afe2d445158545130e268c3d28a2114c515fe3648a15137a1aac35186810afe28c42a28987131a29ac26884d5018a1bb42cc457f942a26f4340857f0dca26444d38a1d112a288250ec7a514f526463648a15137a1aac34084d109aa262c4c885450b32031450746c9937a1aac1db8a27043229722bfc6e5143a26f434084d109ae1354364833f0f9e20c42bf4a15876e08dc5118a151675288e11b85e30bbe2d3a11bc6f30e0e08da510c6e9143a26f4355868109a2135c30b8615027e20c419f8a3c8f4b134426b87a4943b083c50e8a8d137a287eac4866907e128764de86ab041e08345114a158bba2cfa478c3e111e126f6506820f076e2854a408193067a1ca450e8a5d14c629ec4de87cb101a20140688a4b0fa22b3a50ed4810f96009406280c315a5285652c8219040e288c3628a8c9427078c5334a0d8e0e11ca438c4d709a621c2107d379041e087c53149f78c5e05cc53449e98e022cfa4f0c4510ba9055e0ab802309ea18e24c2cb6d16be177c38084d709a613543468545130a26544cd85cd1d8a19424e3d52b28721ce400384fa937b1a54535420f841e26f24e2c4fb0d0d25bea95866312dd26f610f8213148126969ca81832ab617ec4b3c67711cb1e9c1e8420f8e16083c39286f511c91fc627c84f7000e1fc2107c21f041d150e01280d4841f239482e870912ba259c1db84d514de29745288a4b09320d8416f8543141e083c52080d514ce1fbc2ec870101c20bda2a1c8e520ba292c1db8a5d0d02134426b84d309aa1ac453586e50bc6031c2cc898f131226942a1887f0c29239610f88e48f171e2c8c5496f8ff616c22a2c4d109a6021c2a2496b932a26824b3c6ab044a087c50745978e7616222bfc5970afe18524b0ca8509f123b62378469077d239645c8a7a876f17c439488e5043e0eda472c6b5076e089450748c18dde1ba45bb48718f1626b432843b78be21ca42f883b714b21ad410c8a22876f1c241db84d109ae134c0c989d910aa21c405c95110e521b8453586810d522904537959d02ce19544cd8a7b106e227e4d0861490e321c44ec88550e120edca8887290d021aa435a889f02ce562410c8a14913f227c44a82191461227e26b84d31342266c32a8897843228ca44ac6ef09a2135c41b861490e3276442a81930e120edc26884d709a62a9cace80b92a221ca40b386e116ee1a0435486b516fe28f432a813f135a213e4d1861682d3079426b84d50e061a3c4b189ad02d1210e37994228ff316140ab43b7876e12e23ebc7d70c9d0ede34086a90d5e1ad410683b68b431b9c2d047d790aa130a3e1c70303ca1e2c449820514f51e9641b86e70c29168626884d709aa224c41b85a1137905a626b84d302d219421dbc4d709a628cc5188703076e26b43278e6d10aa130c50f43b783ca0edc3748a0e876f135426b8a17147a1bd44d184d10c2a20c441e896f1439071624494ba81df0714077431186220eda1a9c3531b1d0cde24d826306ce0cda3c5c4d509ae258a3acc41d0842105c5f1475580e227da30cc6f90c311d4e37a85a5114e228423184910ef653cc0e045a58b4a53723a7c36305be24743fe88e6801b129c24686fb00191d260e683fb0895003600689e88e83003451a4619801a28ea2d7c00d14c1003e006800e8a9300345234515801a1f0a25fc00d13c105960068164877f00344b54119801a04621dcc00d0c310e6e00688ec86b700341cd4343801a2712195c00d065503b600680ec864300344604317801a3aba13ec00d0ff1099e0068896831700340c54157801a055a119c00d112908c6006887083a7003442141b9801a271a0d1c00d109d064e00687d6814300343aa4023801a008a02fc05f2b69013e232889f105d013602683be803f15f4536401b86d2087c5c5401580ba1b6479a400d864209f400d800d009e122ca9087cf01420d0a006c00d04fa0dbc00d800d0f4a09f41b38ae2801b068c00681b904fa) (ReplayFast.packedGroup 6 0x51fc88c83f10fde387c42a88e2835b1b1c0d644d589aa33dc0708d2a86270c2c18984768bb7176c06380c518cd176e6de80c31971175645b8e628b9b173461182191991173e53b8df08b9b22e422a400d801a20d209cc00d0271172e00687368b33003445f4545801a230a26ecc670e9e32fa22ac4dd14ee115226ec4dd17fe11542a28317175e081c5cb454597ba2e5c6078207175e12944828bcf0e9e305a26ec54509b91536251848b05ca57d47954545843211542a283170a99151665c8cbf0a8a15361068c3a8a8b12944828c670e9e282463c44dd8432328a26bc36305be239a26ac0dd01be379a200c2e506ea12bc0f387110ee61ffc400847727f620b4200886889a7126c526445588aa308410c8cc689a30e1c1f244c789de1af4a9643ed93f20fb222ac8b707d110261b694a887d3088466443bb877636541b58d5087770d8c1b38d4486c312cc0f3848d09b218d41a683bb07e101ce691826d00e6551a1a4c4af142207fc0bc80ec86871c2c252848d145213744bc43178de617bc5f5404984ae0ac402441698f4e05a210dc70d0bf61be445088a7108a118c23485af290e22ca104c49307d213dca6e877b114508163bd84f681631e742a6952a801b02c4110800c836f1ee441041a38df2068c4504169a83a145c03882be8177129421d93a90302039426581d708ca0de41c0806508121152058c1b702d22e0c0588b7101762cc424684a7098e081451b844108762c042e68b10840b08240db800d01622dc4374831716f6134426b8205027e2d9455086170b322682104c1b701622dc418b868516f502ee0db831716f600342a2820902ce2a8438884b327ae035c5b2870109ae134c26a83f101aa21543f789e10cb102c605881b702d22e0c37c883101762cc41a18aa106922c44388800d036e086c9ee8a36869306dc0b48b830df202c441880bb16620c5c5bd84d709a621642a2816716ca1c0432c89b512b6212447b8b00868706dc0b48b830df202c441880bb0b9502c60db816917061be418b8b7b001a2d9438080b1166212343a0871110922a845808343162203941028a368687135c269885902de503c51240b1836e05a45c186f9062e00341a4821115ba082455081e70e2228241f880d515da3ce43d089f506c2068c1a18453114202c45ab88070192433a1a4c1b70b9e28dc00681b71c5e0d222e7c21b0019166638084d709a613544ca899b0ca2059c15f864f01ae21544bd85d4862f06dc00683170e1a22c42538b3107e20d261048aa0862f1c340db81691706219c4318b11069219bc3348599160217345b886f9062e05942349487034612fca4588a0862f22cc56c8463062e1b7c3e288a68b3316643fb81b702d21f6c5c14599836e05a45c18491069219cc3348863097e074c45184d109a61ddc3b6935926a222149a94349836e219c588886302d22e0c1a48b710b321fdc25f85cd160212440e987df1145173600686e908fe0e1c41e8417028a26a42e64599836e1c34a3f8b310a8b00340db82092b122a821a4c85f10c606dc0b48b830df208cc45081a3046f1fdc3ed420392ea17ec38882bf0a8a19e20b4c1b7069200343778893036e080c5bd8599146e05a45508b650e0208dc00686ef1126078c2e7887510e116660db820316f600341038aa10e224f74ac48b1102ce21642cc85cf801a1bbc44981e309ae134c26a955e8b9b003426884d7028a186a101c00d036e080c10c8a36840706dc00685ad040e2a82006c00d036e29d20c5c70f0316080a006c00d116e1a4c34488bb14f629ac537861914b1172e1098b308b431fec52145458cfe1a940b9400d836e29d42a281b714ea299c37f85a114de134426b84d309aa1c34a3f85cd094e1fbc45888b710c6217c53d8233091a003425888a314c629ac41885db0c2a25ac2e545cd836e29d437086e30e8229ea2d0c1b714ea1c6c2d08a4107e2035442a87ef0f16299a2d0c1b7042a29d22ccc70116c9151645d8a5889631be43a043b78e2200321a4c8b9166108de0b39588841f098c1a441b7846e06dc537820f29021fbc25883b713b221543c581b714cd0ede0db8545076e16643418a5c8b3306dc11b8a6e836f151411b83b7036e2d1434a81b70b42151437484d109ae213c2cc45a1841e151411b813f028a28cca018afc8b3316640db8237041e52043f784b1132e2d8c26984d50b9e1c1406b862f153916660db8237041e064c5bf94810fde078c258854509ae134c26a8a17132e172c5b141b7836e166438185450dd2078c10784d109ae134c0c989d910aa193c36489ad1126268c3e18a3d0c2e500c0a28b068b331a142a241b78a8a0edc2cc8a930d0a06da2ccc5450962083c3418599036f083c38b80d70a8a134c25884d52b3a059c0db86e909a2135c4ec88550caa26b44d18617027e0514517940315ed1666a4089d90fde21543c58a988963175c25886e1017112c611b83b709622d142eb87290d02083c0c989d9169621544498a5d03c627a436444b18bae02e437984b10dea175c3948681041e16642d087010bb22d6c4ec889310aa1b222d0c6f30bc62d3a2ccc23716aa17645b144b183c6298c2ec8a12841f083c590820f0b422a342cc8b37127a175c2a2823716520edc58b86830b9a03a457284b10c7a07043f788550f15173611b820f1652168454687030b32)))) (q (q (ReplayFast.packedGroup 6 0x51ec395830713c230943958c1117a2282422d49e1a8f61cac2528905055e098222dcbdf0e9e30621fcc4a10ffe0fe41d843dd83c60f742fb845a86b70d6c4bc499597122e2c4ca8b9a937b1ec40448fa6936b177460d44d9942e13624d4c3210985262e4c5952a934f53745eb8820932b1d3c5ca42f78afa03842ee870105ed26461c683ce931b4d7c9cc85372085262e4a687a2930f550c3048a2c930b2e3c5fe814517c51e8e3d1955d06ad028e05184292a2525ee06380c51711259e38083ba917b12cc3888a091a7e5622177c2ef07e10ce645e83388f0308dc3c088618e72259a2c3c861064208cc2c3496b92d6320c0a08cb692d704f409f8e1092cf1fec2a44657ab12215432b495b92aa083a26cc9ad0ca50bbe43480d50fee28241f884b303ce209c416825d08ee0bbc4d584d892230d7c78b43f9a512132c23383f906a923ae13190ac8caf059c32b478d891e245226cc9df057d134e38884b31b9d0dc60b584d286530b9c19489de84c31c442598ef12b1218bc0f3848d09b21e341a6826086170c2c1b841d384ba08dc1f880d50f42074a473c7a107d9238e23884670795235622c83a684371be4a45821a85d7196417585889147031c62d42eb85d60d52389d4d704521c4c39582af044e22dc45142af894e1c340ff82af03ce1234a3f88b1069a218c23b838f02610a6641c8298918722dc5cd433989360ce2460c8b7187d0ce61318338917f08541138ba0915b08845c648a384422e6a44bc8b718d51d6645b8c988d3b098c855469b818e349a349c7e313dd19fe34e869b0d26301a00dc22500350a4e25982928787199c33f43b587860ed222ac89908a9071625081c488f711ec3ac489580ca3b92438c43f10a5211e2598a7281371d7404d438f846e12443c081d30d9a228c3ef8233097e0e3a3c0c49103a622922c3c491108e228a176c13f1bf50b6645b8ca685a7161c176425184a21e0402082d484070b4c16c803f0139063e0c788670405173601f85cc90b71b749d745cd807a0dc476d44eb872a1732191c9f309d60c8a427c7f71069212679494d2908b1eec0504835894e16ba414c8a711461be49fe40298052184c3e78940903720f469a480181c233623b6c76d1ed51fe697c88d5266518e6020803d0c711f6e033806b11bd0ee642d83b88f330b543cc942481df03bc91f929304fe4c0a0c5c01900163e3c0c547d79eda0c9a3e4c04109fd1f1603c87c5052a09ec95d47c5a66a09fc94e4675aa9619d21adcf29094a1c3c0f381ff06b602d432e47c3819a3baa3d2c0dd01c22eaa142cfa7050a3e623c5c237097e02843fd88ac8eb3120423f8ca68e97222c8c3474199e2447239bc5410a6a40a2364ce291c4e138c71246118c221b24688461181be038467742538e1a257202ec37505ca123c30883231d0e2064066825300b91bfe366891085d30ba43ee43f5891e0fd2371c4f70ef623aa03ac5fb0cea01d4aac46e18fee12fa364c0dd1bad1b1e23688c68d7b1704192469183061c3c4b3951c8cff199433f4689a5720f5c999467f92ea05cc15f46598f92195605a8588884f109c327c7590c9d109e3ac8426848f091c1be93ca8ca337ac06f8cfa884f10bc2138be08c9f2fc42158df48c7b398470088371bf5186e2108d628c331b3440d461798962094348934e8c2b1d2c2c4882882fb06140be45db830a19dc03581d88bab01ac7c045cf88da3bc442d43e5883e0f92114c2290e261f2c155417d82fa008a2e6c85b08ed1356038802288130ad4aac42298f961b14a6b41618026001c0b040a7814e186c65182071a29029e1dd80a70dea1c2c11487270bde176c2a14229814e41741dd40a7814e185c73140a784520884651405d814e0d5a00accfd00ba0054aa987f8826720ac09986048777173426a835d077610242ea8dc506d6173a2eac409077613542e6837306ba37c41b385cf9ffe362a204c615077713542e685d50c32102453b93b50775102653b84090b9d186626a835d29c6186230dc21f042630ea30cc61914ee175230cc4d50c3618f430c461b89aa186410f81150baa173438a870b0c360d741f884b32b1218bc2a589f5118e39ac0bc894f1cba002405993eb02c620dc5568dfc8c7b081c10f8d148c37186c6b983691aa1186e1b783671bb11866651836918f1175626a835d0b9a175430c88b71b860dac7ff8d888c33175426a85cd116e0dcc1bd8def06ce362230bc229043e331a2e7cd9506d236aa26ac5cd09aa18646e2863d0c2e33242e780c30c36193c1038d388c9f500c71089d910aa52043f7959d0e2a059c4718e3e8c7b13541f4c3e91d09186e06b80dd0c5e34e230cc7cb0c2f135430ace65043e332226ac61514ee135226ec0cd2999135630a93790c2e185430c84dd29021f2c07a84d501a2176c8328807040e33a483946178c2a18642e684a52b3a0c1c2a5911901a2176c30b8853219e186c319c80d2901186e8818729023a072c7d644dd8c2a29dc30a93790c32129c63c8cb9120a137230cc61514ee22e430a85cd0e124de47298ca3040e031468a871509660fc42a580d51cd6396472e85dd13ea20dc4a790cf101a440a30ac5d5096a185445b8cc7040e282469b4617907220dc70d45d59172175230ac5cd0baa22dc6f78cc7040e34dc1838dc30186129471787112b1218bc71e816701ae) (q (ReplayFast.packedGroup 6 0x12cc38c871b29ae38bc18480a704421bf2414c25d0fce209c41488688d87038416f8363035b06b436144d1882613424bdd3fd2a71256632c86de91c30e1c16f823b04c6104c78e846082f711f40bd435f89020c0e1af823b05be224c24d838708260c0c44d8460865730a411d8c2685db26142e582ec83f750e4094807103f507f619581fc8b9704f40a08ca08a9312b411b88b30b96152436587df11411bf637e8c6f1862323464f849b01aa07143179589070e21643f7841701ae059c1f388bf92ae256446789b31e2505a60b483f0877b060c0ec41eb877a4f2a0abc1eb02ad1c3e11d88e089eb1bdc27a44338e0210ca130c36104c11a9e25586a68c971c3c32547e1917e348a10bc49b042d06de3f081b68e6f1a0439b43f986f20fe233fc67f1db90596234816490c31d0c430420b84163732451c4931eb11a9e21b8ba28c971a9c4d241478c961eac5c89515028d21764518c9089532174a5682fd0951217693e885d260925d610a82211859088e11181de92cf10a411d836b0b1921363ba884c920720f48f9417b85be0d7c0bd458588fa08ec2c248d591aa0c02470c36b08522daa2c2c4131f0507de23181f683af07740eb86b302c505ee1c3841311c104d60bd81348a2b0e1c20b890283d707ac2c240eb81d614524afc7e50b69161637b86df0b0a055a00ac6b3002922de45b8c548df712ccac4871103ce1bec504845317d21f1a138c387082e09c223ac4750f99250e41b8ca08d371a6c9298ce49273072cac4428ba532404c145930e9067128ca234609aa86261c30488331271234e2939384919b00fca1648c59e420f3245fc34f1d56294a432c363292d088e00781dc842f0b7c1af8a908417082c0e2821519d9082e4329403038a088c10b820b18dd088e6778223185521960e288be8e2722dc63e44558e8a3d820e2c1c508aa22ec183871288ab11540e288bb0e260d8443248af818a030c6cd48ad9c32140c7064455838a1152432c221116e322a389c22118fd1b6641b8c868c7f3ca4acd4455844e22b216cc1691dc225d20e2c1c50966446445d845503a60b6222ac1c50966446445d845505b1131e36c84c6838b071443244c78dee131c31f41c58e2212cc463958903ce134c0e2871313bd06de2f681b690cb22ec09c82d984420b62344c689241d218e41b8c5090bf12541a645b99f1e0afa22ac491046e11521a6c1e7096603541f8862f069a562214ec387093645742dc41578dee055a142c28505060a7485b4841972204b440c47a9885244a23d2c0791722250a32bc7370cad1e2e81081b123810d361a694708f03201c06a46d78dae1e04144829f20011e06963828720a91cde3c0873713191e06297853b0a7a40b236bd34520420a2c9514691a08653e429490348caf4b0c82044ff809613ea205cad709fd06be675840b1a0904ae09594b6834b46cc0d2918d035e3f1a1c8c7a10141059636886d702ca2b62193c3870c9d0bbe19283270efa11b4a0341398272124406a83890ff60bba0d1c7e5046e2a540d184630ff622bc3cd881682a71e8ca1b41358722054c09a464f918a254c1f245cb9e0e15222d9ce930b6606e445845b5846e0fc406a87a1034516be6af83871ad510ce345843286c30d84317440b84763372138c27111a6102a27ac5b30b6a13d42c2802282cb059445845a18d224e522c3c23b1ad5150e25587a888b712441c7421b846e086a22ac389071d086e10d878b0b5e12fc42094ce871f079c31784b307e203544d588e6871316841c74139846e1e04a8c88650b0d003609c85cb001a0e241d4440b88fe3dc2194c47f07aa20f47ae425587aa257c138421b8d4e17ec10d40c99b5a0324652401f88b6007c12a83292b3a0c1c2058b931792030c1ee440b86520954ace830712f60f76a4089d9004a0f721adc7170e0e3d2c37a835a87bb19a4394432988aa0954a4087cb14ee03444bd80f5004a1ca435485810bc60ca4836425584aa1bc42058543060e2fac5c98bc901860f722a1c40b08ab2ea41038b928817095437894810f9627a405c43dd804a5202194c7a517b2037c5d0425584aa2e4c1038ba917260c1c5e480c30686304c068959d0e2e079c6068a090526134c79489df038a522441b8be510a62ab212ac32907ba079c252870b0e2e56741838ef114ee035c25a8455113203cc4ca80b313be078c12a8c1517b61d3c5e642558bee09542be8701142e265c4f18f7884ab071412a43dd91321f2c53b8995040e2e845cf874f17550ca60c98b9b07ba5204253870914121f2c14980c503ce56740128e6b09a6306c4da89df1d9607144b3832887ff1c0420543dd9766081c5cd43299836308c5e98b9b183e0f745f74255972a2f2c5038be6803f116c4f08bf90e1229dc00f8b9d06522e1c5c783f12b1212cc06a84d3018a218c42f86691cd61fdc050872904aa20241ff864f1e890ca65fd8a7717aa2fe45e280c70e9e150c601401f97f629dc5ea8bf9014e1c0407083290be22fdc3458503003e26644668b870cae0fc2194cbfb14ee2f544f78c030e9e2f142ee870901721b443788b87171e2ff4ac484b30526031441b8e6b065227e6429910293df41745e280c70a8724f42a18b8693c3116c4f0821f1725278645c8b8701aa278482e893d13d325ec01249658e0225924f0c21f17350efe24883be88b7) (ReplayFast.packedGroup 6 0x252446a4015936600541dac2191535005600a9119094a230200ac37f07020d74460801515220e6e072843b08ca150a00acaa11366030c10585ad1356095453a8a2b002a0d8454c4015870e10a4550823b1366120c37788390b0a1d0422c894b0f9e26d449380150e1e21920dfc0c1231e06fa16cc367145109367d48117208906ee3c581bb03663f420aad47b02aa091e71782aa82ab103c5558aad083a2a1420f8a2305560466388958902f2055412381190126077c75683770ee61da41264247959627b41238093049a580c9e94247848e225c51886c514da2854061958902f212cc3888ef10c5e541c19c82d90736026449c8a570d16140c878439b94da3d1c1cd944b218617b42818a568737296c25987111de20fc4267878113ea13d453c894f106e3eb408e910282ab562425981e702aa070c1cd84d313da0ed4168960305ad2b2e12386c508b7035450487f708b6166a20ec41d11752b1e0ce947a95732ae454b4ac58ee21ddc4104ac394822b0645c8a60957f288c10f89e8957b52d4a9c4abb934a098c5424ab99172285255bc5670082537a27ec53509fa502435045d3886611442e940d981b23df22d7c0d90b5d007e06c801e81930364064441981b21062559c0d91f092abe06c92b2955b03647b74aab81b234c24e4c0d913912a9e06c8bb0954b03645e84aa181b2365a54ec0d919f12a6e06c8bde953303646f94a9781b2332a549c0d91cf11a8606c86a0952303646e94a8d81b2325a545c0d91bf12a2606c8e38950f03647194a8581b238aa541c0d91c812a0606c8e6e94ff03646994a7d81b2307253dc0d91c7529e606c8e5e94eb03646f64a7381b23a0a538c0d91ce529be06c8cc694db03647314a6b81b230f2534c0d91a51299e06c8d0a94cb03646824a6381b2345a530c0d91801297606c8b2c94b703647334a5981b2395252bc0d91c95295606c8d9e94a303647094a4f81b22fb2526c0d91c39292e06c8dfe949303647114a4781b23082522c0d917e9290e06c8b98948303646124a3f81b2302a51ec0d91b4528ee06c8dc6946f03646754a3581b23702519c0d91b7d28c606c8dac945f03645e14a2d81b2357a515c0d91aa528a606c8d46944f036466e4a2581b235aa511c0d91ae9288606c8d8c943b03646344a1581b23292509c0d91961283e06c8cba93f7036464449ef81b2330a4f4c0d918a5279e06c8d8293c703646be45e981b217a24f0c0d91d01270e06c8cc0936b03646f249b381b231ea4d5c0d91bdd269606c8dda932b036460c498f81b234b24c6c0d91c2d261e06c8d3a92d3036473a491d81b239a247bc0d91c15219606c8de0893303646db42118932323410888b91931126664982111932263c24c8c2f10ca324448e830718b5219606c9379192d126606c8c9729021fbc4cc870501be3de49bc8c908423036464b8c93042229dc636421181b2325c0c98c8d09321bd449b821118b623dc61780d50fde038443248f781b2325c0c9821319192276964928504f64d1a3f3c7e71952177c65a47e78bc6177465547998fc63f7a283c7090e52141c393447b819a279a23cc207194d0ee627c90a100823e8a1d4c3a91882031c62643a98186350a0bfc17f07e2035450488030f320724764402f88c600ba1bdc0d91bb6087c63d423981b20dec12385cf1c5e3dbc45d898704721f3c3f387e911ea11ec4b48839113a27ec4a880d9070e56241f8816710aa23da11cc0d912ea18bc1bd824706fa261c7c785cf1c5e22ec1c38f6f2b1212cc38886c502ce05fc73580a707720c9442c8479092608e447a8839075225144a888f791ee3e341f34987873625d6124862e9177036464b821f1c55173e06c93f484932824794424786f60aac45d848f088618bcac487111c5e05e41be840113da09242e7824691eb03649e248c381ea532a460c0d919c522ee24788bb08d6299423682ab272a091e1be82471d224faa45dd41b06120aaa1f1d0ab03da46920b7c16f120225441f1487da43207cc8c0485b8c7a084c40dc81b1a0620dc683481b9072206a36ec8bb10b61b749a3887d277d22ee41889c30dba4ec444493488b3703646d68e671caa166c6ed48b78b4e428239bc0d91571195e32b8737116e26342999366916f14fca9148a381b236b49a68dfe912f036454041af81b206ba424c0d91e651ff606c8dad1bfe35d472a823b0bc601e23acc7591b0e20e46ae4759906e20f46b0471b8242529a38cd309023641421a4c70b06911c4e43f93b089731ad425c451581be145237ec91d0ffa3c921f1d49511ea0f8a375cfe51d1e44b2328c11d00f1116624086eb0fa23c3c22c87408117146404544b181b212c22c3c0d901be03746f444b18b0e368a19cc0d91cb508a68f5822885df30ac0708c3684bb194407080dd1a5d071622584ca81b307146c281c528fa071406c940312e9071606c8a09038908a6482837b06fe11b445142279d2a2d8478c4221a8c251da06cc0d90dfa0e5c110848d069a1c442589277091a03541f887a1141208a41bf908b04ba1f9ca2f82ef10920afa110c0d901aa1fbc1f8885514121bf43e59589044e0884461871303024ed444b88b70eb2085619c84d081b31bf43e5871b094e0e5c10a8719091a50541c0923d01b201e4110832a81b3204c40680d88e33085411088c08dfb22ec6c281f11412))) (q (ReplayFast.packedGroup 6 0x74ea0182ab03a60aac0688461074e029c50483e988e22afc45d837b0706098c8558641279a2e9c86190d10c9a423a1d3c471157e0aac45d87f3272a0dec1c18d230d390bde03f83a724ee0aaa064c07f01920e9c17b43e5843e0f9a1d3ca9508c60c244af86fa86db161c54e80e1131d032606482f7a76a0aaa151ca3706c62a7212fca91082e082a064c0c900fd05fe52c821f141d03261d382391176032410f849707ce283c4e1836d1206282406a80a706f61fbc16f82f681930a8c1d3839711760e1c11c815514b22854064832914f2240c2da95890c5e03541f889f5100e05fc124825e874f12341c08f7685474ed42e78acb043e055411c844307ce283c06889c306da26d42ee90bf099e435a03fc8f5018e29049da807e842b2a5c103898680ff031c52088f528060854524400d88fe0e1c20f8f83074e0a8c150883b0f5e01fc006421595060e1c47a8a21083e27843e58a3b08fa08ec10a83e910b22a5c06183e515322824398898687cb0f94488892f12ad0856253870d04a6346c4588a990fde215410a40c7818e2b1a263c33901c22692238c737109111864cd89b514650d9609b84c685bb0cb41b2826d153d031e06382dc8443088423b42dd833a2592063c20d05ba0674230848d251249dc10c8a6b094a25444fd89b307ce034450784c9018e0e044f4807313210b760ce821905b91186183872a85bb04e4535416f83ca0e1c230858505ba05bc4a2434b88e20d2a365c015099504663658119150a51ec9ee82aa8f473fe44a68fb087a73ca4747411982321c3c53641198d9625744d283d3142a1b4452d8643055612cc1f880d513da1fec3d188690dee20b44138a79106e09c4525947b09a6046423b8a231392123c131838325311e8e52c88590c861b2c4ae89a502aa0f4cac4862f01aa059c03680d71f1e0ce42cd87ef032e1c047bc82391332256c511470fa8f61b1415546f98f4601f2348c691113e227446990368ddb21ac002442ba86a50da20ec83d19890d460d38fd082ef057c0bb8350860b0c142158429145d0c165168431149d03ae2e786ed01d6087c4f4836d018e20c441e883913de2a5c20e86f9060a1f3c45046ed81d6087c4f4870f125a2524376470f81d6087c4f4823b08fa031c488813513651076496894901d6087c4f4841d0ddb16141238a8c883b24b449280eb043e162c17880d1018e27a411d82f10e1e284c35980491102428a09aca09055503ae2c582f101a205540638a231146212450a86ed03de051453c80eb00922d8409686b3137a295a075c2f10b16034442488a3018e42641c181552136285437681ef028a29e409b8a23088e03ac52b87fd0f62205485240eb826a1acc1038a6303024ea407581d883df11f420e81ee936b031c0618a0e8d0f0bc44cd80c3195119f634389c48b971e4433e42ed85da172c63f46878d0e012c9ea49b1a1e24e1c2ca935093573bac4e748458f6e21124d1d1d9036240fa139c2730e49109698c93250a42406a20dc41b084a2a2a4d0c8f7107225a24cec13f1499266e06280c707cd0b661b182d8932348f4131823b212d259654b821914810ed61da89b292a32a3410c8a44929727a410c8a2e89fb183427e49079ca2031465049038d8a51ea08cc443023122d620186291169234e44f85252095227e348889d0a76148c81c489d8a7e14f446946918d2253e42a0852b26f920962ac9526847b1b3411e461b885e186a1e7c48f13210e361e7838d089904ae316812a8e6b498c55894de8e0b4ad4962864d23fd1af6952827f1139185e2318ea880431af430b882500411b9e98f93370b22437235ec6170d7a14cc28d90388d7b40b429393528d331c8c93985b08c3b1b3ca3545db92ca227a2ecc20d003d174e2e995752015174e39a85370a564b6a229d1f908a64bb42a092ee88a714ac2969302838b511c0e24433a9ba1af21f3ca1d07ce30a43858453019610cc2f884da886703a42194453943a10cc1f38c290966114c5c483090a9603a2229c19d143a10cc4ec83e7185256742868c5f0e2e035c42a94810fde059c53b83170492318c31f85d318ce19a419e872909f22024304443398ba10cc1128b8888670f9c61484b3143a1c2c0f3871506124f5c0ff81790a9603541f887a11a1221a445c882718d6114c37a895887cf0f9c1098c5c87cf07c421983e7171110ce50e84331a4203a2219ca1d067a17621f3c20d185103a650e8c650bb60f9c6148a7701d10f9e50e84b918be319c342959d062e129438a816718c2446462d86e518b2216420b8387120626844a8899b07ce10cc53b849b1b25176e6338c650d322e222ecc94b01d3315c50e820d171203a40c98c6a81d3319441b86e7143a12e462f8695093e0794384940329024de462c87ef18c6318407487050bb215f42e88997133a268c50b8907120618742fa81f518ce04dc0b386ab0bb618c433b494b94ee287234cca1d0d324de4630469998c61c042fb8a1d032631ac373889313b22154a4087ef14ee315c2be869912c6265c2db46998e0217dc34c8a1d03ca30a4ace81670ca626c446785b6802b0de400a48fb94ce081c54648f993de081c53f48d593f6081c5324865946e081c50e41af835e081c50e823b13f51e2e20f8a3c8ee727a43b4c207144d1d065348207141d11664e18207131d107647d88f9125e) (q (ReplayFast.packedGroup 6 0x50da212c4250175124632b857b017512262c98e9688cb27cc2e0859d1e5d0eb61d680ba88bb140c05d404980922a62228c3e704322a9217ec4af286a10ac4c583d11df50bb60ce82ec85f7470c0d89022859b0b3417e909f05f643d217ec2f905fa49a221bc67f0d7e214c0af8ab301b2478a216c437086210b420f8bf0886f186c5dc4425884a281480b8527262d10465228411149d10162bc869101750ffe37390d30b1e435a010c575004202ea1a5c60901750c5e44c807f062e15fca3d431789220ffc18b8437095624549d4818101663bdc1a580f287ff226403f857f05550c5e44c807e8607138c05d41f5816a13520b3c5ed288503964f487cb07ce27ec11d847d002a0b7c1968b6106ba051c54b889306061284072843b08ca150c5578a6b093e0c5c03c8117122224a4480893311e610140b3818703ea1c0c1dd4317802a29ac3e583e7060610ec1968815062e03d42b5915a860727a44fd823b08fa0cb403d89bf03a62a341138302862f005419687cb062e2d840f88ee7102a02ec3b981af0f6244ca1e2ca3d1452134452a4317a8060292074c69f0177161c05d8a570e12117406b858101d2114472686ef1126078c06a87ef091211cc1e287291c861bc42eb8e471c8a15f41ff83171c910ffe2fb83fe8913161c05d8a5709124de472144898176161c2c083f12b1219a4724868110aa059c52b870908a2393407481e309121c9c3788e471c8a17dc2be870109b112262c380bb14ae1c2422e858101aa162c32c83f12b1219a4724868110aa059c0f380e908a23934377889303c61c7c36f8e450bea26ba228c5870176295c38486f511da12247218581078a1174393958901aa0fc434080d70cb2175c0b387ef10aa19a472286df1c9215f438085f50ba2114432944898b0e02ec9bc8a56876b187c37f43178b0e02ec52b87510b421b341e240bb81d202ec1da80e904320c5a1d9c489094a1c2c77887172b3a4a242bf83b2862f0c5c2c043b5843228fa18bc0bb062e007a14ed4b5092d02ee05d829d0f96500c6cc40bb853a02ec2c043439012520205dc0bb01d216b418387150a9636d41da82711b650a7605d80e903c60bc424c837909ae0e5c2c085ad06860c5c38a959d0a960eec34380d1076a059c738885304e2105c42c8ed9053a377a26bc49906f20d742c080bb094a16b41a183170a9644647068e030e5a3c8c6e444998176132c220849909ae38242c084a506861c2c2a5814b283e381c429872d0d0a1c6226bc0e90b5a081c68044998996126411d85810176132c220844505e212942d68343062e1c2c2a588530e5a052c394868701a2009442090a8893310ec1da8445017603a424c8d7904e216042d68d7a89331bc435883c48177160405d814791321234072807e8177126407480c3094a446447b848303c625a444986ef028e0d7400a838105be278c214823b03de244409b892901760f7c1da4147894a446447b89691342135c48e85ad14e203a424c80c304aa2a043e584cb1ffe10ec0a389e3076a0dac11d8859249249c492344d7893203a406187851402280c4a4892f12ce135c4f180151ffd12663e584988b0f087c0744585917201fa24bc497110221ac3894497892e4efc43a93ae892f21cc44593b68927266c64141bfaa561d143a181be88ff33d41038c7688bf4b7c5b784a915924c12205cf93034e41e21eec99b196e030c6dd41bfa872004400982a8835706ac00f40c1818206a40df42c18daa1c9206cc0d91486293c0a28a7c81b303644ce89fa83d3102c48f41ad8b2a164c8e340e98b02284c0748a13035a32cc1ad8750835b22e464d84a7142652040f481ad0a0e24149bc80250d0e0f9a0f4c0e9142506b62c08a130e0e22e464d959d13b219a42398ca90f96266c1ee40e98e1229dc63884931866079c38a86c50c5e56241f880d50a960ed49bc8caf01ae19640b3817910aa1fbc6568cab093632a43808d090bee1b942be86df0dea32cc44980e908fe1f9c4cb88cf0e9e258c16081e918be117c0d6830706d2326a074ccaf0a9632b42fb86810ca626b445c883713fa326c3c2830701d1124e0f8858088ff29dc63885c70b6e32a21dac3b51c4a2a1c2c08c8f04322fcc2d683431c6a129418383172232152c6d08e2d1bee281c71843b5843e323a1adc35b06850ca627d8bb509f1097e9ed877b037218942c184fa843b012445c89a4809320e41cb8015094e11fc548825f070e0ed454d87cb154226cc061832914ea230438889ed07e218d43658fff0296507c4138a2b009208721dac19d076911fe4608e2f0769101e3e5886486c328842148a4885ef12cc38887ff118d09663cd840684531aac0ec41d3951a098c4d940c9ab1201b4317407f818e01fc064817b9486007c93b821f14c1032603f80c905ee05ec114807f01920bdc0bd81d30556124c1f88903105105ee0e9817b06c21614238849701a2118423f86c116c204b412c93e08b0b05ec2c283e7091a53c41038a368b0b074c0bd846101a2123491e836106d64264a7881ae86c305ec0e98a2913ce03ac4f4848d29e21da20bdc1d302f628a44f380eb06c21dca24bca5101d629520bdc1d301a211840bd817f01d611fe1f28a3082f70d742468015247a0d344328aaf035e3adc23f8a6b151a05ec4fd447f85be081c2418a6714ca0e9e18083df1251) (ReplayFast.packedGroup 6 0xa5487340dd8ba21ca47d186b11dce1d3483690e301ba0c0c2c641ef828a065c1bf80d7133603441bc8381003e0864106832b185a15fc617826303de17c426d8195187605ac84684a71dad07be0528f991a460bbc7c84197810a022425c801e828b264c00f837f070213440d74123973a01fa06bc0d7003e0e0409182191899048e06b801f024608641068c3482470dfc06b801f028a021406881fb06f20e0438b870b2b3a0d6c25288c701ce086465e81970246175c2e784db0196277c65b88370afe214c7d64123832e035c00f808503de07ec070835d0246234419b419781ae007c0a2838106f21c5c0738f291f1e021408b84cf2b3a12943858ef1003e1ca45f586f102ba3f344b5857f143e065a19bc1ef06fe035c00f821907ce07ec1bc81450e2e3ca4252959d0e1603841c08217192215fc4ec84cf2c0622d412b83fb0f8907ee06b801f043232d20a2c219141d035e06b8a9303de03841bf80d714661344528847d0702279c11d82df08c224444948933066e2a24717874081af0dfc1c080d7189a0ea40a2820719ad05161c08d7f189a0dfc06884b906f2152c38b959d06b616b40bc84a503f6360479483bb2232568422e8d5b028a420206bc1ef09720dfc1bc8381011214bc38a854b0e2e56741ad85ad02f212940fd807301ae3ca41dd91192b423a3c12b861908ba32d46dc8e371cee39ec70781e30906126c41f88e08c3303447e58fa10f4607b4131885c8a5f0dfc0f780d109720de407a852f1a4a1a6c07085cf0c6641b2297c4b90c3214bc35586330e5118661038cb48a5f07bc29780dd0b9e1174a40896f101a45aa0f7c37918e607bc10c801e83df0de41bf8d91018600541c08d4d06ba081c67987150a9612946e88de322321ba46e5823b028a104c0f7458d8c32344c15383811ffe163230cc21f18710a9e15385f518710a9e153858d975a086461c42a78f96336c53f84b905da0224673861928060dac681823b08520a9c491892b128e206c2c680c3187118660c98a7e8723209c1c841b98f4206e2289d58901aa0fc4317813312b103e607284b901df03940ea8971039e03940ea81c9019e549c39485ef08f656749f6844108761bd437883bb10a603bc24b8815101e20243a3842306ae144c19285b701f212a43828b6f0e7d03be0ea81c9039e10ec07280cf0e5217bc37a83bb08821bc4429959d27da13a44fa94810f963814055880d004a1a6c2db887d01de1d622a7c8e71165033e46c86cd0c320ad406743f38e0e1ca4a8785551d3d073e0e784b901c90d5638381890a9e08f433b41cf86aa186c0e481d5039e193c23d83f30e9a1a0c348869d0d161a1c34f82130d02150a34fcc31186a309c1b78303102a4b7a34ec6970bea0c0c34e85cb23911a760f685cb21c91a4634886950d2e0c0c2fac2070be91a5e10f85428d2b472c0f690e68d231a1c9b3868b06061a362a1821318691a2e650821318711a1e34385cb18711a1e2e5821319411a0e30d83fc83f307e487246818606480c9f68a0a87fb0ff4176867f840e084c62443fd85da19fa1f9c0e503aa073c37883fd01ca1bc41aa81d5039e01041f9838a8cff334c10f8c268ceb01041c584f88cdf081c109894308f10e2e378838a8caf149428f93628ca74c44985852925ed193e0ea872901c9193630c88d885831b3c16046099a22087c61b45f5843e344a2f4d2e125de147498143b1a5be14a496d435581ca1bcc0ea897081cb0724ac480e508760aaa072c1c901ca562415541679412167a072c5e90f9603941ae836b05b22a8425184c907621ffc23384e906a9039622087cb16c20754304807f1132039491f85f50076541cab6816701a117d63e58b612132045c07e84610f4a449c2f685b71d1e0eec2d6940a81cb11043e58b610c1217d42f481cf06f200544df8263232a193484b80fd03da0392326c03b2a0e55b406891250bda4f9230dc1c92b11182622087cb039256240d745f58392562447d45e9839256243b945198a321eca2f1c5190d41139628c84e48bbf14644eb45d38a32527a285c5190a15141628c85048a8f14642f440bb8a8e02ea29bc537017514e629c80ba8a6b14d405d4089811202ea041c083017517462f180ba8b9f177c05d45cb8d2a02ea299c533017514c629880ba8a7b14f405d45c78d1a02ea2dbc68b017516d634180ba8a5b14b405d452b8a5602ea294c5290175149e29380ba8a4b149405d45238a4602ea290c5210175147e28f80ba8a3b147405d451b8a3602ea2a0c541017514fe29f80ba8a7714ec05d42ed8f6202ea157c2ed13090986157826089c7158c271459f880e0aaa219d0a10865071e0ce8bbe80b7016c2e5412b838e04aa2c9c37d0f3104ce337813288df1dc455b416588de05921dfc3bf062d0e3e1c7834c8b0f126c32742eb816a0baa0d6d1dd035a420a2c0c77109fd14be05381930775114e05d85d317ae114a20dc52f0175104620d8410843b0874105457baab217ec33a45798d2e02ea2bac0a723fa0eea2a1cd0f040e3272281d3f30e5506be0d7877289c7007c3588bd689b313644008cce89b3037406f8d4e84e71c1c1394087810e02ea26bc59f1e5d135608481031f351346a01845b862e0aac55c821f0e1e116a255d4e50e69127e0108173103d124e4578492836b077c0da801e835707640d54499a7fa))))) (q (q (q (ReplayFast.packedGroup 6 0x3f842b785ef136e007c91b81a9036647c4397919683f707bc0e58fe10ade034c91d81d50d621aac91b84cb08de12ec91c80a708ba395c18185ef1c9d07be0e58fe1136e48dc26581548397047403c80d3247615a429092392b0606860879098832f50442e941438342465a069c557054a3f840a180790a66034caea9238828f001ca6f4143854a3f849f780e78206449a069c2770c4647c42ab82a502860ae491280e72492017c48d952507c23f8429980d32472449c3308755151e465a0a2c7232491050eaae82d081cf155c39140d3859e041c7f04073a32e003c8f8406f80b24de4006c37f07020d7400a80d7072e039c0a1814700de08bc16f82e105c601cc0f783e71d1a28f41e2826312a6255c4a38927001901ce00a806f05be0512037c38106f20dfc02c80d301ae0e5c0a380e700de07bc0cb843b028603d41b687a880df051c06980d7072e01641bf8379070201cc0378197a8ea2d845c88257056217b4794808906da3b8a037c38106fe016493b801501a6035c0a18aaf028e0de41cb8197137e09b4037826f2aa6509c22a87a50bda204c044956f1fd9065e4328839090223ec24d88e080e7051c0a180d7072e0dfc1bc838100e6065c0f181d3044e3c6408795151d71065e0a380d301ae1204449801506fe065c51e8e8d09360c9a0cbc1470286034c06b8481112600541bc835d032e074c546849b070e104c1ef915d124224a449a82a1122203ec10b419780b20de42528be90286034c06b8481112600541ae80c3060224a449883df11fa0f5453d86f70e220324267878111fe39ac27a41478286039c06980d70902224c00a837f07020d7451482df028e07bc4f48a2503c6030c1d3414787021dca0a1c381028e1dcc00a838106fe051c51482df01ce034c06b839711260d740f789e9096216bc0f186ef0186126c8ae8143126a254c423414781ce035c069801500b249dc1bf83790702065c2d683bb028e07bc41c81ca83df0de41c0839a83970e5c21480730962098c42c92a524e21f520a3c397028d065e06b823b028b0dfc432413d92da526c28540e78e56129406b839706fe0de41c084cf069a1c443178e6b09820c14073944081af0de41c080d7027a15fc39584a50e220fc4b01862f099e5624463851701ce277c50f8404827b035c06e8a4e81af0dfca0189fb14aa23540618059002a49dc2678379094a2fa41c08a2d0e220fc406a87811c5e27b473587a10fee16cc545945904c62acc85d40d387020de402c927712ca01fc1cd8214815704f41f340598156005406b837f01a60164268801f12ca08641f3874f1385037610c89fa80b3034c055805901ae0dfc1bc838101ba00544cd80d106ba051400f821902760f9a0a2c01506ba0e6c0398145028f13041a64145827628a451e878b11d504ee791874f1072263206ec0ab00b201fc54b82191c5e007a069c05906fe0982055c059094a0dfc06b899b01a20de41c0835d06b602ac0698beb0de203740a2813b0ba2021c00f911903f505164cd8fa30ba204ee25c801f04320f9c6218c5505be218c78740dd80b2034c06b837f01a2266c05584a50e163bc4ace871703ce0de41c081971f46174426d84b901ba3e5c09d8f9f0752163c7ce824d09820c3a06ec05901ae034c1bf80d1133602ac0cb8fa30ba212e426d872917d612943858ef12b3a1c5c1bc838101ba07bca20856308f9037625281e709820fbc23b80b329b1034e267805881571c5c1bc8381015617c41e940abab3a0e0438b83790e52072c073405986fe035c06883790702034c0a380ab01ba0cdc0a2899b09b209fc8308059017a205a0a2c14701ba0cdc05580d306fe035c4cd80d106f20e042f884d9014a4184a018b6081bb051c31980d306fe035c4cd80d106f20e0406e811d00f2051412d840d0efa43f443f9102828b3ac40a240dd8156051c1bf80d7133603441c08fa301ba1742055c14706fe035c4cd80d106f20e040cb832b027602ac7cf83a91f3a1eac19f8fad08fe3e8c085858f1f2209347588d0c88ff204c07a8fa91f22226c12e43a99f3e11f440a85f11f4e0a2428f83a91f3111f67cf8fa30b1e3ea44088fa700420a242738f9881570e041bf832b028e2d84a01837f07022d842bf80ab0e7a02942f884db14310cae0a3819701a60dfc06b899b01a23e5c195833786f20e0449d84b91dcd0cae069837f01a2051ca13863300f1051e1ae837f01ae034c395845910ca051c37e821481a70dfc06880d706f20e0406980f504fe52043b9427f89b2266c406906d0bba313c1038cd883f71d644fc4145823a040c83640dd8972007c10c820d184d034e1bf80d7133603441bc8381028a065c0fd80d3066e02941958fa7101a09fc07a8fab1f323e4406e85c90753139c7d0433781ae0dfc068899b028a065c0fd80d30be20cdc2ee80dd81ba07ec00f8379043231d219bcfa321fa09fc14a90b321ae13a44ec40d3832e0dfc06b899b01a20e0440a88110656034c7d18fa90b1e3e7c2b18728865702942e88fa283f705140fd880b290107ee0a284b9032e0dfc06b899b01a20e040fd80f905da3e9a0fdc0d7028a12e42e8837f1336065c06e80d106f20d740f781fb0d620bb450d888f220907ee23f874d060607ea0f7cf9d052a3e9a06ec14507020de406b837f01a2266c0cb81ef097218cc06e41fba1a6) (ReplayFast.packedGroup 6 0x3814030852b202621bc80a4061a5ea21bc97b402d8f3a00b4aea953900fa015e039853711024b9a016c00104ee0b3c15c802d1fe6015c802841b20124fbc0308fb280e722048094061859e0ae47f98277101e202480790110f22016c19a945080af3a643ce805700e6220443a901300c24052039c0570f3a01ca02bd58327de20244078f9b1f66404480782411396016a016c2b9059e09dc29b853d000200ac3ce888110ea00b402b92dd25ce4ba47a693ef0ede209c4078671228a4b8c404876525ca03ec02d90c1122e242c1219499072e0bc44288663286e135c7a140578f3a015c98092ff1ea20184039c3d1020101863358047103a22a412f405780aa0004015822b2b064fbc404880f00ae432c86790d120ca43343e095810a1a016c3c8833520fa423c48b8919024e27342a280db0fe9015e9f7879d01f6454c77491510ce202dc12f402da51a4a44ac193ef215603ec89e4001800248fc0308fe1005a150429e852b0a6e490403c923b2472560c9f7909901f6449a016c0611fc2000491f81bd000248fc02b808b24821e6c0308fe1000248fc048923b005a007c44092470ede209c05085ed0462160c68e80728123022c920806101a63f82045c0010f5a4f42039c82710960d040114061811601cc2b3806080e7022c00080730ab64f42039c1432476022c071810b012201e409e92450b7614144be899f247201cc91b809b01c601e404585470b2227fc44a90988287000404580e3247e0784602413da476000404580e30ae2042c91c809100f248fc4019243027a491c444886f04ea48dc924896d09d2526c91280630a1504f691c80e300f2000404585711006490c2c787632476042c048923f0ede1ca44478875246e49242748023244a181c031813d09c9042e000923f0f261e5c924922509d23012072c7070fb5038e045856d00c1022e000923f01c648ec29485230a3a490403c92390cbe17bc04582cf01ca0292073c7071e5d038e03e8001247e1e743d3924110f24922058c73900f90246000809127a1026e04c80f88123000491f868f0b6e1a14321809b01c6156c2b3856d012248ec03c86450c8e49248f8879b016229f400f86f7021502c60e49237022e055484c87cb1ad1026e000923f0b6e190c0a180e7013647c4323923b0ab602c47f0409b8002026c7f0856d0e51050e000923f0b6e1a3c00f80011545038e0308001247e1a3c2db86850c86038c53e801f09de1bdc073879b028647c4085c10b1809050e0308001247e16dc7f0864701a648ea085d45f07f63e1c31b40e7800248fc3219249296619148f88aa92475038e0308fe10c8602c6016923b01c602c491c40e3805a48ec000923f0a6e034e2a98650813700b428b923a805b000491f852b005a48e4328855f00c1022e91b80738002223c91f406180024f42011c8270046253a02bc875249100b6000850100f613842b985f1005a015c0ce806112da25dc46e808b0002140403d84e10aee48fca4d924f24921e6c13b857300ae2024407924524861e3c3b187c10a16190c32391f10806489411682870fa648dc411945c80c30004280807b09c215dc91f8787248e1dbc2b9802d101e490c3b185df0c0e21d4924882713e2008e18b88508003034c92080e3000215ac2a8855d1fc248ec91c878900ae1d740118061033a0b6ca9f81a080c3008c07180010ad63f842a8923b00ae157491c80d324820184016875d05b6007c46b858b032d018608781030362069c84c8073224d008e0f780e3000215ac7f080d324820a7c91b89bb04ee143c07340018002050a007c0f501e601b4ace40018046038c00786a90d6a01e406992410aca15640489239247601943ae878900c20e8c28c909913a6274444a80ad282203dc15b9225000225fa030c0e3001e1aa404886b500f209dc44a81172131008e91b80d3111a4902007c0e3001e48ec2ac8142801f051491c807901a61404010809b0122003c08b9099007622540ea923702aa1f2ca83400f80ca034c92087890eba038c13b8099012e042c4e989d1282203dc5de9099015a008c00083db248a3e3c17a832d04ca4892000cbbd213200040308063291e47c4912858b001e0adc00f9197036648da085c27701a649043c4875d0a32038a04dc14501a648e403c80e32482190c085827703961e2428585050002177404d41cb81c6034c92087890eba26040d0c9d50a31042e0a280d30a02008491c80790342042c89341a181c61ab432180d324821e2444a9099177a232c4b680632936489428286290b7649120a2c0e30aca050e3288fe081c7034c9208143028a01e4292853f01c505160d09239028a050c06992410b4e42640878fe103aa44d20d0c14301a6490429c851f01c73f8491d81d501c505160a181451fc207540699241034248e428f923b01c7038c93641a1828605147f081d5246e034c920954f110e491a0a2c0d3248214b429c853f247648e403c8ed5248e034c920886d0289050e069924103f63f84296923b039607ec06992411fc214fc03c85392472050c2d381a08287034c92081fb1fc214e491c801f2b2a050a0fdc0d3248207ec91c954f10fe491a0fdc0d32482147c91d80e303df492406988732481072e14d91f081a7034c91d81cb1fc215bc0f781fb00f2146c91c846f00821ac4351959b012107ee0fd81ef0396)) (q (ReplayFast.packedGroup 6 0xd74059950705ca01b422387e903d5047e01d8e8e81cb02b4059808d00ae0d7408f80f90076027c066806900ce17bc072810d039628342db80a683971a243fc831e81cb019c03480e522e645048ac91230b9e072a072c06b0336019c03481df224245ac28e864722c2029c072846e83bf148c2e7911f227e45540e5c28107ae359a0cdc19b039645d4291916e839714ec294916a833745cc8b6852522f5054e0a9916322da147c8bd415382a6457c29a916e82a714742949164823f0424056808d02a6047c0cd85ef019a072c0ecc1d90a6e14ac2a0915f122645920ecd1630a7214848bd891322d9072eac180bf0e7250dc0e5917b0a5a45b20e5c52b0a8245ba0cdd1730a6e14ac2a0916122d657548ba4153811a3eec05680b300ae0d7409084bd1f7217bc09e80d1019a054c1728fb71e62147423183231f6902ce056808d06ba046c0848115024206f40fa80b30336076411381df1f72133422081cb042e17bc066422781f200ec74441d984623e420cdc0b3037a048408a8109023602340cd8f9120de41b407c856d29fe419a0cdc0ad0236042409080b306ba090411540b38166053e25c80ac816702b40fa808d029e015c07880b301ea128ca66940b294a06f408a811b06ba4fb42158073289607647d085ef033614741948f9e83eb015c04680ad03ea0d7407a94a52816128c9f98c0902c507d60fa81bd02420454084811b015a0d74113822f048306f41ae823181f2132a117cf9104573ee42f594e301a1089e09081150212046c056835d011a4ef47c88fb9099a085c2658441039717bc40781cb01a1085e7de85290a6a3edc7da86310cd620620fac35d0026001c0fa913102c50856105910521e61474873420b8416439428f90f0841714a429a90e083f752d436e41f5815a023460441e185b228ac1b58aa083a3094c53741a187ce0dac4f440ad86ba015c04d81a1080d023602b808d0d6a0aac04686b503a1023604680ad03a31f2c02b835d10ca06861b58fff0ee502b6046835d015a075426540ad82420454084811b011a1aac358805706ba02b40d081d10bde07847c8940b129a13e40f7cfa10a3e3e7a0f0c8b7019a1374a1c8fb50a3e3eda0e8d44b1f722084335849e815b0d0ca258fb901ea02b41b983c083972414245846d0fad06867de8fa70342410a0dec35d1ffd0236046809b0d621aac02b80db02420454084811b037a3e447dc88b70bde3ed40e0c30301c506f605380b7129a117481a8fa1034317bc26e4197a066146c81f4191a6ca4e0c2909048829740f428d9046828726a43fb8508827b52bc103810b98920d9c63740d3a4e60082046c35d03a20754046809b0d621aac08580d3028605142e6809f1d1e004409e835d0c26532c38f871d0d2617bc30a884a828b29dc6c7414386ba0f344718983055a050c30994cb0e3a0514231848f06a5051647183cb08d6153c0e04143879a00fc04f813da6f20332085c09b0d561ac404680570212045409083fd02164ff4429953920ba4fb4ab690708217029c9f6810b10b6417405b95272ada1174835410ba2ee41dc2f7847a81a7026c04680d320ba363a069ca770137015c155408d80ae0aac04d808d0d56029c358805701ee0af406940f788ba02da071c6970d19036e2fa868a81a7045408484bd01a641ac45b915e81a7034c2fa83030bde1a5a069cca1060617bc2a140b78c12084c05b408d81361aac053808d03aa015ca1c81090242455c8b5845d096e182405bc207193d026e02b8a7701e9015e045893900ad00b622e802d1cad015e04580571412026c38b84b9276a0f4a04dc09b011602dc04c9527022a12f404580b70132026c02b870b12f21c5450483f109665624459854b0e5239aca0f81910fee201401288090b260fd41c8863d2216444429490f6816f015c3858979141202dc1b4836f1172355205bc08b039e282402b8715137e1c2c4bc809b077611cc0698c6f1baa352406280b70be2375c23d952708ba435414090b081a7015c1b38c490e1611cc6b780c512f2026c1dd808b141235c407080b70be211eca93845d07a641aa05bc72900ad026e02b808b14124e547948065013612e404f409b80ae022c0c18099019d024622180f88117015c3858a0903ce022c05b809b088602440c1939503b23ca47c7806102c5024605b80570e1625e41dd84b9052618bc0568090816f022c02b870b0966052a04dc0570e1611cc4bc808b0e2a282425c85c30d9a16841dd809b060e0344048409b8e16079c6c78447091e0fc425984d30a9d022e02b835d0996022c053870b1412079c25c93790966152c2898e6b28961c7c048c5b700e5022e355940480e7046c08a8fa480c31bc42fd88df03ea1b7a02bca0900ae1f2c11c89c880b738bc03f405794120d7444b8f0b094a505402b83630093012410540579412225c1ae8aa11ffe0b62016c3031c9d00ae016805704ee0b3c15c80610002203c0158ff3200e403c03187970a3a1d9480287712b0620247cd901105fe0904484890d01ee277402d8265068e3ecc196858b01aa3ac427d402b901e0004015852b0a6e4bc496d87652b062024166832521864bcca4c890d13ba266c1a3406180c2402429592ea80c3148c29e900680af015c07c80a480af015ca9c879b00c214ac43a92f680c3015ca9c879b10ea405202bc0570ee2) (q (ReplayFast.packedGroup 6 0x422ca0b80c92b120fbc2a68ddc812f38bc52188c913d210c403781a101a2118404b8435217d02161db8a97052223240d083e713d238bc521808500de054405580dd13f508ae03784ca825b1f2c1fc8a6b1386037c1f3806f0942140c4fd8839136603d41b1874f141e04b421c8f732286119c44688770fba45348a987bb064104b61f384a10a0627ec4f481a1047604b421d872a844f01bc52f41df8822077c5304223818629aa110c85301b2057c55991c2842f214c06c815f1566422408a91b683eb1c4425981e7003e07d410b8f2f14122fa210bc4b303ea085c06bc3970e1e035ca23421783ea007c561871100de51fc21b81b7109d07d60fa8181158107d652081d7a6f2007a0c0c01f26f205fe03781d71536129c0bf9447149d05fe3e58aa505be0604522817f148212144498995148e007c1cb83871072105c66a8aa703ce1c441f880d5148627d4a8287fb03c609c443483df14fa20ac4a286f70dbe0d941d541d7894606045228995148e282455394470a2a293a0c0c7cb148e01bc0a88a4f154a290c06184cb087228bc12a8a7d149e2a9400f827704763cf41b5806f000104b6000812d16c20ac4a069013053e4c3a0bfd277003d05ae0f38495044104ee805852125bd0486295851d200903ae2f483b10a3e14d497640c7809217ca02cc05901d602b408a8121003e1cac10c84a5282a25940b580c70be604ea0b5ca0f138615f439584a5279e1f2c0fa40eb80b205ac00f872b043212944e18a0f282a15f42ee896502fe03ac9e787cb08c207d20bfc16b003e08644e18a0f0bba1cac02c85f3010e40243178249138105ae02c87cb01a211840b585f3218a17942e78a9282d7012407580992895016e075804902fe0314a3d82ab043e02b40b5833901a228c42ee90c506ee0dec3a7805a81d706040638049157e0aac0bf80eb03ae087c06283390bba28243538abb09661c4431787e11cd642ca075c0eb03d728541558e2f0b0903ae0bf80eb02aa02b410f80c5067207840e585dd088e4b4c86b8167019a0c6418d8315098e539c8ab4181a8f6031e024806f030201fc063807f094202b43e5843b27e6034423090bf06c2073e2469220830301bc0248899030202b43e584d101a211840e781eb219e214c35990c710ea20842d190d083d701bc05687cb08c2073c44d90ca839f134405688991d6621348678ab311021acc863418180de012409dc72b094a0714063c01f0432270c50785dd12960214063815120123b343e58461012d037611d800081572e441588b611de5025e06e80851f363d6c7b28b6120fa1b040554049839e01bc0c080970be217b40f587cb02264f0c265843b00fe085c22c8a93146a282409d8048842f132c21d807f27861f2c11189e7042e28a2111c7cb01a2118426580f909aa419421d807f2786088c10b8a510e821b041248256844701fc07c859f14aa03541f895890d8a1f8441c88090ff6517c14542178e9e1bf40248a09035d07d64fd829907cd07ae089801f0432252c4fd87cb27860f9c11d89c3141e1bf454b41cf8302025c2f885ed28f62afc155817f039e285406281f509a2123c0f587f3080107ae35381ea83eb05fc50a80c505562afca3d80eb03c2059c0f5cabb09661c4426789ed1cd642aa0f0c24728f5073e2f88097030251ec15581cf14120aac55f837b099e38bc06482dd1175073e10f947b039e04d41bd82ab157e51ec2598711099e38bc7358d591176074c855810f1de9075e18b8ab8839728c40758a58830317c42f681cb03ae116c0f0889900fe51ec155809904d610f40c093a883c3075c0e585f10bda07842cd821f157107862f8813503af01bc1cc806f03961ef404b85f10bda01fc44c8cdf01a21184864888d111621fc43990bf218e433c0eb90d083971f2c0e541d790e21154352943e830306047c78f2903ad077e2088a85082a292a0e5c5f128f605ae11c82aa818f02b400f82190e560c1c0d040978be202b4a3d85f1012e17b4056801f28fe1c444c940978be2072c3ff80970f96078204bc1cb0bda17c4056801f06ba025c44c84c50872031a04bc1cb0be2337c3ff80ad00920d8c04b829108a1025e2f885ed015a007c04b82191385025e2f880ad12a217c43ff81cb19be012407085ed03be0d8c1f88855015a007c2eb87ef01ba1fdc404835d02d60eec228848b012d05ae0b5870106e21a3c45f409793da0fc466f84a70bda00a441a818b0b26092c06682d5012e13aa0efc5f1039617b43ff81df0f960a8a0efc0ad0bb1072e2f880ad28f5053e8a48f54828b04848ef410b828a11c200dc0570396006c0858219029d072e02b8a7728f5053e5dd836717a904f665083031939047e40c899b004901b60a780ad0166023402b835d00da046c0848115097a04f40e585ef03be01cc7c8940b023e03947cf93ef0a6a3e9a08fc1150212046c7c885ef06ba047ca3784fb064a1ce43b88ccd14a60a1433f41dfa7da1be4837906b0a521474838865f20d1072ea6593ed289504460888105039614dc0ef93ef20d1072e088952f21ca4fbc0e541df822214dc29590e083971484878411f8bde27ca07fc0ff020a0d7476780ff0a56044483540ff86ba3b3c07280ff1f6e14747da40e59f3e3e8428e8fa480db015c07284dd01ca015ca0580e5011a047c11180e500ae023408f94cd01ea) (ReplayFast.packedGroup 6 0x2afc00b8375006a123c0f383af06ea18bc064878129cd00d60428abb134a123c1788a5d002a078c0f38159072e0674303830b2696469c0f690ad06360c549518eb5244e0f1c3b28831006a09141c2846b1212243c18488e914da053442c85f902da083c3ea858712a60fb417187d90f06166200bc001055608e455f848f002a087c04288bb0136005c38884b30e1e10046ac8eed1349005e000809100460aac11c8abf091e005410f80851176079c0ac809b0e2212cc38784011ab2269455d83e31dea0c4408e80890092005a000c2ab0002021403f88990472217a02dc54125dd000614c800101360bc451181e100b61fa40aa844714962a1403f883911320ba474d809715760aac0f383f101aa27b42598179072a1e8477692a52b0e133c2d9405b888e288c0aa805b05da0aac0b38abb063a580c4f692a080b7016c00a40018532026c01188a303963cf400081350705035e06b8131154d035e00f8023018e068c5208ac101ae1f2c55240d7803e008c06381a31482224c0f28485132a037c45c8a6102fe2e74253825301ae346c5228a9b149e1fbc24e836328c506de79e800082f305e42dc414f8386053a0cdc70d11bd063e9909347268213f48e1417ba6da4e2c28f93ae82d74ca4237931682cb01bc26f959c82c701bc26441238d56033a08cc99b1b72030c65a40c7823229dc0634119818e17bc08c9481032601bc25387cb004a511c0918d210bb1048e2f7849300de07c407a820707ba04544cd80fd197a20fc4299150823307c406380f50bde01245c38d2101b6084c1038291016e0994308813d0dca15f409184790e9e0f9c0b186e302321aac343916282c711e444981f101b6079463f883f02a2029c355868710a646020a8c5f70b6a176a091cd2100921bd43a988d9023325bc053845d22bd031e1038014810b008c0c78e2f03c2021410c8180815f01bc9ec404f8d6a075a011c0230556129c0379447009e226408c83bb0046005446a88f90b3e081c1118254809f01fc027822703c1013e091804f0f96296a027c0c700fe048c011804f1476296c03781511566214c1fc898713c2037c54c80f506c64542027c4ad10c204640118317046e05942a487ff01ea0db40b1816b02f61f943ef8233100e0c841c988b10da6013c417945b03d202bc35c8101039e02640e5417b904200340f0416baa561adc0cd41639016297c0f040c780fe0124063816324ee07820b1c1190d6e01fc09188612a5629cc1dd8a5b13c216d4037815108ba2acc429938a824701fc25a81e08233048c3878119094e04ce03794468233226408c870d12ba51fc427805900de214c5598023036e10dc07a80ad06da454208cc2ab0047008c00c81e08047046403f88990046006422481df0441008e00c870f004504c60bd81f4804756240bc80190c5e56240f0807f1132046438884b303ce0fc4504824907d604c44fa84d31cd6058c0b5821706fa580c1898023157d0466317958909660efc00c81e707e2035409982f7016a098408c8299843e005200cc4b300de0a64a238018853349dc02c401994121c44a3f806f09660bdc73580090032568410bc0151566214c10b80ad0661008e20c807f1132008c55984470d7a4952149c6f10d5e18b430f862b2a05098638886de84b7096c13042918426150a145c219044a3272143c09306910a1623185e085034b8c978851d260905269b4927d270e45f40a492c084eb49a47f6852124bd09c613a8270807300e4276427f84ba22e4308427584ea40c428e903c84eb14ac29b935884e34db49c5852120a109be96792d10a3a4b52135d14b228a14748a3426599de081c637426184c24d8209dc13b25d9098e3ca8662805700ac22f90c684c34dfc290904484bf0f946d3425b84b6146c293902e84b74d54299903a84af13fc31381138e72044c008943684970e342274247a09a149c9c3414b82964e04823852126c509069d0853320a908ee2988539208908c61f387d1193908be20e8c8a8413082411785290a5a4132117d03b0a824e1a10ed03f0a724d6a104d055275614ac9c741eb83a64134817853520a9074e0e993690a824dc20e9c5390a6e4eaa0e8c1d12076413428e902e83a307449b4852b26a9074629b8521270d0686299853d26d105be79d83cd296a1efa0a5c14b26b2149c818414b8a66052a096d339204a149c998411f8dce12241ff41138e7613cc2c440e1881606c40cf8f9481bb03740d8819f1fb903761a8919281b3153c45840c581b213dc3bd874d29ba1dfc4b580870ba2411c82283b900f2226c062899b074a082464540d9833a03644b58225055e01bca6e8bd70866047a055c913053a50da04bc21d1531005600a81eb28f50056037811313f64f0c54b84a7002a26cc04b8a8d0f960f9c2658363015611144f48ed703a63cdc1af40ab802a26cc3e583e706c6044c4fd93c3152e290c055872a802b038400a80e1090203744fd40e1812e01fa00ac01506e60f9a00ac015141229aa00ac32d002a128c1068a4327e627ec0708fff13d1038641c8097151a105c24e8893065a0054251823b02de074206ec32d002a20ca055c06f0902224c04b8a8d09360e1c388947f13860fc43f787f70e9e1b0c0708855292e283c2e78937036e255441a837114dd025e1138085025a2a5a042ce2f03ce128404280970916)))) (q (q (ReplayFast.packedGroup 6 0xc04a803b007a09140ed807b013e46ec8dc91bd054a14d48df409f8c86027c3d6816b0ce602ec98d8879264502ee27e90d901fa4fb48ac409f813e19cc98b816f264d027e04f9317054a4c7204fc643013e0a94139409f82d64cec318860d03ae036a03dc17f01f2000c01e81db048a00ec04a8b9d007e175c034808f039e01ec321819d013e190433982a5029e05f405d813702e2515c13d8c4718a20f6430693b082e305c40f6860d220904de27e813703da21ec8864137852a31441818213189902ee05d829511224ab40fc813726dd02ee9ba80bb0d2a4abc4c483d9042105f60c38295031214d48e6817d235106268f291ad02fb0f640be4187a3d246bc1ec827b02fb33441038c46829f05f40a79199234214d48cf414fa8ae07b40a7417da146429429a909c829f05f40c3925d029e49820c3c5350c1a4a1c1ec8c9482fb49ec940814f851204de1ec8c46813f03e401e8245007602545ce803f0bae01a404781cf02fe01ec04f8747026e053c932919b02df183406382a6829f073c0bf80f900d2023c04a803d173a091404f874702de46ac13d817d029e311c1d0825507b2475c4f891d882fb47442e5817082df0e7c0e7817f00f603e4034808f0bae025401d803f007a2e74122809f0e8e04dc0b7814f03da43c43068171840e0a9a0b7c27b051a2054947414f81f200f401f8095039e05fc622825502dd04de3d691c521c2495c05d92a903da0e7c4c4827b042231141ec8255079a27c49ad409f81f200f4122803b012a2e7401f8069011e05fc04f820b1122474493281ed052a031c613409fa6a64e148e990f30c1a07b4628841f1929000e03480f902fe190c0ce809f0aaa15b409b81c302d605c49a9938523a6183401b85e313725044a2285df0ed6053c3b1926711de4e3c1cb8345000643ca0b8c19d0c8605fc07c8069038622340b5d317264e4ca427e91ba829f053c9a987672721053e3ae875b26b104de04f817f05b5023e0e7817f02da07842fd87db0c720af40a7809e80d3073c0bf806903c21f6c0c44069808201a43bf8171053901a623781cf05ee010407c807b011e499c926816b173a0a3c747809f0dd605f40fe806923ea48a40f98289026d05ae0e7817f05ee11bc047926724ca09243e4888524d5023e0e7817f05ee138407c808f264e05ac0c382490f922214997418789c205fc17b80f902d64c9c0208e8f0a76455499288b701fa4352047c46f039e0bdc0208305011e2e741478e8f013e05f40fe916f00d2482c0f992b704f604de1eb8cd0811f0c1409b846f039e05fc17b80f9011e158412482d9047a1f240e18187156a0f349c891d306024ada182c891026f11bc0bf82f700824e1409b91d10386171411e856127b60c1209bc1cf02fe0bdc2379385008203e409b8e8904921f24182c88727150c061cf827b0c1d0bde020806b073909a62a2891704d10b5e8bd82a522d90a3e0048011013d063e98d8529262d05ee0c7888f02f509e612787bb05ad0036006828f04f2400217ac775129d0ba62fd82bc80ef01dc440874a827b036c09e83030d2d0b8e2e580da859b073c31241fb80fa0ad40fd4123833617ec0e182cc8003048c00042e19aee00020b2c16500010b7e6908000850f0a1c00042dda46a0002114c22900010a4e1498000809f013c00042db87e6000216cc3550001033e067800085a31934000414382860002166c38b00010b0633a8000857b236c00040e781ce0002030c06100010ac64b88000801f003c00042af89c60002156c3b300010aae160800084e709cc00042a386520002150c67d000105de0bb8000853f1a64000429d8956000214cc61d000108f611e800085232364000426d89720002132c5b1000109864b7800084ab25e4000425389b60002124c8430001032e0658000848b215c000423993b2000211bc511000108ce5088000804b00940004227a7aa0002111d59d0001088619f800082e305c400042178e2e0002109c4730001083e2a580008403130c00041f597d600020f8d453000107a649e8000817302e400041e5a0ba00020f1d37900010786931800083bf08040004193832600020ebd4810001073e383800083971c7400041b78d4600020d7c6b10001068e357800082ff1aac00041798d5200020b6c6f10001059e35a800082af1c2400041558e1600020a6c5ef000104ee3938000826b1c9400041318e420002090c71f0001037e37a800081af1bcc00040c98e520002061c0c325be14e480540c38a8214d480240ad8f3a55741e88356813711745fd40979172306a048c73929bd0216292852d209101fe19e800080b34674000403594ee0002011c507000100662bb834a802f04ec00b812125b5005e09d81210a6e401a00ac4a7038900367f682832461000600a8001001a086406b80ad0f96005c01194030996016422281af036d005e00a821901ae00040068f0b1412006438880c92b1205e41f880591ffe18d426587491056055a000d47b0046000415580351fea192c0118001006a3fd42218015043e005c51880c3055605545368a0913ee3cb419c845d21a900d60008015043e005c51880c30556021445d809b157e1c3c5368a0907d2269455d83832aa609b477680911dea047404480492521005e15584b30002008c15580851176005410f8155062e23d424388930472) (q (ReplayFast.packedGroup 6 0x1404881290aea192490e40918066190c0e786df0cda48741f0805f12365494578886f23ce56049dd4053810a014c032408580ca053401893710f3a0f448b38051020e4d82032c03100a200cc03c93710f3a5524aa583d122ce02149b080650341021640a810525c501e64e381cf00f20a8c0048007286e1ed439c84f70c4a0a82032c17f00ca007a028c031205e41543b8879d00a6014427d405381ae1dc401995491226073c00394df036e039c2ce8130806300cc3d68053205e00c4826853b208a021482d95811fa2030c06b859d013a557400290010122190c0e784650dbe08d433688f11fb9030e3bd820509f6002400389c70f6a0b3204ec0d70b3a098a048c575025219247ee4085806222148264031810a199c018959501ba0272018c085036e17047f6875f0cce3f7433280050cb6073c3d680330b563ea4aae8031200208d402f89171216090c1cb886d20b6550424c4085818618ac086905a80a70214043805280f3095c7f340538a7e1504029939b00f2271c4a685a722fa03ec88340798a8214fc029939b0066073c232927d052e01e40b685fb0dbe167408984fb0012001c3da40798fe2557496088b7220e073c321803301ae167436f87950cda001490a83e100be246ca928af101f647848be804b01220f42029c53f0066027400980c50256190c0db86650cce1704002921100f24c1caae80530ebe0a5c95e83e100be245c48d890b2a4a090c5788175072e47740928760825700cc04e8013018618ac9d3810d8e460bca061d439018654aa062c17f035e07c4a1c80c38e72051a04ec01f035e05fc4b040138242072c2ce81bd0dbe196ca1c952b0026530a042c53f0f5a074c9b08085013a053400f409d8f5a074c0bf894d0206459a042c29b00c9019e0339371205e14b49aa4067834a14e428f903a80cb48140d3902e808315943a6403f807e149429891c4807f474c28d91ca80770104032803f033a019c28f80852662562c97b810922e2566c01d811521f102160d481b3032d019e0ce8067264606a40d9819080cf562c974810922d2566c01d811521d9010603280e9033a0104042809d2b36019c8c1921b0186562c0848652818703a40d49342810b019401f819d2a9e02149cb80c3110e4cc2061c0412b1a4bdc084959b22e102160328041033a021401f852501864ce4062959b22f1030e02081a901850316ac681092601030e0cc9212810b0194aa78041007e0664042814d0e990216316887f23da067c9114065807e03a4061808500ca087428f852d20650216042903f0a7e4e0a032c0c50c5618b44d1852d00c903f60b58ad0818b0314043903e818b169400285c1116e14b47d78ff105fe03f40258fd503da0f9c0a686e3018903f629693db00cb21fc82f403f81d24ec49c9803f20ae14849ba81a70362487c09591e8807f00fc9c9819d014a03f49ba851b026e019490f80670e5e3bac8f4911303664d2416481152621019607493b1033a02940cf81a923d24d248a482c900ca4c44084918881fb03a49d880411f160664316921f033e47a201fd393033a00fc9d2851b26ea010407e921f014a566c8c481a926920434164931081fb03a49d8803f274a146c9ba8041033100fe00280e92762067405280fd26ea076c90f872f00ce06648f48eeb007e06cc8899287269207b417f82c913560f9a0edc0e927620674052819f035247a49a491490c160b24161806525964c4494382b3231103f607493b1033a029402081992b36487c8c4819f035247a49a4862d059203f408488b7219107061dd80df0ae9065e906872f23b10646903872f239903e60c881970a66149c9ad405b80b603e20dec16d039628e20d2d38f0a4241520c7c0172a9606920c4c4bd002d016e0c4852b00b5062680385292019061e7dd8333209d020627b84f90e7a1cec0058605010105f60e7816d289102060e581210012001c2c480810dbd05c636d86210f8d05be2ff86ba82d700244f5414f829e05ac298851b272105ae9ac852526e5027e04f91da829f4e8c32b9380826f4e0c9d2851f26c9048e0f382bf03fe01c44a684af1ada16fa07cd303201614b497640c3a0a64ec4296938c8177030c97093030a6e4032058c219044a31ba04fd1cf0a3e471a04cc4a9064a097a049cbd709ee1d3427c873900a21012047c44501dd000e001933b0a3a4c72001c5010a3e063a000c1cf02fe084c00080030132024c0bf84fb09f202c40914069a58e461419a93b8800300040018069011e0b2404f408f80060264049817f0176048c9da808f0306033a05dc1cf02fe084a034c0010006026403482b502fe027c0e482d0813f073c0bf809f013209540fd406b81c6036c181806a813f02640bf81cf0bf60af40e1840880d305fc03485fb057a070c0cd4069800602ec16180690306027a034c17f039e01a205dc17f0006026405d81c9019d02ee000817f0006026407580bb0cf6060c0de808e8177000c0008b9d1d920a1c04fc4cb011f000c04c817f039e0b8c06d93510606084c0714001800602640e7817f0f760b1c16793b504aa0a9403f82730002253c0e18183079a023c03540958382036a035c85305c6216c9b6400382fe01ac00180c8811f036c42d91d70c1a4e2a03dc0a104fa11d2035c17f039e019c03580698b8a1b3409a400380d2023c07c817f033a) (ReplayFast.packedGroup 6 0x363c015401182fe0ba40ac816d0bf618dc13681cf002215ec10d85a2802305fc13681cf00760954008403b85d2066c3978018802305fc174815902da17ec31b845504da073c03e9437008612440088075029a54142cb879480730d6440a8ece80530124064402783c606bc0b38041004e00a401d804709f20024102817f014e18ec01c80b7008a173c22e806526f9011e0bf80a702ce06bc01081cb0242011c05b80e301b6025422e857d0dca4d4c7b18f5f10fe0542023c1e70a2500ee0bf816704c100a6013804102fe059c03780550052034c40f402980de05fc0b381af039604840468029037e0eb2013c04102ce06bc013806f276a08ac220897b039a0884111803b01a2512c063881b0d360234867402782fe059caa4819d055e01040d780a7004e017c02881cd2b1202dc07180db0b9e1174023405f82ce009c0ab817f014e55240ce82af035e2024063826501aa22cc284858d1fd611ac231806300be0b141e4402781be07a4404880f004d0196020816700ca14b443f904680cb21fc9c0404582ce01144068ad88073059c0d7803880ab059c0d7806f007300e40f189a6808305fc0b381af03aa08ac0538055029a010441280c712721634031c0e3016e15f4372830308ba4c5c7b18f5f1106054202fc0e301b602dc42d830308ba4d6202cc14d0d36009202ac05503aa08ac0b389390b9e02da02ac17f03aa08ac0538167035e078c49c8041053e078c11580f7264a4d3c25d813c80a30084212805111062af40a540518042109444188770f76052c4a780f8809b04fc00e404786064d3a021c043008e3dfc29b8f68808f150429c8f6680873a9475185351d3900fe308821f05dd00eea71880b03ad004e009803b264a14fc994403b8a5a149c99a4033801e1aea00ec03f013d003e0d7800f0037078c00f400f801e06bc0d1816d003a055c0528b87003612cc4fb80b9099e22cc40483ac803b0864106823910aa075c0b680b90f96078c40483e7004a494c11181af036e068c11582ad05361d2401d400f834606dc0d78023029a06dc31580330c5a06bc0d180a513e6011c09981a3035e029401981b7030218ac31689f3008e08ac0e5861f02da010c03780c7120a058c23384690dbe03f400e8223042e0fdc32c80b527f2003a00ec0d10d360384012801d2a8a2062023c18109421294a6a844b032a0302021c44b045500ce316861f0c5606bc0d180a502da00cc0e58043009a27cc023844f089a092c1e784690dbe03f4028800480a7117408c4051803e089410c8231194d01360a68032808f00cc02181cb036e029c316861f0c5606bc0d180a502da007c4f982930182028c17d81c70dbe0a6c07e80051136021c7f18fc920320e9445640438396187c315816d0b7a0b744528ad108d200244f586de806f055c06c4033836e06bc0d180228027406c80c8525203d00363b895d51c0a04b2005c3cb079a123c05e40058016004c002825b001a2f5c06b9493008e00ca006c005001a010c293852b273606bc043816d036e15d422e801304b600dc31582dd012d010e0068013000a04749bf40339d2604ea006c005208a0034009825b001640ec29182470066010c0239493076a055c2d5404b841a086461b4043800a0932006c013000a096c0059545008e0932005c0050026002c81d90450a4a4152005c00b0a7e149c9c7400ba74214b49bf4005802600cc002800d0412019c021804b0016007a025c5a70096043c87a404b8a5a043c88740438242072c019819d0362010caca862d0b3a012c36f4045829a002e09081cb02fe06bc27b84f90e7a1cec004800b0551010e8f3852d23a900e60a6817f035e22dc040400d800a004c006881502364b8c29092f0801b0014009810f2b0643d429591070cc2421c0d8814d055d00160a680390026003410481d12b063ea43b8904d207627cc5eb8fed000a3814404827705720b2c82c9001201e0c9417c83e5127d00160b68005046e19142ba40398026003410481d1029a16040da40318242072c36f81bd12e61cf427b400d80260034033803120a90036006814d102a007c046900e806f15d40c0809a801b013482a8815201e00340a6833b0212010ca698fbe801b013482a8809009a415440a833b009a4154009903b00a206ec40a8037201e03745e0900120b200e413b800d1eae0b14376905a807312f449f810905e2541c7df4037a01e03740dd8bc12002416425e80132076018c8178fd1006e0cec0228275001a1dacab1893f122e0bc4a08890b0486050401c858b01a10146ac188150675012e025812e809b004c3d680670063053476a887f20b5004e00984e1006207ac026805120aa1c8c439800480a30a6c29c81210396040c0879185221e01c409194cc809b00c4009823b048100c6aa481cf0f3a0f44489823f006204ec0a680cc8063035c066402780b2229a009c06500620144aae808500a64b1c1168055002609dc1418083046a1b5c98685c1009a0cbcacc822723ce443ca958129129a49cc3318783243a4614034800507c2049c05482688027557496380330122031414d8723243a00141f0805f122e246c48595250026190c0e7865b036e2bc42d585c123ce443c9418733004e1d5c39c8243286e0e5c0b04013812200cc00993a1129a041c8c24091aaba4b1c06b8033275614f49d0859d013a))) (q (ReplayFast.packedGroup 6 0x40248121001605540f386df005600540a6801f1012203c017802d0063003c35d922b282e1fac2268f2902ba0302016c001005605543db87bb005a21143e682d30d8d00ae300802a805b05540f38001005900be0aa81e70002029431f87b70f7600b63f5807b0cba00ae2fe86ba805300a405a863b001500a6317800a802f002c25284c908ce511c0aa8ef1029a0c1c06882170446132c000801f0092005c404954b17824fe4079863f1f1e3ca405a815b2a8a00a40c7811501c900a600584a5044605540f380490002048432e86bb08ae23240074017801612942648467288e053418380d1042e088c26581e70092000400b8121053600a401380a50c7e232415b89db05d61972013c02703de3e9a014c00b042e088c0f3814d009200c407e86591031009e08a83ac802f03440aa81e7003e04d415586cd02da05dc013801707ba15e4039900a804f18fc16082fd01d6009608a8214802f3e9c7d285290a6a3e8403c8f9e802b180c0b7400b8002053400f820d002a002c406800129c62e1a005c001001500560a680010d360094005c1d7170d001e41e88391cf9001600a80070016002400287df0fc6217a002c15707e2562400080d50fee050c25f80048017001c0ab80cb009200040148179002a03541f884b3027205a440182f50016050c3bb87790042005c1e683fb2ae5005e2598001007a5224ab9400b802e001c00a83f101aa1fdc0148179009227d4005401782ae005401481790966079c24780d905ce18ea00ac009002300045c3400b83c607a43f64009800e08e40c984a703ae01bc01a804904a6078c48294fd01a227d40b288c2800f001c0ab87b90286002406a83f10fee12fc005400980022e1c0ab80070f72050c00087bd00de0052003c00100922084003806f170d001eac48049104201bc0148179000e004400b837d006a0124000800b09a618ec317878d00123c540519440802f0fc401a94ed0092205c01481790022001c410806f0fee055c0658001070618bc7c78f29009e078c0f4800b071e057424a8143000606e4145811f036606b408b907f0b1e421a008c011009220840378001170e0124410830d06320c540f2802902f2205c3fd87f702ae032c0f383f10966561c01b882d10a651dc050946d09e20332008c1e301a1001e0248821005201bc000800704020fecac48b86800f05e403780068017000445e4007800222f45c3400593be18ea001c24f118a09e2000c26d004e000c000800b101e0704001800b029a0014aa2800917ae083c00380f12b06197c2eb85b70071001600080030016552440a85b70022005c717800501ee4bb2002c017002200fc001800b102a203c0a6810b005611ec07780050eda0c9401787bf04b2108a015c0171c5e004401f85b70006002c40a8809101e053401d802b00e5005e008803f0002000c0059549102a0534036801708f603bc01640118002000c0059549102a02bc00880b3002d00fe9da82770b6e0004001800b2a922054404880f029a00d401d82c7057601040688099133626c48639107221200fc85a404180164ed401a803b05760b1c13b85b70002000caa488151012203c3d6814d05e2079419282852852179c020827f04d501060a4827f22fe0b5c8a0803f8f8211742d4403b8b6e0004001800b2a9220540a68017011600ec07a81e501fe09fc06681d91f7500ee0688111206e014c7d2402d8002000c0059549102a203c0a6828104de12ec01d86070b6a4b7c01692ec807700040019549102a053401d845d21864b6c4838595041e038a01dc0b7041e395a015c94101a20b9402e81f70fad002e000826100150046047822a8017002c001814d0056004401a80f502a604240088003006a03d4063803b01d6054c037803e8077000c005814d00570b7c3a640118016000c0a68057099e0b7c3a680ea8017002c008808b00b5004600184cf0017000400580a700de02bc059805a8017006400185b70016117481b9385006a03d443f916d271603ec3bd80bf21e1002e2db800b000600449da80b68023031c66c400b81120bb482540058f3e55ac3df83750ed9000e01380c88003073c0bf8213000205fc13681cf00fe1d347f3802b006a002c002800305c2031c02c947e800b0004136807f040a05fc5eb874d1fce00ac27c80351d6201dc0038b9d092e53bca6e82dd001642844f982d5000a22ac40b825d018e163434d88370021000e27c800729ba2f5c3a68d8f0706000c229402b82fe0ef2008cfad22161504888400ba9ba42844f984330c2e0016af3880d012500060bf81cf04aa004400088530d8a500c00282e1029a00440bf826d05c602549b383fd111a110c98d4001800a0b840a6801102fe09b4000800b017601bc14886cd0b420b8c04a936710fe4db2005c00104da00140bf80190022002c0c2850d0155002e0bf8b9d05a208a40ee87a7286e5274221806c800718c440c4001800a05fc13680010a02190c0ce80cf03860724001888302f50016170814d002209b40bf81cf1012001415280cf04aa09cc0c181c3039227c411588b308d6002c035400582fe09b4170802b101e001440a88090022073c12a8291031209cc36689f10b4209c444d81d70cde3462015c17f04da0b8440a8809101e0534008955d27de50ecaa580ad019a0b4411481dd058a52742208443064a) (q (ReplayFast.packedGroup 5 0xc966801902da21c4368843f053205dc0378009001a25ac007800b25fe00142e8400f82ae002c003813b02da000c966843f01ae006443880090e361f2c068400d828a46da003c00b000200140648023143e2e1a001c0030016003c0038001000a0fc40528855002e00543328b9d089a004c0068424800f001c00b400f802e0044003c06f0996000400294e10472005443389e4800700945ce888310ee22342078001001600140f0801d084e0e24003842f0842000c007950b0d9217449af936313e24d92003c0010035000e01281cf0426001c5ce8001003a109c1c4842d0016078401a8005110621dc446840f0b9e00a41f889ed09660f0c0c580270cd2000c3b7877b004100a613f80f522ea45e44f89176804f0fc437080d4804b00040058024803b103c1154013885a11340094015800200ca007c01500de000400581d7094e00143fd80270192007400786bb173a0712013c07d02e618c40668100803b0014000802319be00140eb806f0002007c42781e1158a1eec0af896b003900960028022802b000400a4021804200d400280070c7e173c15f827f22ea458428f916a802b0a2c00f4009845e20e436c4007804a005403780170016000400481d70472064c25386bb109e1c8c5ce8ac5038a337c3dd802710a6001c0a740278016005403780170002009400486bb03ae213c56282390e46337c3dd815f1c2a2f9c0268c84804b0054005800102da07840fa804b030100560f180148033002c0f440158002005400f40178016032200ac2250432327a005c0490002053400f8087002a133c0054015802a005c000814d003e012401380a70b8e0064aae898b129a00945b780b0804f0054005815504aa079c0a68049003200ac0c6850d004e50dc0ef8743005100ae005815503ce05340248001057e1faca3988e50c7e3ca40308679025e06aa013c0190092002c0f3814d002a055412a818d0a1a50dc3a18027005319540be80aa804f0064005818d282e01fc00585e708d608cc0249437004a079c0a680792aba009c00a815504aa005c000801f296a00a405285d5040623342244029817603a40c380b0804b002c0aa804902e654ec31840198016009c00a814d00920064012897509f100960b682b0803300040a68049003203ac3e18024804f002c40480d4802b002c3178015100a03540054015802e048400581550092079c01486df005e00b4000802b002a206401387eb04ce03b41a7865d02e20942013c049002e00a4016881902e60004090800b02aa079c36f814d0c7e3ca4a6980310c3e009a018c4f9004d00be0008049005600540058155029a007c0528030805b) (ReplayFast.packedGroup 0 0x1570002002c09d80d7003e08640ab80010016001c09d80d7003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39590 : (runProg 6 (evenMask 217) (s39590,get4 s39590 0) p39590).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [12] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 57] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h16 h60 h64 h72 h78 h80 h103 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s39590 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z2831 127),Z6813,(R u1 Z3 1)⟩,⟨(R Z774 u80 80),Z3876,Z7336,(R Z774 u80 80)⟩,⟨Z1404,Z5007,Z1404,Z1404⟩,⟨(R u109 Z2121 109),Z5606,(R u109 Z2121 109),(R u109 Z2121 109)⟩⟩,⟨⟨(R u8 Z153 8),(R u64 (R u60 Z3064 60) 64),Z6908,(R u8 Z153 8)⟩,⟨Z994,Z4192,Z7550,Z994⟩,⟨(R u29 Z1507 29),(R Z5117 u78 78),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2242,(R Z5830 u103 103),Z2242,Z2242⟩⟩,⟨⟨(R u8 Z357 8),Z3460,Z7012,(R u8 Z357 8)⟩,⟨Z1116,Z4451,Z7665,Z1116⟩,⟨Z1765,Z5237,Z1765,Z1765⟩,⟨(R u45 Z2393 45),Z6186,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z544,Z3649,Z7155,Z544⟩,⟨(R u120 Z1245 120),Z4702,Z7773,(R u120 Z1245 120)⟩,⟨(R u45 Z1886 45),Z5383,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2574,Z6634,Z2574,Z2574⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R u120 Z2892 120) u128 128),Z6834,(R u65 Z32 65)⟩,⟨(R u16 (R u8 Z792 8) 16),Z4078,Z7390,(R u16 (R u8 Z792 8) 16)⟩,⟨(R u60 Z1423 60),Z5042,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2165,Z5641,Z2165,Z2165⟩⟩,⟨⟨Z191,(R (R Z3205 u125 125) u128 128),Z6951,Z191⟩,⟨Z1010,Z4235,Z7582,Z1010⟩,⟨(R u93 Z1580 93),(R Z5141 u78 78),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2264,Z5998,Z2264,Z2264⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3508,Z7060,(R u16 (R u8 Z373 8) 16)⟩,⟨Z1142,(R Z4523 u103 103),Z7694,Z1142⟩,⟨Z1822,Z5272,Z1822,Z1822⟩,⟨(R Z2482 u128 128),Z6358,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z567,Z3707,Z7209,Z567⟩,⟨Z1322,Z4923,Z7803,Z1322⟩,⟨Z1957,Z5444,Z1957,Z1957⟩,⟨(R u113 Z2612 113),Z6722,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2978,Z6856,(R u65 Z65 65)⟩,⟨Z906,(R Z4123 u78 78),Z7506,Z906⟩,⟨Z1451,(R Z5073 u78 78),Z1451,Z1451⟩,⟨Z2188,Z5700,Z2188,Z2188⟩⟩,⟨⟨Z257,Z3319,Z6972,Z257⟩,⟨Z1028,Z4308,Z7613,Z1028⟩,⟨Z1643,(R (R Z5167 u78 78) u103 103),Z1643,Z1643⟩,⟨(R u45 Z2300 45),Z6055,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z475,Z3546,Z7100,Z475⟩,⟨Z1179,Z4563,Z7715,Z1179⟩,⟨Z1838,Z5317,Z1838,Z1838⟩,⟨(R u113 Z2510 113),Z6418,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z585,Z3737,Z7243,Z585⟩,⟨Z1349,Z4946,Z7844,Z1349⟩,⟨Z1989,(R Z5483 u103 103),Z1989,Z1989⟩,⟨(R u49 Z2682 49),Z6745,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u127 Z3038 127),Z6887,(R u1 Z103 1)⟩,⟨Z936,(R Z4154 u78 78),Z7529,Z936⟩,⟨(R u29 Z1483 29),(R Z5093 u78 78),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2221,Z5736,Z2221,Z2221⟩⟩,⟨⟨(R u8 Z310 8),Z3366,Z6992,(R u8 Z310 8)⟩,⟨(R u29 Z1056 29),Z4362,Z7646,(R u29 Z1056 29)⟩,⟨Z1712,Z5211,Z1712,Z1712⟩,⟨Z2329,Z6113,Z2329,Z2329⟩⟩,⟨⟨Z509,Z3589,Z7129,Z509⟩,⟨Z1203,(R Z4625 u103 103),Z7743,Z1203⟩,⟨Z1857,Z5350,Z1857,Z1857⟩,⟨(R u49 Z2527 49),Z6534,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z618,Z3818,Z7273,Z618⟩,⟨Z1380,Z4979,Z1380,Z1380⟩,⟨(R u8 Z2039 8),Z5546,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u120 Z2772 120),Z6794,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u120 Z2872 120),Z6821,(R u65 Z20 65)⟩,⟨(R u16 Z780 16),Z3881,Z7362,(R u16 Z780 16)⟩,⟨Z1409,Z5015,Z1409,Z1409⟩,⟨Z2145,Z5611,Z2145,Z2145⟩⟩,⟨⟨(R u8 Z160 8),(R u60 Z3068 60),Z6914,(R u8 Z160 8)⟩,⟨Z998,Z4202,Z7559,Z998⟩,⟨(R u93 Z1527 93),(R Z5122 u78 78),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u60 Z2248 60),Z5935,(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3488,Z7018,(R u16 (R u8 Z361 8) 16)⟩,⟨Z1121,Z4464,Z7670,Z1121⟩,⟨Z1788,Z5248,Z1788,Z1788⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6210,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z550,Z3654,Z7161,Z550⟩,⟨(R u29 Z1261 29),(R Z4906 u78 78),Z7778,(R u29 Z1261 29)⟩,⟨(R Z1920 u103 103),Z5403,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2578 49),Z6678,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u113 Z2927 113),Z6840,(R u1 Z37 1)⟩,⟨(R u16 (R u8 Z797 8) 16),Z4084,Z7492,(R u16 (R u8 Z797 8) 16)⟩,⟨(R u60 Z1428 60),(R Z5058 u78 78),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2175,Z5656,Z2175,Z2175⟩⟩,⟨⟨(R u1 Z195 1),(R u127 Z3254 127),Z6956,(R u1 Z195 1)⟩,⟨Z1016,Z4254,Z7588,Z1016⟩,⟨(R u93 Z1590 93),(R Z5148 u78 78),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2273,Z6014,Z2273,Z2273⟩⟩,⟨⟨(R u1 Z420 1),Z3527,Z7084,(R u1 Z420 1)⟩,⟨Z1146,Z4531,Z7699,Z1146⟩,⟨Z1826,Z5280,Z1826,Z1826⟩,⟨(R (R Z2486 u80 80) u128 128),Z6370,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨(R u16 Z571 16),Z3715,Z7217,(R u16 Z571 16)⟩,⟨Z1329,Z4928,Z7810,Z1329⟩,⟨Z1966,(R Z5456 u103 103),Z1966,Z1966⟩,⟨(R u113 Z2616 113),Z6726,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2991,Z6861,(R u65 Z69 65)⟩,⟨Z921,(R Z4130 u78 78),Z7510,Z921⟩,⟨(R Z1462 u124 124),(R Z5077 u78 78),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2199,Z5711,Z2199,Z2199⟩⟩,⟨⟨Z267,Z3327,Z6976,Z267⟩,⟨Z1032,Z4319,Z7620,Z1032⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5181 u78 78),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u45 Z2312 45),Z6070,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z481,Z3566,Z7110,Z481⟩,⟨Z1184,Z4572,Z7721,Z1184⟩,⟨Z1845,Z5329,Z1845,Z1845⟩,⟨(R u113 Z2514 113),Z6434,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z599,Z3763,Z7250,Z599⟩,⟨Z1355,Z4957,Z1355,Z1355⟩,⟨Z1996,Z5511,Z1996,Z1996⟩,⟨(R u113 Z2719 113),Z6753,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3049 u124 124),Z6891,(R u65 Z117 65)⟩,⟨Z962,(R (R Z4160 u78 78) u103 103),Z7534,Z962⟩,⟨(R u93 Z1487 93),(R Z5097 u78 78),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2225,Z5756,Z2225,Z2225⟩⟩,⟨⟨Z320,Z3417,Z6996,Z320⟩,⟨(R u93 Z1077 93),(R Z4392 u103 103),Z7650,(R u93 Z1077 93)⟩,⟨Z1735,Z5216,Z1735,Z1735⟩,⟨(R u45 Z2336 45),Z6122,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z519,Z3613,Z7135,Z519⟩,⟨(R u8 Z1209 8),(R Z4643 u103 103),Z7749,(R u8 Z1209 8)⟩,⟨Z1861,Z5357,Z1861,Z1861⟩,⟨(R u49 Z2531 49),Z6546,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3825,Z7281,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1384,Z4984,Z1384,Z1384⟩,⟨(R Z2051 u56 56),(R Z5561 u103 103),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u120 Z2776 120),Z6799,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u120 Z2879 120),Z6825,(R u65 Z24 65)⟩,⟨(R u16 Z784 16),(R Z4052 u78 78),Z7372,(R u16 Z784 16)⟩,⟨Z1414,Z5024,Z1414,Z1414⟩,⟨Z2154,Z5618,Z2154,Z2154⟩⟩,⟨⟨Z177,(R u60 Z3072 60),Z6922,Z177⟩,⟨Z1002,Z4214,Z7570,Z1002⟩,⟨(R u93 Z1533 93),(R Z5129 u78 78),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2253,Z5966,Z2253,Z2253⟩⟩,⟨⟨(R u8 Z365 8),Z3495,Z7024,(R u8 Z365 8)⟩,⟨Z1127,Z4495,Z7676,Z1127⟩,⟨(R Z1813 u103 103),(R Z5260 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6242,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z559,Z3675,Z7181,Z559⟩,⟨(R u93 Z1292 93),(R Z4911 u78 78),Z7784,(R u93 Z1292 93)⟩,⟨Z1937,Z5422,Z1937,Z1937⟩,⟨(R u49 Z2588 49),Z6713,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z2946,Z6845,(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4095,Z7496,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u60 Z1433 60),(R Z5062 u78 78),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2179,Z5665,Z2179,Z2179⟩⟩,⟨⟨(R u65 Z227 65),(R (R u127 (R Z3260 u125 125) 127) u128 128),Z6962,(R u65 Z227 65)⟩,⟨Z1020,Z4270,Z7592,Z1020⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5152 u78 78),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨Z2281,Z6034,Z2281,Z2281⟩⟩,⟨⟨(R u65 Z446 65),Z3533,Z7088,(R u65 Z446 65)⟩,⟨Z1155,Z4535,Z7703,Z1155⟩,⟨Z1830,Z5292,Z1830,Z1830⟩,⟨(R u49 Z2494 49),Z6382,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u16 Z576 16),Z3721,Z7224,(R u16 Z576 16)⟩,⟨Z1336,Z4932,Z7821,Z1336⟩,⟨Z1972,(R Z5465 u103 103),Z1972,Z1972⟩,⟨(R u60 Z2648 60),Z6735,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z2996 u124 124),Z6866,(R u1 Z89 1)⟩,⟨Z925,(R Z4135 u78 78),Z7515,Z925⟩,⟨(R u29 Z1470 29),(R Z5081 u78 78),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2211,Z5718,Z2211,Z2211⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3337,Z6980,(R (R Z297 u72 72) u78 78)⟩,⟨Z1036,Z4334,Z7634,Z1036⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5196,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2317 109),Z6081,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z488,Z3572,Z7115,Z488⟩,⟨Z1194,Z4595,Z7734,Z1194⟩,⟨Z1849,Z5334,Z1849,Z1849⟩,⟨(R u113 Z2518 113),Z6462,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z606,Z3793,Z7258,Z606⟩,⟨Z1359,Z4961,Z1359,Z1359⟩,⟨Z2001,Z5523,Z2001,Z2001⟩,⟨Z2754,Z6759,Z2754,Z2754⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u60 Z3056 60),Z6895,(R u65 Z127 65)⟩,⟨Z985,(R Z4168 u78 78),Z7540,Z985⟩,⟨(R u93 Z1493 93),(R Z5105 u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2232,Z5772,Z2232,Z2232⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3427,Z7002,(R (R Z348 u72 72) u103 103)⟩,⟨Z1095,Z4416,Z7655,Z1095⟩,⟨Z1750,Z5225,Z1750,Z1750⟩,⟨(R u109 Z2356 109),Z6138,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z533,Z3635,Z7143,Z533⟩,⟨(R Z1223 u56 56),Z4655,Z7754,(R Z1223 u56 56)⟩,⟨Z1865,(R Z5365 u103 103),Z1865,Z1865⟩,⟨(R u113 Z2551 113),Z6574,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z724,Z3854,Z7308,Z724⟩,⟨Z1390,Z4991,Z1390,Z1390⟩,⟨(R u120 Z2073 120),Z5575,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R (R Z2808 u56 56) u63 63),Z6804,(R (R Z2808 u56 56) u63 63),(R (R Z2808 u56 56) u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R u120 Z2888 120) u128 128),Z6830,(R u65 Z28 65)⟩,⟨(R u16 (R u8 Z788 8) 16),Z4062,Z7380,(R u16 (R u8 Z788 8) 16)⟩,⟨Z1418,(R Z5031 u103 103),Z1418,Z1418⟩,⟨Z2159,(R Z5630 u103 103),Z2159,Z2159⟩⟩,⟨⟨Z187,Z3158,Z6947,Z187⟩,⟨Z1006,(R Z4223 u103 103),Z7575,Z1006⟩,⟨(R u29 Z1555 29),(R Z5136 u78 78),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u60 Z2258 60),Z5982,(R u60 Z2258 60),(R u60 Z2258 60)⟩⟩,⟨⟨(R u8 Z369 8),Z3501,Z7029,(R u8 Z369 8)⟩,⟨Z1135,Z4516,Z7689,Z1135⟩,⟨Z1818,Z5266,Z1818,Z1818⟩,⟨(R u64 (R u16 Z2454 16) 64),Z6349,(R u64 (R u16 Z2454 16) 64),(R u64 (R u16 Z2454 16) 64)⟩⟩,⟨⟨Z563,Z3683,Z7205,Z563⟩,⟨Z1309,(R Z4916 u78 78),Z7797,Z1309⟩,⟨Z1946,Z5433,Z1946,Z1946⟩,⟨(R u113 Z2602 113),Z6718,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u60 Z2959 60),Z6850,(R u1 Z45 1)⟩,⟨Z883,Z4104,Z7502,Z883⟩,⟨Z1444,(R Z5066 u78 78),Z1444,Z1444⟩,⟨Z2184,Z5675,Z2184,Z2184⟩⟩,⟨⟨(R u8 Z249 8),(R u64 (R u60 Z3277 60) 64),Z6966,(R u8 Z249 8)⟩,⟨Z1024,(R Z4284 u103 103),Z7605,Z1024⟩,⟨(R u64 Z1624 64),(R Z5159 u78 78),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R Z2291 u124 124),Z6049,(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨Z465,Z3540,Z7092,Z465⟩,⟨Z1170,Z4548,Z7710,Z1170⟩,⟨Z1834,Z5301,Z1834,Z1834⟩,⟨(R u113 Z2506 113),Z6402,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z580,Z3726,Z7238,Z580⟩,⟨Z1345,Z4940,Z7833,Z1345⟩,⟨Z1976,(R Z5473 u103 103),Z1976,Z1976⟩,⟨(R u120 Z2666 120),Z6740,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u60 Z3009 60),Z6874,(R u1 Z99 1)⟩,⟨Z931,(R Z4147 u78 78),Z7523,Z931⟩,⟨(R u29 Z1477 29),(R Z5089 u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2215,(R Z5726 u103 103),Z2215,Z2215⟩⟩,⟨⟨(R u8 Z302 8),Z3355,Z6985,(R u8 Z302 8)⟩,⟨Z1040,(R Z4340 u103 103),Z7640,Z1040⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5200 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2322 109),Z6091,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z501,Z3578,Z7121,Z501⟩,⟨Z1198,Z4604,Z7738,Z1198⟩,⟨Z1853,Z5342,Z1853,Z1853⟩,⟨(R u49 Z2523 49),Z6478,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z613 u80 80),Z3810,Z7263,(R Z613 u80 80)⟩,⟨Z1369,(R Z4971 u103 103),Z1369,Z1369⟩,⟨Z2031,Z5536,Z2031,Z2031⟩,⟨(R Z2760 u56 56),Z6768,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩⟩,⟨⟨⟨Z139,(R u60 Z3060 60),Z6901,Z139⟩,⟨Z990,(R Z4182 u78 78),Z7544,Z990⟩,⟨Z1500,(R Z5109 u78 78),Z1500,Z1500⟩,⟨Z2238,(R Z5791 u103 103),Z2238,Z2238⟩⟩,⟨⟨(R Z352 u103 103),Z3454,Z7007,(R Z352 u103 103)⟩,⟨Z1107,Z4442,Z7660,Z1107⟩,⟨Z1760,Z5230,Z1760,Z1760⟩,⟨(R u109 Z2361 109),Z6154,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z539,Z3642,Z7150,Z539⟩,⟨(R u120 Z1236 120),Z4668,Z7761,(R u120 Z1236 120)⟩,⟨Z1869,Z5375,Z1869,Z1869⟩,⟨(R u113 Z2555 113),Z6606,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z768,Z3868,Z7313,Z768⟩,⟨Z1395,Z5003,Z1395,Z1395⟩,⟨(R u45 Z2096 45),Z5593,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u120 Z2817 120),Z6809,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u120 Z2867 120),Z6815,(R u1 Z5 1)⟩,⟨Z776,Z3877,Z7355,Z776⟩,⟨Z1406,Z5010,Z1406,Z1406⟩,⟨(R u109 Z2122 109),Z5608,(R u109 Z2122 109),(R u109 Z2122 109)⟩⟩,⟨⟨Z157,(R u64 (R u60 Z3065 60) 64),Z6909,Z157⟩,⟨Z995,Z4194,Z7552,Z995⟩,⟨(R u29 Z1508 29),(R Z5118 u78 78),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2244,Z5845,Z2244,Z2244⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3463,Z7013,(R u16 (R u8 Z358 8) 16)⟩,⟨Z1117,Z4452,Z7667,Z1117⟩,⟨Z1770,Z5240,Z1770,Z1770⟩,⟨(R u45 Z2395 45),Z6187,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z545,Z3651,Z7156,Z545⟩,⟨(R Z1248 u72 72),Z4703,Z7774,(R Z1248 u72 72)⟩,⟨(R u109 Z1905 109),Z5385,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2575,Z6654,Z2575,Z2575⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z2893,Z6836,(R u65 Z34 65)⟩,⟨(R u16 Z793 16),Z4079,Z7395,(R u16 Z793 16)⟩,⟨Z1424,Z5045,Z1424,Z1424⟩,⟨Z2166,Z5645,Z2166,Z2166⟩⟩,⟨⟨(R Z192 u72 72),(R (R Z3206 u125 125) u128 128),Z6952,(R Z192 u72 72)⟩,⟨Z1011,Z4236,Z7583,Z1011⟩,⟨(R u93 Z1581 93),(R Z5142 u78 78),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2269,Z6002,Z2269,Z2269⟩⟩,⟨⟨(R u8 Z376 8),Z3509,Z7061,(R u8 Z376 8)⟩,⟨Z1143,(R Z4524 u103 103),Z7695,Z1143⟩,⟨Z1823,Z5275,Z1823,Z1823⟩,⟨(R Z2483 u80 80),Z6362,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z568,Z3708,Z7212,Z568⟩,⟨Z1323,Z4925,Z7805,Z1323⟩,⟨Z1960,Z5449,Z1960,Z1960⟩,⟨(R u113 Z2613 113),Z6723,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2979,Z6857,(R u65 Z66 65)⟩,⟨Z907,(R Z4124 u78 78),Z7507,Z907⟩,⟨Z1453,(R Z5074 u78 78),Z1453,Z1453⟩,⟨Z2189,Z5708,Z2189,Z2189⟩⟩,⟨⟨(R u8 Z261 8),Z3320,Z6973,(R u8 Z261 8)⟩,⟨Z1029,Z4314,Z7614,Z1029⟩,⟨(R Z1653 u80 80),(R Z5173 u78 78),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u45 Z2305 45),Z6058,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z476,Z3547,Z7107,Z476⟩,⟨Z1180,Z4564,Z7716,Z1180⟩,⟨Z1839,Z5318,Z1839,Z1839⟩,⟨(R u113 Z2511 113),Z6422,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z593,Z3738,Z7245,Z593⟩,⟨Z1350,Z4947,Z7846,Z1350⟩,⟨Z1990,Z5494,Z1990,Z1990⟩,⟨(R u113 Z2708 113),Z6748,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u127 Z3042 127),Z6888,(R u1 Z104 1)⟩,⟨Z941,(R Z4155 u78 78),Z7531,Z941⟩,⟨(R u93 Z1484 93),(R (R Z5094 u78 78) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2222,Z5738,Z2222,Z2222⟩⟩,⟨⟨Z314,Z3397,Z6993,Z314⟩,⟨(R u29 Z1057 29),Z4378,Z7647,(R u29 Z1057 29)⟩,⟨Z1723,Z5212,Z1723,Z1723⟩,⟨(R u45 Z2332 45),Z6114,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R Z510 u78 78),Z3591,Z7130,(R Z510 u78 78)⟩,⟨(R u8 Z1204 8),(R Z4627 u103 103),Z7745,(R u8 Z1204 8)⟩,⟨Z1858,Z5352,Z1858,Z1858⟩,⟨(R u49 Z2528 49),Z6535,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3821,Z7275,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1381,Z4980,Z1381,Z1381⟩,⟨(R u8 Z2043 8),Z5552,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u120 Z2773 120),Z6795,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z2873 120),Z6822,(R u65 Z21 65)⟩,⟨(R u16 Z781 16),Z3966,Z7364,(R u16 Z781 16)⟩,⟨Z1410,Z5016,Z1410,Z1410⟩,⟨Z2150,Z5612,Z2150,Z2150⟩⟩,⟨⟨Z165,(R u64 (R u60 Z3069 60) 64),Z6918,Z165⟩,⟨Z999,Z4210,Z7567,Z999⟩,⟨(R u93 Z1528 93),(R Z5125 u78 78),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u60 Z2250 60),Z5954,(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3489,Z7019,(R u16 (R u8 Z362 8) 16)⟩,⟨Z1122,Z4470,Z7671,Z1122⟩,⟨Z1789,Z5253,Z1789,Z1789⟩,⟨(R u109 Z2412 109),Z6214,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z551,Z3656,Z7165,Z551⟩,⟨(R u29 Z1267 29),(R Z4907 u78 78),Z7779,(R u29 Z1267 29)⟩,⟨Z1924,Z5406,Z1924,Z1924⟩,⟨(R u49 Z2579 49),Z6681,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u113 Z2933 113),Z6841,(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4087,Z7493,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u60 Z1429 60),(R Z5059 u78 78),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2176,Z5658,Z2176,Z2176⟩⟩,⟨⟨Z218,(R u127 Z3255 127),Z6959,Z218⟩,⟨Z1017,Z4256,Z7589,Z1017⟩,⟨(R u93 Z1591 93),(R (R Z5149 u78 78) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2275,Z6018,Z2275,Z2275⟩⟩,⟨⟨(R u65 Z434 65),Z3528,Z7085,(R u65 Z434 65)⟩,⟨Z1147,Z4532,Z7700,Z1147⟩,⟨Z1827,(R Z5286 u103 103),Z1827,Z1827⟩,⟨(R (R Z2487 u80 80) u128 128),Z6371,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨(R u16 Z572 16),Z3716,Z7218,(R u16 Z572 16)⟩,⟨Z1330,(R Z4929 u103 103),Z7818,Z1330⟩,⟨Z1968,Z5458,Z1968,Z1968⟩,⟨(R u113 Z2617 113),Z6727,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z2993 u124 124),Z6863,(R u65 Z70 65)⟩,⟨Z922,(R Z4131 u78 78),Z7512,Z922⟩,⟨(R Z1463 u124 124),(R Z5078 u78 78),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2207,Z5712,Z2207,Z2207⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3328,Z6977,(R (R Z294 u72 72) u78 78)⟩,⟨Z1033,Z4326,Z7621,Z1033⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5185 u78 78),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u109 Z2313 109),Z6071,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z482,Z3568,Z7111,Z482⟩,⟨Z1186,Z4583,Z7725,Z1186⟩,⟨Z1846,Z5330,Z1846,Z1846⟩,⟨(R u113 Z2515 113),Z6450,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z600,Z3765,Z7251,Z600⟩,⟨Z1356,(R Z4958 u103 103),Z1356,Z1356⟩,⟨Z1998,Z5512,Z1998,Z1998⟩,⟨(R u113 Z2720 113),Z6755,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u64 (R u60 Z3053 60) 64),Z6892,(R u65 Z118 65)⟩,⟨Z967,(R Z4163 u78 78),Z7536,Z967⟩,⟨(R u93 Z1489 93),(R Z5100 u78 78),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2229,(R Z5762 u103 103),Z2229,Z2229⟩⟩,⟨⟨Z340,Z3418,Z6998,Z340⟩,⟨(R u93 Z1083 93),Z4402,Z7652,(R u93 Z1083 93)⟩,⟨Z1736,Z5217,Z1736,Z1736⟩,⟨(R u45 Z2337 45),Z6126,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z522,Z3620,Z7137,Z522⟩,⟨(R u8 Z1213 8),Z4649,Z7750,(R u8 Z1213 8)⟩,⟨Z1862,Z5358,Z1862,Z1862⟩,⟨(R u49 Z2532 49),Z6550,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3830,Z7285,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1385,Z4985,Z1385,Z1385⟩,⟨Z2067,(R Z5564 u103 103),Z2067,Z2067⟩,⟨Z2780,Z6800,Z2780,Z2780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 Z2882 120),Z6826,(R u65 Z25 65)⟩,⟨(R u16 (R u8 Z785 8) 16),Z4054,Z7375,(R u16 (R u8 Z785 8) 16)⟩,⟨Z1415,Z5027,Z1415,Z1415⟩,⟨Z2156,Z5620,Z2156,Z2156⟩⟩,⟨⟨Z181,(R u45 (R u29 Z3115 29) 45),Z6923,Z181⟩,⟨Z1003,Z4215,Z7571,Z1003⟩,⟨(R u93 Z1535 93),(R (R Z5130 u78 78) u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u60 Z2254 60),Z5974,(R u60 Z2254 60),(R u60 Z2254 60)⟩⟩,⟨⟨(R u8 Z366 8),Z3496,Z7025,(R u8 Z366 8)⟩,⟨Z1132,Z4496,Z7679,Z1132⟩,⟨(R Z1814 u103 103),Z5261,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2435,Z6262,Z2435,Z2435⟩⟩,⟨⟨Z560,Z3677,Z7183,Z560⟩,⟨(R u93 Z1293 93),(R Z4912 u78 78),Z7785,(R u93 Z1293 93)⟩,⟨Z1940,(R Z5423 u103 103),Z1940,Z1940⟩,⟨(R u49 Z2589 49),Z6714,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u60 Z2949 60),Z6846,(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4099,Z7498,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1434,(R Z5063 u78 78),Z1434,Z1434⟩,⟨Z2180,Z5667,Z2180,Z2180⟩⟩,⟨⟨(R u65 Z232 65),(R (R u127 (R Z3261 u125 125) 127) u128 128),Z6963,(R u65 Z232 65)⟩,⟨Z1021,Z4276,Z7597,Z1021⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z5155 u78 78),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨Z2283,Z6038,Z2283,Z2283⟩⟩,⟨⟨(R u65 Z447 65),Z3536,Z7089,(R u65 Z447 65)⟩,⟨Z1158,Z4536,Z7705,Z1158⟩,⟨Z1831,Z5293,Z1831,Z1831⟩,⟨(R u49 Z2497 49),Z6386,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u16 Z577 16),Z3722,Z7231,(R u16 Z577 16)⟩,⟨Z1337,Z4935,Z7823,Z1337⟩,⟨Z1973,Z5466,Z1973,Z1973⟩,⟨(R Z2651 u56 56),Z6736,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z2998 u124 124),Z6867,(R u1 Z90 1)⟩,⟨Z926,(R Z4136 u78 78),Z7516,Z926⟩,⟨(R u29 Z1471 29),(R Z5083 u78 78),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2212,Z5719,Z2212,Z2212⟩⟩,⟨⟨(R Z298 u78 78),Z3339,Z6982,(R Z298 u78 78)⟩,⟨Z1037,Z4335,Z7635,Z1037⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5197,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2318 109),Z6082,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z489,Z3574,Z7116,Z489⟩,⟨Z1195,Z4596,Z7735,Z1195⟩,⟨Z1850,Z5335,Z1850,Z1850⟩,⟨(R u113 Z2519 113),Z6466,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z607,Z3794,Z7259,Z607⟩,⟨Z1360,Z4964,Z1360,Z1360⟩,⟨Z2002,Z5527,Z2002,Z2002⟩,⟨(R Z2755 u56 56),Z6761,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u64 (R u60 Z3057 60) 64),Z6896,(R u65 Z128 65)⟩,⟨Z986,(R Z4170 u78 78),Z7541,Z986⟩,⟨(R u93 Z1494 93),(R Z5106 u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2235,Z5774,Z2235,Z2235⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3430,Z7003,(R (R Z349 u72 72) u103 103)⟩,⟨Z1096,Z4426,Z7656,Z1096⟩,⟨Z1755,Z5226,Z1755,Z1755⟩,⟨(R u109 Z2357 109),Z6142,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z534,Z3637,Z7145,Z534⟩,⟨Z1229,Z4656,Z7756,Z1229⟩,⟨Z1866,Z5367,Z1866,Z1866⟩,⟨(R u113 Z2552 113),Z6578,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u16 Z729 16),Z3856,Z7310,(R u16 Z729 16)⟩,⟨Z1391,Z4992,Z1391,Z1391⟩,⟨(R (R Z2078 u72 72) u103 103),Z5579,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R (R Z2809 u56 56) u63 63),Z6806,(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u120 Z2889 120),Z6831,(R u65 Z29 65)⟩,⟨(R u16 Z789 16),Z4070,Z7381,(R u16 Z789 16)⟩,⟨Z1419,(R Z5034 u103 103),Z1419,Z1419⟩,⟨Z2161,Z5632,Z2161,Z2161⟩⟩,⟨⟨(R Z188 u72 72),(R u64 Z3169 64),Z6948,(R Z188 u72 72)⟩,⟨Z1007,Z4227,Z7579,Z1007⟩,⟨(R u29 Z1564 29),(R Z5138 u78 78),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u60 Z2259 60),Z5986,(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3503,Z7039,(R u16 (R u8 Z370 8) 16)⟩,⟨Z1137,Z4518,Z7690,Z1137⟩,⟨Z1819,Z5268,Z1819,Z1819⟩,⟨(R u64 (R u16 Z2455 16) 64),Z6350,(R u64 (R u16 Z2455 16) 64),(R u64 (R u16 Z2455 16) 64)⟩⟩,⟨⟨Z564,Z3684,Z7206,Z564⟩,⟨Z1310,(R Z4919 u78 78),Z7798,Z1310⟩,⟨Z1948,Z5434,Z1948,Z1948⟩,⟨(R u113 Z2603 113),Z6719,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u60 Z2961 60),Z6851,(R u65 Z62 65)⟩,⟨Z894,Z4114,Z7503,Z894⟩,⟨Z1445,(R Z5067 u78 78),Z1445,Z1445⟩,⟨Z2185,Z5688,Z2185,Z2185⟩⟩,⟨⟨(R u8 Z250 8),(R u64 (R u60 Z3283 60) 64),Z6968,(R u8 Z250 8)⟩,⟨Z1025,Z4294,Z7606,Z1025⟩,⟨(R u64 (R u16 Z1625 16) 64),(R Z5160 u78 78),(R u64 (R u16 Z1625 16) 64),(R u64 (R u16 Z1625 16) 64)⟩,⟨(R Z2292 u124 124),Z6050,(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨Z469,Z3542,Z7093,Z469⟩,⟨Z1172,Z4555,Z7712,Z1172⟩,⟨Z1835,Z5305,Z1835,Z1835⟩,⟨(R u113 Z2507 113),Z6406,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u16 Z582 16),Z3729,Z7239,(R u16 Z582 16)⟩,⟨Z1346,Z4941,Z7834,Z1346⟩,⟨Z1983,Z5474,Z1983,Z1983⟩,⟨(R u120 Z2667 120),Z6741,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3015,Z6875,(R u1 Z100 1)⟩,⟨Z932,(R Z4148 u78 78),Z7524,Z932⟩,⟨(R u29 Z1478 29),(R Z5090 u78 78),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2217,(R Z5727 u103 103),Z2217,Z2217⟩⟩,⟨⟨(R u8 Z304 8),Z3357,Z6986,(R u8 Z304 8)⟩,⟨Z1041,Z4350,Z7643,Z1041⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5201,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2324 109),Z6094,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z506 u78 78),Z3579,Z7122,(R Z506 u78 78)⟩,⟨Z1199,Z4615,Z7739,Z1199⟩,⟨Z1854,Z5343,Z1854,Z1854⟩,⟨(R u49 Z2524 49),Z6510,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z614 u80 80),Z3811,Z7266,(R Z614 u80 80)⟩,⟨Z1370,Z4972,Z1370,Z1370⟩,⟨Z2032,Z5537,Z2032,Z2032⟩,⟨(R u120 Z2762 120),Z6772,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩⟩,⟨⟨⟨Z141,(R u60 Z3061 60),Z6903,Z141⟩,⟨Z991,(R Z4183 u78 78),Z7546,Z991⟩,⟨(R u29 Z1501 29),(R Z5110 u78 78),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2239,(R Z5794 u103 103),Z2239,Z2239⟩⟩,⟨⟨(R u8 Z354 8),Z3455,Z7009,(R u8 Z354 8)⟩,⟨Z1108,Z4443,Z7661,Z1108⟩,⟨Z1761,Z5233,Z1761,Z1761⟩,⟨(R u109 Z2363 109),Z6178,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z541,Z3644,Z7152,Z541⟩,⟨Z1238,Z4675,Z7769,Z1238⟩,⟨Z1870,Z5376,Z1870,Z1870⟩,⟨(R u113 Z2556 113),Z6610,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z771 u80 80),Z3873,Z7314,(R Z771 u80 80)⟩,⟨Z1396,(R Z5004 u103 103),Z1396,Z1396⟩,⟨(R u109 Z2110 109),Z5601,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u127 (R u120 Z2818 120) 127),Z6810,(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u120 Z2869 120),Z6819,(R u1 Z18 1)⟩,⟨(R u16 Z778 16),Z3878,Z7357,(R u16 Z778 16)⟩,⟨Z1407,(R Z5013 u103 103),Z1407,Z1407⟩,⟨Z2133,(R Z5609 u103 103),Z2133,Z2133⟩⟩,⟨⟨(R u8 Z158 8),(R u60 Z3066 60),Z6911,(R u8 Z158 8)⟩,⟨Z996,Z4196,Z7554,Z996⟩,⟨(R u29 Z1509 29),(R (R Z5119 u78 78) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u60 Z2245 60),Z5855,(R u60 Z2245 60),(R u60 Z2245 60)⟩⟩,⟨⟨(R u8 Z359 8),Z3464,Z7016,(R u8 Z359 8)⟩,⟨Z1118,Z4462,Z7668,Z1118⟩,⟨Z1786,Z5242,Z1786,Z1786⟩,⟨(R u45 Z2397 45),Z6194,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z547,Z3652,Z7158,Z547⟩,⟨Z1254,Z4704,Z7776,Z1254⟩,⟨(R u109 Z1906 109),(R Z5391 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2576 49),Z6658,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩⟩,⟨⟨⟨Z35,Z2916,Z6837,Z35⟩,⟨(R u16 (R u8 Z794 8) 16),Z4080,Z7489,(R u16 (R u8 Z794 8) 16)⟩,⟨Z1425,Z5049,Z1425,Z1425⟩,⟨Z2170,Z5653,Z2170,Z2170⟩⟩,⟨⟨(R Z193 u72 72),(R (R Z3207 u125 125) u128 128),Z6953,(R Z193 u72 72)⟩,⟨Z1013,Z4246,Z7585,Z1013⟩,⟨(R u93 Z1582 93),(R Z5143 u78 78),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2270,Z6006,Z2270,Z2270⟩⟩,⟨⟨Z406,Z3510,Z7082,Z406⟩,⟨Z1144,Z4526,Z7697,Z1144⟩,⟨Z1824,(R Z5277 u103 103),Z1824,Z1824⟩,⟨(R (R Z2484 u80 80) u128 128),Z6366,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z569,Z3710,Z7215,Z569⟩,⟨Z1327,Z4926,Z7806,Z1327⟩,⟨Z1962,Z5454,Z1962,Z1962⟩,⟨(R u113 Z2614 113),Z6724,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2989,Z6858,(R u65 Z67 65)⟩,⟨Z908,(R Z4126 u78 78),Z7508,Z908⟩,⟨Z1456,(R Z5075 u78 78),Z1456,Z1456⟩,⟨Z2197,(R Z5709 u103 103),Z2197,Z2197⟩⟩,⟨⟨(R u8 Z262 8),Z3323,Z6974,(R u8 Z262 8)⟩,⟨Z1030,Z4316,Z7616,Z1030⟩,⟨(R Z1654 u128 128),(R Z5176 u78 78),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u45 Z2306 45),Z6062,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z478,Z3563,Z7108,Z478⟩,⟨Z1181,Z4567,Z7718,Z1181⟩,⟨Z1840,Z5321,Z1840,Z1840⟩,⟨(R u113 Z2512 113),Z6426,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z594,Z3741,Z7248,Z594⟩,⟨Z1353,Z4955,Z1353,Z1353⟩,⟨Z1994,Z5497,Z1994,Z1994⟩,⟨(R u113 Z2713 113),Z6750,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u127 Z3043 127),Z6889,(R u65 Z115 65)⟩,⟨Z959,(R Z4156 u78 78),Z7532,Z959⟩,⟨(R u93 Z1485 93),(R Z5095 u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2223,Z5741,Z2223,Z2223⟩⟩,⟨⟨Z315,Z3412,Z6994,Z315⟩,⟨(R u93 Z1070 93),Z4379,Z7648,(R u93 Z1070 93)⟩,⟨Z1733,Z5213,Z1733,Z1733⟩,⟨(R u45 Z2334 45),Z6115,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z511 u78 78),Z3593,Z7131,(R Z511 u78 78)⟩,⟨Z1206,(R Z4631 u103 103),Z7746,Z1206⟩,⟨Z1859,Z5353,Z1859,Z1859⟩,⟨(R u49 Z2529 49),Z6538,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3823,Z7276,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1382,Z4982,Z1382,Z1382⟩,⟨(R u8 Z2045 8),Z5554,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u120 Z2774 120),Z6797,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z2876 120),Z6823,(R u65 Z22 65)⟩,⟨(R u16 (R u8 Z782 8) 16),(R Z4050 u78 78),Z7368,(R u16 (R u8 Z782 8) 16)⟩,⟨Z1411,Z5022,Z1411,Z1411⟩,⟨Z2151,Z5615,Z2151,Z2151⟩⟩,⟨⟨Z175,(R u64 (R u60 Z3070 60) 64),Z6919,Z175⟩,⟨Z1000,Z4211,Z7568,Z1000⟩,⟨(R u93 Z1530 93),(R Z5127 u78 78),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2251,Z5958,Z2251,Z2251⟩⟩,⟨⟨(R u8 Z363 8),Z3491,Z7020,(R u8 Z363 8)⟩,⟨Z1124,Z4471,Z7673,Z1124⟩,⟨Z1791,Z5258,Z1791,Z1791⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6218,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z556,Z3672,Z7176,Z556⟩,⟨(R u93 Z1281 93),(R Z4908 u78 78),Z7780,(R u93 Z1281 93)⟩,⟨Z1931,Z5410,Z1931,Z1931⟩,⟨(R u49 Z2586 49),Z6682,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u113 Z2934 113),Z6842,(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4088,Z7494,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u60 Z1431 60),(R Z5060 u78 78),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2177,Z5663,Z2177,Z2177⟩⟩,⟨⟨(R u65 Z221 65),(R (R u127 (R Z3258 u125 125) 127) u128 128),Z6960,(R u65 Z221 65)⟩,⟨Z1018,Z4258,Z7590,Z1018⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5150 u78 78),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨Z2277,Z6022,Z2277,Z2277⟩⟩,⟨⟨(R u65 Z440 65),Z3530,Z7086,(R u65 Z440 65)⟩,⟨Z1148,Z4533,Z7701,Z1148⟩,⟨Z1828,(R Z5287 u103 103),Z1828,Z1828⟩,⟨(R u49 Z2490 49),Z6374,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z573,Z3718,Z7220,Z573⟩,⟨Z1331,Z4930,Z7819,Z1331⟩,⟨Z1969,Z5459,Z1969,Z1969⟩,⟨Z2628,Z6728,Z2628,Z2628⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z2994 u124 124),Z6864,(R u65 Z71 65)⟩,⟨Z923,(R Z4132 u78 78),Z7513,Z923⟩,⟨(R Z1464 u124 124),(R Z5079 u78 78),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2209,Z5715,Z2209,Z2209⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3333,Z6978,(R (R Z295 u72 72) u78 78)⟩,⟨Z1034,Z4328,Z7625,Z1034⟩,⟨(R (R Z1658 u80 80) u128 128),Z5193,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u109 Z2314 109),Z6074,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z483,Z3569,Z7112,Z483⟩,⟨Z1190,Z4584,Z7730,Z1190⟩,⟨Z1847,Z5331,Z1847,Z1847⟩,⟨(R u113 Z2516 113),Z6454,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z601,Z3767,Z7255,Z601⟩,⟨Z1357,Z4959,Z1357,Z1357⟩,⟨Z1999,Z5516,Z1999,Z1999⟩,⟨(R Z2731 u125 125),Z6756,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u60 Z3054 60),Z6893,(R u65 Z125 65)⟩,⟨Z983,(R Z4164 u78 78),Z7537,Z983⟩,⟨(R u93 Z1490 93),(R Z5103 u78 78),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2230,(R Z5763 u103 103),Z2230,Z2230⟩⟩,⟨⟨Z343,Z3422,Z6999,Z343⟩,⟨(R u93 Z1088 93),Z4403,Z7653,(R u93 Z1088 93)⟩,⟨Z1737,Z5222,Z1737,Z1737⟩,⟨(R u45 Z2338 45),Z6130,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z528,Z3632,Z7138,Z528⟩,⟨(R u8 Z1215 8),Z4651,Z7751,(R u8 Z1215 8)⟩,⟨Z1863,Z5363,Z1863,Z1863⟩,⟨(R u113 Z2549 113),Z6554,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u16 Z682 16),Z3835,Z7290,(R u16 Z682 16)⟩,⟨Z1388,Z4986,Z1388,Z1388⟩,⟨(R u120 Z2068 120),Z5567,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2785,Z6801,Z2785,Z2785⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u120 Z2885 120),Z6827,(R u65 Z26 65)⟩,⟨(R u16 (R u8 Z786 8) 16),Z4055,Z7378,(R u16 (R u8 Z786 8) 16)⟩,⟨Z1416,(R Z5029 u103 103),Z1416,Z1416⟩,⟨Z2157,(R Z5625 u103 103),Z2157,Z2157⟩⟩,⟨⟨Z182,(R u45 (R u29 Z3124 29) 45),Z6926,Z182⟩,⟨Z1004,Z4216,Z7572,Z1004⟩,⟨(R Z1552 u78 78),(R Z5131 u78 78),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u60 Z2256 60),Z5977,(R u60 Z2256 60),(R u60 Z2256 60)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z3498,Z7027,(R u16 (R u8 Z367 8) 16)⟩,⟨Z1133,Z4514,Z7680,Z1133⟩,⟨Z1815,Z5262,Z1815,Z1815⟩,⟨(R u64 Z2452 64),Z6270,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z561,Z3680,Z7202,Z561⟩,⟨Z1304,(R (R Z4913 u78 78) u103 103),Z7789,Z1304⟩,⟨Z1943,Z5425,Z1943,Z1943⟩,⟨(R u49 Z2590 49),Z6715,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u60 Z2950 60),Z6848,(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4102,Z7499,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1440,(R Z5064 u78 78),Z1440,Z1440⟩,⟨Z2182,Z5670,Z2182,Z2182⟩⟩,⟨⟨(R u65 Z233 65),(R u127 (R Z3263 u125 125) 127),Z6964,(R u65 Z233 65)⟩,⟨Z1022,Z4278,Z7598,Z1022⟩,⟨Z1606,(R (R Z5157 u78 78) u103 103),Z1606,Z1606⟩,⟨Z2286,Z6046,Z2286,Z2286⟩⟩,⟨⟨Z455,Z3538,Z7090,Z455⟩,⟨Z1167,Z4546,Z7706,Z1167⟩,⟨Z1832,Z5296,Z1832,Z1832⟩,⟨(R u49 Z2499 49),Z6390,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u16 Z578 16),Z3724,Z7233,(R u16 Z578 16)⟩,⟨Z1341,Z4937,Z7825,Z1341⟩,⟨Z1974,Z5467,Z1974,Z1974⟩,⟨(R u120 Z2660 120),Z6738,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2999,Z6869,(R u1 Z91 1)⟩,⟨Z927,(R Z4138 u78 78),Z7519,Z927⟩,⟨(R u29 Z1472 29),(R Z5086 u78 78),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2213,Z5720,Z2213,Z2213⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3351,Z6983,(R (R Z299 u72 72) u78 78)⟩,⟨Z1038,Z4336,Z7636,Z1038⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5198,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2319 109),Z6086,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z499,Z3575,Z7119,Z499⟩,⟨Z1196,Z4599,Z7736,Z1196⟩,⟨Z1851,Z5338,Z1851,Z1851⟩,⟨(R u113 Z2521 113),Z6470,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z611,Z3799,Z7260,Z611⟩,⟨Z1365,Z4968,Z1365,Z1365⟩,⟨Z2003,Z5533,Z2003,Z2003⟩,⟨(R Z2756 u56 56),Z6762,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u64 (R u60 Z3058 60) 64),Z6897,(R u65 Z129 65)⟩,⟨Z988,(R Z4171 u78 78),Z7542,Z988⟩,⟨(R u93 Z1496 93),(R (R Z5107 u78 78) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2236,Z5781,Z2236,Z2236⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3451,Z7004,(R (R Z350 u72 72) u103 103)⟩,⟨Z1101,Z4432,Z7657,Z1101⟩,⟨Z1756,Z5228,Z1756,Z1756⟩,⟨(R u109 Z2358 109),Z6146,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z536,Z3639,Z7146,Z536⟩,⟨(R u120 Z1231 120),Z4666,Z7757,(R u120 Z1231 120)⟩,⟨Z1867,Z5368,Z1867,Z1867⟩,⟨(R u113 Z2553 113),Z6582,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z750,Z3861,Z7311,Z750⟩,⟨Z1393,Z4997,Z1393,Z1393⟩,⟨Z2083,Z5587,Z2083,Z2083⟩,⟨(R Z2810 u56 56),Z6807,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R u120 Z2890 120) u128 128),Z6832,(R u65 Z30 65)⟩,⟨(R u16 Z790 16),Z4071,Z7383,(R u16 Z790 16)⟩,⟨(R u60 Z1420 60),Z5037,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2162,Z5633,Z2162,Z2162⟩⟩,⟨⟨(R Z189 u72 72),Z3183,Z6949,(R Z189 u72 72)⟩,⟨Z1008,Z4231,Z7580,Z1008⟩,⟨(R u29 Z1565 29),(R Z5139 u78 78),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u60 Z2261 60),Z5990,(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3505,Z7054,(R u16 (R u8 Z371 8) 16)⟩,⟨Z1138,Z4520,Z7691,Z1138⟩,⟨Z1820,(R Z5269 u103 103),Z1820,Z1820⟩,⟨Z2466,Z6351,Z2466,Z2466⟩⟩,⟨⟨Z565,Z3688,Z7207,Z565⟩,⟨Z1315,Z4921,Z7799,Z1315⟩,⟨Z1951,Z5436,Z1951,Z1951⟩,⟨(R u113 Z2604 113),Z6720,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u60 Z2962 60),Z6853,(R u65 Z63 65)⟩,⟨Z904,Z4115,Z7504,Z904⟩,⟨Z1447,(R Z5068 u78 78),Z1447,Z1447⟩,⟨Z2186,Z5693,Z2186,Z2186⟩⟩,⟨⟨(R u8 Z251 8),Z3317,Z6969,(R u8 Z251 8)⟩,⟨Z1026,Z4296,Z7607,Z1026⟩,⟨(R u64 (R u16 Z1626 16) 64),(R Z5163 u78 78),(R u64 (R u16 Z1626 16) 64),(R u64 (R u16 Z1626 16) 64)⟩,⟨(R Z2293 u124 124),Z6053,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z471,Z3543,Z7095,Z471⟩,⟨Z1175,Z4556,Z7713,Z1175⟩,⟨Z1836,Z5313,Z1836,Z1836⟩,⟨(R u113 Z2508 113),Z6410,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u16 Z583 16),Z3733,Z7241,(R u16 Z583 16)⟩,⟨Z1347,Z4942,Z7835,Z1347⟩,⟨Z1984,Z5475,Z1984,Z1984⟩,⟨(R u120 Z2673 120),Z6742,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3025 u63 63),Z6876,(R u1 Z101 1)⟩,⟨Z933,(R Z4151 u78 78),Z7525,Z933⟩,⟨(R u29 Z1479 29),(R Z5091 u78 78),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨Z2219,Z5732,Z2219,Z2219⟩⟩,⟨⟨(R u8 Z308 8),Z3359,Z6987,(R u8 Z308 8)⟩,⟨Z1042,Z4351,Z7644,Z1042⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5203,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2326 109),Z6102,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z507 u78 78),Z3581,Z7125,(R Z507 u78 78)⟩,⟨Z1201,Z4616,Z7741,Z1201⟩,⟨Z1855,Z5345,Z1855,Z1855⟩,⟨(R u49 Z2525 49),Z6514,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z616 u80 80),Z3813,Z7267,(R Z616 u80 80)⟩,⟨Z1374,Z4973,Z1374,Z1374⟩,⟨(R u8 Z2034 8),(R Z5543 u103 103),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u120 Z2763 120),Z6774,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),(R u60 Z3062 60),Z6905,(R u8 Z146 8)⟩,⟨Z992,(R Z4184 u78 78),Z7547,Z992⟩,⟨(R u29 Z1505 29),(R Z5113 u78 78),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2240,(R Z5821 u103 103),Z2240,Z2240⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3456,Z7010,(R u16 (R u8 Z355 8) 16)⟩,⟨Z1111,Z4447,Z7662,Z1111⟩,⟨Z1762,Z5235,Z1762,Z1762⟩,⟨(R u45 Z2383 45),Z6179,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z542,Z3645,Z7153,Z542⟩,⟨(R u120 Z1240 120),Z4676,Z7770,(R u120 Z1240 120)⟩,⟨(R u45 Z1873 45),Z5377,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2557 113),Z6614,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z772 u80 80),Z3874,Z7318,(R Z772 u80 80)⟩,⟨Z1401,Z5005,Z1401,Z1401⟩,⟨(R u109 Z2115 109),Z5602,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 Z2820 120),Z6811,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R u120 Z2870 120),Z6820,(R u65 Z19 65)⟩,⟨(R u16 (R u8 Z779 8) 16),Z3879,Z7360,(R u16 (R u8 Z779 8) 16)⟩,⟨Z1408,Z5014,Z1408,Z1408⟩,⟨Z2136,Z5610,Z2136,Z2136⟩⟩,⟨⟨(R u8 Z159 8),(R u60 Z3067 60),Z6912,(R u8 Z159 8)⟩,⟨Z997,Z4198,Z7555,Z997⟩,⟨(R u29 Z1510 29),(R Z5120 u78 78),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2247,Z5907,Z2247,Z2247⟩⟩,⟨⟨(R u8 Z360 8),Z3467,Z7017,(R u8 Z360 8)⟩,⟨Z1119,Z4463,Z7669,Z1119⟩,⟨Z1787,Z5245,Z1787,Z1787⟩,⟨(R u109 Z2409 109),Z6202,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z548,Z3653,Z7160,Z548⟩,⟨(R u29 Z1255 29),(R Z4904 u78 78),Z7777,(R u29 Z1255 29)⟩,⟨(R u109 Z1917 109),Z5401,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2577 49),Z6674,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u113 Z2921 113),Z6839,(R u1 Z36 1)⟩,⟨(R u16 (R u8 Z795 8) 16),Z4083,Z7490,(R u16 (R u8 Z795 8) 16)⟩,⟨(R u60 Z1426 60),(R Z5057 u78 78),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2171,Z5654,Z2171,Z2171⟩⟩,⟨⟨Z194,(R (R Z3208 u125 125) u128 128),Z6954,Z194⟩,⟨Z1015,Z4247,Z7586,Z1015⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5146 u78 78),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨Z2272,Z6010,Z2272,Z2272⟩⟩,⟨⟨(R u1 Z408 1),Z3512,Z7083,(R u1 Z408 1)⟩,⟨Z1145,Z4528,Z7698,Z1145⟩,⟨Z1825,Z5279,Z1825,Z1825⟩,⟨(R (R Z2485 u80 80) u128 128),Z6369,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨(R u16 Z570 16),Z3712,Z7216,(R u16 Z570 16)⟩,⟨Z1328,Z4927,Z7809,Z1328⟩,⟨Z1963,Z5455,Z1963,Z1963⟩,⟨(R u113 Z2615 113),Z6725,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2990,Z6860,(R u65 Z68 65)⟩,⟨Z920,(R Z4128 u78 78),Z7509,Z920⟩,⟨(R Z1461 u124 124),(R Z5076 u78 78),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2198,Z5710,Z2198,Z2198⟩⟩,⟨⟨(R u8 Z263 8),Z3326,Z6975,(R u8 Z263 8)⟩,⟨Z1031,Z4318,Z7618,Z1031⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5178 u78 78),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u45 Z2310 45),Z6066,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z480,Z3564,Z7109,Z480⟩,⟨Z1182,Z4568,Z7720,Z1182⟩,⟨Z1841,Z5322,Z1841,Z1841⟩,⟨(R u113 Z2513 113),Z6430,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z595,Z3756,Z7249,Z595⟩,⟨Z1354,Z4956,Z1354,Z1354⟩,⟨Z1995,Z5501,Z1995,Z1995⟩,⟨(R u113 Z2714 113),Z6752,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u127 Z3044 127),Z6890,(R u65 Z116 65)⟩,⟨Z960,(R (R Z4159 u78 78) u103 103),Z7533,Z960⟩,⟨(R u93 Z1486 93),(R Z5096 u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2224,Z5745,Z2224,Z2224⟩⟩,⟨⟨Z316,Z3413,Z6995,Z316⟩,⟨(R u93 Z1076 93),Z4388,Z7649,(R u93 Z1076 93)⟩,⟨Z1734,Z5215,Z1734,Z1734⟩,⟨(R u45 Z2335 45),Z6118,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z512,Z3594,Z7132,Z512⟩,⟨(R u8 Z1207 8),(R Z4632 u103 103),Z7748,(R u8 Z1207 8)⟩,⟨Z1860,(R Z5355 u103 103),Z1860,Z1860⟩,⟨(R u49 Z2530 49),Z6542,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3824,Z7278,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1383,(R Z4983 u103 103),Z1383,Z1383⟩,⟨(R u8 Z2048 8),(R Z5560 u103 103),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u120 Z2775 120),Z6798,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 Z2878 120),Z6824,(R u65 Z23 65)⟩,⟨(R u16 Z783 16),(R Z4051 u78 78),Z7370,(R u16 Z783 16)⟩,⟨Z1413,Z5023,Z1413,Z1413⟩,⟨Z2152,(R Z5617 u103 103),Z2152,Z2152⟩⟩,⟨⟨Z176,(R u64 (R u60 Z3071 60) 64),Z6920,Z176⟩,⟨Z1001,Z4212,Z7569,Z1001⟩,⟨(R u93 Z1531 93),(R Z5128 u78 78),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u60 Z2252 60),Z5962,(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3493,Z7022,(R u16 (R u8 Z364 8) 16)⟩,⟨Z1125,Z4487,Z7675,Z1125⟩,⟨(R Z1812 u103 103),Z5259,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u109 Z2421 109),Z6238,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z557,Z3674,Z7177,Z557⟩,⟨(R u93 Z1287 93),(R Z4910 u78 78),Z7782,(R u93 Z1287 93)⟩,⟨Z1936,Z5420,Z1936,Z1936⟩,⟨(R u49 Z2587 49),Z6683,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z2942 u125 125),Z6843,(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4091 u103 103),Z7495,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u60 Z1432 60),(R Z5061 u78 78),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2178,(R Z5664 u103 103),Z2178,Z2178⟩⟩,⟨⟨(R u65 Z226 65),(R (R u127 (R Z3259 u125 125) 127) u128 128),Z6961,(R u65 Z226 65)⟩,⟨Z1019,Z4260,Z7591,Z1019⟩,⟨(R u93 Z1593 93),(R Z5151 u78 78),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2279,Z6030,Z2279,Z2279⟩⟩,⟨⟨(R u65 Z441 65),Z3531,Z7087,(R u65 Z441 65)⟩,⟨Z1154,Z4534,Z7702,Z1154⟩,⟨Z1829,(R Z5290 u103 103),Z1829,Z1829⟩,⟨(R u49 Z2491 49),Z6378,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z574,Z3719,Z7221,Z574⟩,⟨Z1335,Z4931,Z7820,Z1335⟩,⟨Z1971,Z5464,Z1971,Z1971⟩,⟨(R u60 Z2637 60),Z6729,(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩⟩,⟨⟨⟨Z88,(R Z2995 u124 124),Z6865,Z88⟩,⟨Z924,(R Z4134 u78 78),Z7514,Z924⟩,⟨(R Z1465 u124 124),(R (R Z5080 u78 78) u103 103),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2210,(R Z5717 u103 103),Z2210,Z2210⟩⟩,⟨⟨(R Z296 u72 72),Z3335,Z6979,(R Z296 u72 72)⟩,⟨Z1035,Z4332,Z7633,Z1035⟩,⟨Z1659,Z5194,Z1659,Z1659⟩,⟨(R u109 Z2315 109),Z6078,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z485,Z3570,Z7113,Z485⟩,⟨Z1193,(R Z4591 u103 103),Z7733,Z1193⟩,⟨Z1848,(R Z5332 u103 103),Z1848,Z1848⟩,⟨(R u113 Z2517 113),Z6458,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z605,Z3774,Z7257,Z605⟩,⟨Z1358,Z4960,Z1358,Z1358⟩,⟨Z2000,Z5522,Z2000,Z2000⟩,⟨Z2734,Z6757,Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u60 Z3055 60),Z6894,(R u65 Z126 65)⟩,⟨Z984,(R Z4167 u78 78),Z7539,Z984⟩,⟨(R u93 Z1491 93),(R Z5104 u78 78),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2231,Z5769,Z2231,Z2231⟩⟩,⟨⟨(R Z347 u72 72),Z3424,Z7001,(R Z347 u72 72)⟩,⟨Z1091,Z4404,Z7654,Z1091⟩,⟨Z1749,Z5224,Z1749,Z1749⟩,⟨(R u45 Z2339 45),Z6134,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z531,Z3633,Z7139,Z531⟩,⟨(R u8 Z1218 8),Z4652,Z7752,(R u8 Z1218 8)⟩,⟨Z1864,Z5364,Z1864,Z1864⟩,⟨(R u113 Z2550 113),Z6570,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z696,Z3839,Z7307,Z696⟩,⟨Z1389,Z4989,Z1389,Z1389⟩,⟨(R u120 Z2070 120),Z5572,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2787,Z6803,Z2787,Z2787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R u120 Z2887 120) u128 128),Z6829,(R u65 Z27 65)⟩,⟨(R u16 Z787 16),Z4056,Z7379,(R u16 Z787 16)⟩,⟨(R u60 Z1417 60),(R Z5030 u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2158,(R Z5627 u103 103),Z2158,Z2158⟩⟩,⟨⟨Z183,(R u45 (R u29 Z3125 29) 45),Z6946,Z183⟩,⟨Z1005,Z4220,Z7573,Z1005⟩,⟨(R u29 Z1554 29),(R Z5133 u78 78),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2257,Z5978,Z2257,Z2257⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z3500,Z7028,(R u16 (R u8 Z368 8) 16)⟩,⟨Z1134,Z4515,Z7688,Z1134⟩,⟨(R Z1817 u103 103),Z5263,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u16 Z2453 16),Z6274,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨Z562,Z3682,Z7203,Z562⟩,⟨Z1307,(R Z4915 u78 78),Z7794,Z1307⟩,⟨Z1945,Z5426,Z1945,Z1945⟩,⟨(R u49 Z2591 49),Z6717,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u60 Z2958 60),Z6849,(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4103,Z7501,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1442,(R (R Z5065 u78 78) u103 103),Z1442,Z1442⟩,⟨Z2183,(R Z5672 u103 103),Z2183,Z2183⟩⟩,⟨⟨Z247,(R u64 (R u60 Z3276 60) 64),Z6965,Z247⟩,⟨Z1023,Z4280,Z7599,Z1023⟩,⟨(R u16 Z1623 16),(R Z5158 u78 78),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R Z2289 u124 124),Z6047,(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨Z459,Z3539,Z7091,Z459⟩,⟨Z1169,Z4547,Z7707,Z1169⟩,⟨Z1833,Z5298,Z1833,Z1833⟩,⟨(R u49 Z2505 49),Z6401,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z579,Z3725,Z7235,Z579⟩,⟨Z1344,Z4939,Z7830,Z1344⟩,⟨Z1975,Z5468,Z1975,Z1975⟩,⟨(R u120 Z2661 120),Z6739,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u60 Z3002 60),Z6872,(R u1 Z92 1)⟩,⟨Z930,(R Z4146 u78 78),Z7522,Z930⟩,⟨(R u29 Z1473 29),(R Z5088 u78 78),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2214,(R Z5725 u103 103),Z2214,Z2214⟩⟩,⟨⟨Z300,Z3352,Z6984,Z300⟩,⟨Z1039,(R Z4338 u103 103),Z7637,Z1039⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5199,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2321 109),Z6090,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z500,Z3577,Z7120,Z500⟩,⟨Z1197,Z4603,Z7737,Z1197⟩,⟨Z1852,Z5341,Z1852,Z1852⟩,⟨Z2522,Z6474,Z2522,Z2522⟩⟩,⟨⟨(R Z612 u80 80),Z3800,Z7262,(R Z612 u80 80)⟩,⟨Z1368,Z4969,Z1368,Z1368⟩,⟨Z2030,(R Z5534 u103 103),Z2030,Z2030⟩,⟨(R Z2757 u56 56),Z6767,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u64 (R u60 Z3059 60) 64),Z6898,(R u65 Z130 65)⟩,⟨Z989,(R Z4172 u78 78),Z7543,Z989⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5108 u78 78),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2237,(R Z5789 u103 103),Z2237,Z2237⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3452,Z7006,(R (R Z351 u72 72) u103 103)⟩,⟨Z1106,(R Z4439 u103 103),Z7658,Z1106⟩,⟨Z1759,Z5229,Z1759,Z1759⟩,⟨(R u109 Z2360 109),Z6150,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z537,Z3641,Z7149,Z537⟩,⟨(R u120 Z1234 120),Z4667,Z7760,(R u120 Z1234 120)⟩,⟨Z1868,(R Z5374 u103 103),Z1868,Z1868⟩,⟨(R u113 Z2554 113),Z6602,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z767,Z3866,Z7312,Z767⟩,⟨Z1394,Z5002,Z1394,Z1394⟩,⟨(R u45 Z2084 45),Z5588,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u127 (R u120 Z2815 120) 127),Z6808,(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R u120 Z2891 120) u128 128),Z6833,(R u65 Z31 65)⟩,⟨(R u16 (R u8 Z791 8) 16),Z4075,Z7386,(R u16 (R u8 Z791 8) 16)⟩,⟨(R u60 Z1422 60),Z5040,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2164,Z5638,Z2164,Z2164⟩⟩,⟨⟨(R Z190 u72 72),Z3202,Z6950,(R Z190 u72 72)⟩,⟨Z1009,Z4234,Z7581,Z1009⟩,⟨(R u29 Z1567 29),(R (R Z5140 u78 78) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u60 Z2262 60),Z5994,(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨(R u8 Z372 8),Z3506,Z7059,(R u8 Z372 8)⟩,⟨Z1140,(R Z4522 u103 103),Z7692,Z1140⟩,⟨Z1821,Z5270,Z1821,Z1821⟩,⟨Z2472,Z6354,Z2472,Z2472⟩⟩,⟨⟨(R u16 Z566 16),Z3691,Z7208,(R u16 Z566 16)⟩,⟨Z1321,Z4922,Z7800,Z1321⟩,⟨Z1954,Z5438,Z1954,Z1954⟩,⟨(R u113 Z2605 113),Z6721,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2965,Z6854,(R u65 Z64 65)⟩,⟨Z905,(R Z4122 u78 78),Z7505,Z905⟩,⟨Z1450,(R Z5071 u78 78),Z1450,Z1450⟩,⟨Z2187,Z5696,Z2187,Z2187⟩⟩,⟨⟨Z256,Z3318,Z6971,Z256⟩,⟨Z1027,Z4306,Z7612,Z1027⟩,⟨Z1637,(R (R Z5166 u78 78) u103 103),Z1637,Z1637⟩,⟨(R Z2294 u124 124),Z6054,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z472,Z3545,Z7098,Z472⟩,⟨Z1177,(R Z4559 u103 103),Z7714,Z1177⟩,⟨Z1837,Z5316,Z1837,Z1837⟩,⟨(R u113 Z2509 113),Z6414,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u16 Z584 16),Z3735,Z7242,(R u16 Z584 16)⟩,⟨Z1348,Z4945,Z7840,Z1348⟩,⟨Z1987,Z5476,Z1987,Z1987⟩,⟨(R Z2678 u124 124),Z6743,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u127 Z3037 127),Z6881,(R u1 Z102 1)⟩,⟨Z934,(R Z4152 u78 78),Z7526,Z934⟩,⟨(R u29 Z1480 29),(R Z5092 u78 78),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨Z2220,Z5733,Z2220,Z2220⟩⟩,⟨⟨(R u8 Z309 8),Z3363,Z6990,(R u8 Z309 8)⟩,⟨(R u29 Z1044 29),Z4352,Z7645,(R u29 Z1044 29)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5208,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6106,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R Z508 u78 78),Z3585,Z7128,(R Z508 u78 78)⟩,⟨Z1202,(R Z4623 u103 103),Z7742,Z1202⟩,⟨Z1856,Z5347,Z1856,Z1856⟩,⟨(R u49 Z2526 49),Z6533,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z617 u80 80),Z3816,Z7269,(R Z617 u80 80)⟩,⟨Z1377,Z4974,Z1377,Z1377⟩,⟨(R u8 Z2037 8),Z5544,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u120 Z2771 120),Z6793,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),(R u64 (R u60 Z3063 60) 64),Z6907,(R u8 Z147 8)⟩,⟨Z993,Z4190,Z7548,Z993⟩,⟨(R u29 Z1506 29),(R Z5116 u78 78),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2241,(R Z5823 u103 103),Z2241,Z2241⟩⟩,⟨⟨(R u8 Z356 8),Z3458,Z7011,(R u8 Z356 8)⟩,⟨Z1114,Z4450,Z7664,Z1114⟩,⟨Z1763,Z5236,Z1763,Z1763⟩,⟨(R u45 Z2384 45),Z6182,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z543,Z3647,Z7154,Z543⟩,⟨(R u120 Z1242 120),Z4687,Z7771,(R u120 Z1242 120)⟩,⟨(R u45 Z1885 45),(R Z5382 u103 103),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2558 113),Z6630,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z773 u80 80),Z3875,Z7325,(R Z773 u80 80)⟩,⟨Z1402,Z5006,Z1402,Z1402⟩,⟨(R u109 Z2116 109),Z5603,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u127 (R u120 Z2822 120) 127),Z6812,(R u127 (R u120 Z2822 120) 127),(R u127 (R u120 Z2822 120) 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39590 ok39590)
