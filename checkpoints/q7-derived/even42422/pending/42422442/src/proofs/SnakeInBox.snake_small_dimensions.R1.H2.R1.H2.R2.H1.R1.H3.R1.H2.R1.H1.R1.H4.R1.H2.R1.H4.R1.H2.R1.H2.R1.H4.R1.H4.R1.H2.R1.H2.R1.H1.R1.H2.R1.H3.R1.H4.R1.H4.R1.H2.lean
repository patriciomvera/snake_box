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
private def s20557 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359055) (lf 57349) (lf 57349)) (node (lf 100617059377319) (lf 7527136372163099492404) (lf 100617059377319) (lf 100617059377319)) (lf 106115624272048) (lf 123710025179345)) (node (node (lf 110511187370119) (lf 1134996726899245086) (lf 110511187370119) (lf 110511187370119)) (node (lf 103915728511117) (lf 6124958618387998687240) (lf 103915728511117) (lf 103915728511117)) (lf 128107668906183) (lf 1908841)) (node (node (lf 1543675923) (lf 8265060162915189489688) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337380) (lf 6789194530728616263694) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 123159329734856) (lf 1135041812513980628)) (node (node (lf 3825410057) (lf 6420241649148895789096) (lf 3825410057) (lf 3825410057)) (node (lf 106115288703145) (lf 6789194543922755797030) (lf 106115288703145) (lf 106115288703145)) (lf 6510288981) (lf 3293449))) (node (node (node (lf 1597587) (lf 3178841) (lf 1597587) (lf 1597587)) (node (lf 31338833174537) (lf 8265006136212335362102) (lf 31338833174537) (lf 31338833174537)) (lf 117111478853765) (lf 1876131)) (node (node (lf 13624254603) (lf 112163272900684) (lf 13624254603) (lf 13624254603)) (node (lf 97318524510351) (lf 9002758780282980319240) (lf 97318524510351) (lf 97318524510351)) (lf 8560262142083443769480) (lf 68726792233005)) (node (node (lf 10268876933) (lf 9297915704756752678942) (lf 10268876933) (lf 10268876933)) (node (lf 31339772698647) (lf 9002947934765865107470) (lf 31339772698647) (lf 31339772698647)) (lf 102762974726248130400632852) (lf 974965)) (node (node (lf 972878684850667668) (lf 8265042157312772997160) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564861) (lf 9002902921859335503928) (lf 1564861) (lf 1564861)) (lf 123709622395033) (lf 3260711))) (node (node (node (lf 11074183301) (lf 3342703) (lf 11074183301) (lf 11074183301)) (node (lf 128105521160359) (lf 8265060184905422045248) (lf 128105521160359) (lf 128105521160359)) (lf 963880284776317062) (lf 7315693637)) (node (node (lf 5301854223) (lf 7895918115857467949080) (lf 5301854223) (lf 5301854223)) (node (lf 26941189365801) (lf 8560226073697495678984) (lf 26941189365801) (lf 26941189365801)) (lf 112713566560397) (lf 1958123)) (node (node (lf 87421443301523) (lf 7896017198347805163550) (lf 87421443301523) (lf 87421443301523)) (node (lf 135801968320663) (lf 7674593222366639472676) (lf 135801968320663) (lf 135801968320663)) (lf 9003002017000365523092) (lf 860217)) (node (node (lf 122056462221454) (lf 7822284272944942678060) (lf 122056462221454) (lf 122056462221454)) (node (lf 12685058221) (lf 9003056061838852423768) (lf 12685058221) (lf 12685058221)) (lf 1728715) (lf 3506485))) (node (node (node (lf 13355786375) (lf 878288798956634136) (lf 13355786375) (lf 13355786375)) (node (lf 11745452171) (lf 9298167929425630068808) (lf 11745452171) (lf 11745452171)) (lf 57729796874309) (lf 7047274535)) (node (node (lf 122889) (lf 8264952076524132401176) (lf 122889) (lf 122889)) (node (lf 12953460905) (lf 6789140487533087719438) (lf 12953460905) (lf 12953460905)) (lf 100949364644900102929465358) (lf 1990771)) (node (node (lf 7896026202252887867526) (lf 900806792127774750) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35737953542169) (lf 7674674287159932289060) (lf 35737953542169) (lf 35737953542169)) (lf 135804116164807) (lf 16510730430)) (node (node (lf 1351717) (lf 864786791201767470) (lf 1351717) (lf 1351717)) (lf 12819292319) (lf 2072797) (lf 3195205)))) (node (node (node (node (lf 1138821) (lf 3244369) (lf 1138821) (lf 1138821)) (node (lf 6715398561535624495238) (lf 8265006135112823734324) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1614019) (lf 123709958095056)) (node (node (lf 110512261111941) (lf 1008913530592428078) (lf 110512261111941) (lf 110512261111941)) (node (lf 8707655931444491223180) (lf 8559928836122088685576) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 128107132035269) (lf 15638257833)) (node (node (lf 14161191059) (lf 7896161310237346398232) (lf 14161191059) (lf 14161191059)) (node (lf 101716973740181) (lf 8707655914397899292686) (lf 101716973740181) (lf 101716973740181)) (lf 14295916691) (lf 9298262528114529304756)) (node (node (lf 84122774184073) (lf 7084333443002902364200) (lf 84122774184073) (lf 84122774184073)) (node (lf 7084382990303170461848) (lf 7674674288259443916838) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 6510288921) (lf 3440913))) (node (node (node (lf 1409359877) (lf 3440987) (lf 1409359877) (lf 1409359877)) (node (lf 57728185999397) (lf 8265096208204882935862) (lf 57728185999397) (lf 57728185999397)) (lf 8412634141899923931268) (lf 1892515)) (node (node (lf 1155085) (lf 1135030262339436640) (lf 1155085) (lf 1155085)) (node (lf 131403519221927) (lf 7674674271766769500168) (lf 131403519221927) (lf 131403519221927)) (lf 15772262603) (lf 15906726061)) (node (node (lf 14295408773) (lf 7895981169550786134046) (lf 14295408773) (lf 14295408773)) (node (lf 93696104730989123407855654) (lf 6493992585651732906004) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 119311307530389) (lf 974953)) (node (node (lf 12684796045) (lf 8265105207707556298792) (lf 12684796045) (lf 12684796045)) (node (lf 1564843) (lf 7674737355146901635140) (lf 1564843) (lf 1564843)) (lf 1008925627905540248) (lf 3506473))) (node (node (node (lf 1006706695) (lf 3408249) (lf 1006706695) (lf 1006706695)) (node (lf 128105521225897) (lf 1008911876090347584) (lf 128105521225897) (lf 128105521225897)) (lf 1646665) (lf 15638241477)) (node (node (lf 43433863536651) (lf 7895963151853741735960) (lf 43433863536651) (lf 43433863536651)) (node (lf 4362477615) (lf 9003056017858387312648) (lf 4362477615) (lf 4362477615)) (lf 121509793800333) (lf 16040960209)) (node (node (lf 100615985504407) (lf 7379517371482252951582) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076626847213796245654) (lf 9076545771971115532324) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 65426915254295) (lf 1024123)) (node (node (lf 4362330137) (lf 8265060173910305767468) (lf 4362330137) (lf 4362330137)) (lf 16980091053) (lf 6241820749) (lf 3473719))) (node (node (node (lf 11208417415) (lf 1134996726496591896) (lf 11208417415) (lf 11208417415)) (node (lf 59926672416781) (lf 8265105231896812109908) (lf 59926672416781) (lf 59926672416781)) (lf 57729259970569) (lf 7986798631)) (node (node (lf 663567) (lf 7379562404179991855128) (lf 663567) (lf 663567)) (node (lf 12282405043) (lf 7969732108252646506510) (lf 12282405043) (lf 12282405043)) (lf 53331750412365) (lf 16577880275)) (node (node (lf 13745439023113) (lf 7896125284738862252062) (lf 13745439023113) (lf 13745439023113)) (node (lf 3825639449) (lf 7969876235535350530084) (lf 3825639449) (lf 3825639449)) (lf 8191327264458147414166) (lf 1024097)) (node (node (lf 125905692598437) (lf 9298023799943902789678) (lf 125905692598437) (lf 125905692598437)) (lf 1564831) (lf 6376054815) (lf 3211591)))) (node (node (node (node (lf 1138823) (lf 3473749) (lf 1138823) (lf 1138823)) (node (lf 8486322024707295297670) (lf 8265060178308352278580) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1613893) (lf 827427)) (node (node (lf 900812293645844612) (lf 900825489529700416) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 26941189316623) (lf 6493992579054663139336) (lf 26941189316623) (lf 26941189316623)) (lf 128107668971721) (lf 7449976939)) (node (node (lf 1220629) (lf 9298167903037351002136) (lf 1220629) (lf 1220629)) (node (lf 103916265447573) (lf 7305793436785970806798) (lf 103916265447573) (lf 103916265447573)) (lf 46734814781461) (lf 7986667575)) (node (node (lf 119307280507017) (lf 7379517376979811090472) (lf 119307280507017) (lf 119307280507017)) (node (lf 864792845495894168) (lf 7674737338654227218470) (lf 864792845495894168) (lf 864792845495894168)) (lf 119311441764553) (lf 3326231))) (node (node (node (lf 4630683653) (lf 3195235) (lf 4630683653) (lf 4630683653)) (node (lf 89464347826474012186542088) (lf 900825483825446976) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 47834058006599) (lf 1990851)) (node (node (lf 13758472331) (lf 6420178589958019465240) (lf 13758472331) (lf 13758472331)) (node (lf 131403384971407) (lf 7305793433487435923464) (lf 131403384971407) (lf 131403384971407)) (lf 59928551710789) (lf 16980484301)) (node (node (lf 47830836387863) (lf 7084333437505344225310) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107957911) (lf 7231862349700968775702) (lf 101717107957911) (lf 101717107957911)) (lf 134704738771141) (lf 7986815033)) (node (node (lf 14765490324) (lf 7895990184446622285868) (lf 14765490324) (lf 14765490324)) (node (lf 4362575917) (lf 7969930296323065118788) (lf 4362575917) (lf 4362575917)) (lf 680011) (lf 3506477))) (node (node (node (lf 2617368583) (lf 3375485) (lf 2617368583) (lf 2617368583)) (node (lf 8560118009301034123428) (lf 9298113881832055013440) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 40136939708425) (lf 15906676901)) (node (node (lf 783713206178758790) (lf 7084333434206809341976) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 97318524526761) (lf 7674584201973245181964) (lf 97318524526761) (lf 97318524526761)) (lf 8707800064226900869260) (lf 16040730801)) (node (node (lf 118209782161559) (lf 7379562407478526738462) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737953558581) (lf 7674638258362913259556) (lf 35737953558581) (lf 35737953558581)) (lf 103367511432038939215052822) (lf 139104597410012)) (node (node (lf 532505) (lf 9298122878036193493036) (lf 532505) (lf 532505)) (lf 4228309039) (lf 15101305037) (lf 3391803))) (node (node (node (lf 1122313) (lf 878301993499017246) (lf 1122313) (lf 1122313)) (node (lf 90673421238059478307651596) (lf 738668412469018638) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 57730333745161) (lf 15638257863)) (node (node (lf 401421) (lf 7896071238244798824472) (lf 401421) (lf 401421)) (node (lf 16308953267) (lf 9002749776382260445198) (lf 16308953267) (lf 16308953267)) (lf 5436448841) (lf 8389566549)) (node (node (lf 3825410071) (lf 1008893184392675358) (lf 3825410071) (lf 3825410071)) (node (lf 3825541145) (lf 7969930278730879074340) (lf 3825541145) (lf 3825541145)) (lf 9076798001593970114710) (lf 3187075)) (node (node (lf 8412490009117514285188) (lf 1135002771931119662) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 532537) (lf 15101321375) (lf 3342663)))) (node (node (node (node (lf 1204363) (lf 3408215) (lf 1204363) (lf 1204363)) (node (lf 57727112241189) (lf 8265105214304626065460) (lf 57727112241189) (lf 57727112241189)) (lf 97926681079912863791333380) (lf 1892581)) (node (node (lf 1138699) (lf 954868685058244672) (lf 1138699) (lf 1138699)) (node (lf 91276186993368266130636814) (lf 9002749773083725561864) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 8560262142083443769540) (lf 16040943819)) (node (node (lf 10268876947) (lf 7379454321087469649950) (lf 10268876947) (lf 10268876947)) (node (lf 9002857885867424759956) (lf 7969885230639977381902) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 51132995510293) (lf 16577781975)) (node (node (lf 119309428007061) (lf 7896071247040891846696) (lf 119309428007061) (lf 119309428007061)) (node (lf 516147) (lf 8781623053369664536624) (lf 516147) (lf 516147)) (lf 119311441666201) (lf 3473695))) (node (node (node (lf 13221568645) (lf 3342697) (lf 13221568645) (lf 13221568645)) (node (lf 101716705222823) (lf 9298059838636526469184) (lf 101716705222823) (lf 101716705222823)) (lf 98531217821732469624815622) (lf 7315726437)) (node (node (lf 918828891447050372) (lf 7379409281792660979736) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8781442908838841073806) (lf 7674737322161552801800) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 100344237589254090412032012) (lf 1957999)) (node (node (lf 84022336846697872777953286) (lf 8264925058224903012382) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135802102669479) (lf 9002803823975835500566) (lf 135802102669479) (lf 135802102669479)) (lf 134704470204565) (lf 7852597337)) (node (node (lf 2080563215) (lf 7822230229749414133804) (lf 2080563215) (lf 2080563215)) (node (lf 12953559221) (lf 8560262136579375169606) (lf 12953559221) (lf 12953559221)) (lf 1810643) (lf 3375413))) (node (node (node (lf 4765048839) (lf 3473789) (lf 4765048839) (lf 4765048839)) (node (lf 1400875) (lf 8265060189303468556360) (lf 1400875) (lf 1400875)) (lf 57730333745223) (lf 9003074085041038983332)) (node (node (lf 95668115988614) (lf 7527082313574408159256) (lf 95668115988614) (lf 95668115988614)) (node (lf 12953460911) (lf 6789068429939049660430) (lf 12953460911) (lf 12953460911)) (lf 44535523106831) (lf 15638077617)) (node (node (lf 118208171532423) (lf 7896071241543333707806) (lf 118208171532423) (lf 118208171532423)) (node (lf 35737953558553) (lf 8781442902787499622436) (lf 35737953558553) (lf 35737953558553)) (lf 122610110881943) (lf 1139544861982818492)) (node (node (lf 1351843) (lf 9297969756748374245422) (lf 1351843) (lf 1351843)) (lf 12953575599) (lf 16980353237) (lf 3522875))) (node (node (node (lf 4899151881) (lf 900827138461597726) (lf 4899151881) (lf 4899151881)) (node (lf 95119232770189) (lf 1098979471933243419) (lf 95119232770189) (lf 95119232770189)) (lf 128106595147973) (lf 16040911015)) (node (node (lf 663561) (lf 900803493592891416) (lf 663561) (lf 663561)) (node (lf 29140480991253) (lf 7674593210272011567118) (lf 29140480991253) (lf 29140480991253)) (lf 123709085556937) (lf 139104664576213)) (node (node (lf 1677893641) (lf 9298113863140357341214) (lf 1677893641) (lf 1677893641)) (node (lf 101717107974297) (lf 9002947946860493013028) (lf 101717107974297) (lf 101717107974297)) (lf 53332287348809) (lf 3547567)) (node (node (lf 30239724216359) (lf 9298167915131978907694) (lf 30239724216359) (lf 30239724216359)) (lf 869299194305118384) (lf 1843297) (lf 3440973))))) (node (node (node (node (node (lf 155653) (lf 3408207) (lf 155653) (lf 155653)) (node (lf 100616656707719) (lf 864790089736650804) (lf 100616656707719) (lf 100616656707719)) (lf 106115490054320) (lf 123709890961617)) (node (node (lf 110512261111943) (lf 1008913530189774888) (lf 110512261111943) (lf 110512261111943)) (node (lf 130304007577741) (lf 6493893499862860808200) (lf 130304007577741) (lf 130304007577741)) (lf 119310502125705) (lf 7047028777)) (node (node (lf 3422740499) (lf 9298077831044803428376) (lf 3422740499) (lf 3422740499)) (node (lf 93091568025198314593337364) (lf 7674638246268285353998) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 5839167571) (lf 1135041812513980596)) (node (node (lf 5972893705) (lf 7084324435803647606824) (lf 5972893705) (lf 5972893705)) (node (lf 106115288703129) (lf 7969786164642314584102) (lf 106115288703129) (lf 106115288703129)) (lf 5973385289) (lf 3326217))) (node (node (node (lf 7158066364012550996100) (lf 3277145) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728185999399) (lf 9298023804341949300790) (lf 57728185999399) (lf 57728185999399)) (lf 125908377247941) (lf 1925351)) (node (node (lf 11476787339) (lf 117653516173347) (lf 11476787339) (lf 11476787339)) (node (lf 131403519221931) (lf 7674638242969750470664) (lf 131403519221931) (lf 131403519221931)) (lf 8560262142083443753096) (lf 13429720636300764741676)) (node (node (lf 12147957909) (lf 6420241643651337650206) (lf 12147957909) (lf 12147957909)) (node (lf 65424767508519) (lf 8560262105793049591822) (lf 65424767508519) (lf 65424767508519)) (lf 102762974708232082422267924) (lf 7986913385)) (node (node (lf 972878684850667656) (lf 8265060171711282511912) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1548467) (lf 9002947957855609290808) (lf 1548467) (lf 1548467)) (lf 1008925627905638600) (lf 3309863))) (node (node (node (lf 13221666949) (lf 3482023) (lf 13221666949) (lf 13221666949)) (node (lf 128104447402121) (lf 9298077853035035983936) (lf 128104447402121) (lf 128104447402121)) (lf 1035937878814244998) (lf 7852564549)) (node (node (lf 5301985295) (lf 8264852997332330070040) (lf 5301985295) (lf 5301985295)) (node (lf 35737416622125) (lf 9002947931467330224136) (lf 35737416622125) (lf 35737416622125)) (lf 130305886871693) (lf 1958119)) (node (node (lf 100615582834835) (lf 8264952079822667284510) (lf 100615582834835) (lf 100615582834835)) (node (lf 7010591510958326464662) (lf 7969741127546529169444) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1761367) (lf 729145)) (node (node (lf 122058542669974) (lf 7896071249239915102252) (lf 122058542669974) (lf 122058542669974)) (lf 1548469) (lf 122060556353738) (lf 3522869))) (node (node (node (lf 10134610055) (lf 864780748853870616) (lf 10134610055) (lf 10134610055)) (node (lf 15772016811) (lf 1008918473160114252) (lf 15772016811) (lf 15772016811)) (lf 44535120437257) (lf 7449927751)) (node (node (lf 3288457225) (lf 7084369463003828371480) (lf 3288457225) (lf 3288457225)) (node (lf 864788446912544936) (lf 7231862345302922264590) (lf 864788446912544936) (lf 864788446912544936)) (lf 100949364644900102929432590) (lf 16577896691)) (node (node (lf 7896026205551489900678) (lf 7822320294045380313118) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4362543157) (lf 8560118002699601379364) (lf 4362543157) (lf 4362543157)) (lf 135804116164759) (lf 16510599358)) (node (node (lf 29140078370853) (lf 7822284274044454305838) (lf 29140078370853) (lf 29140078370853)) (lf 1564855) (lf 6510338135) (lf 3293509)))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 1204357) (lf 1204357)) (node (lf 8486322024707362447522) (lf 9298023803242437673012) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 1630403) (lf 123709958062288)) (node (node (lf 110512261243017) (lf 864790095440904244) (lf 110512261243017) (lf 110512261243017)) (node (lf 8707709976289488486540) (lf 8707502788712033533960) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 128107668906181) (lf 15638241449)) (node (node (lf 12013723795) (lf 8265096191712208519192) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025331) (lf 9002803819577788989454) (lf 134702591025331) (lf 134702591025331)) (lf 14430134419) (lf 1135041811574325428)) (node (node (lf 101715094462613) (lf 7895990182247599030312) (lf 101715094462613) (lf 101715094462613)) (node (lf 864792845495992488) (lf 8560118003799113007142) (lf 864792845495992488) (lf 864792845495992488)) (lf 5973286937) (lf 3195157))) (node (node (node (lf 2483101701) (lf 3318163) (lf 2483101701) (lf 2483101701)) (node (lf 57727112224777) (lf 8265105215404137693238) (lf 57727112224777) (lf 57727112224777)) (lf 8412670170696942895236) (lf 1990891)) (node (node (lf 3020005387) (lf 1135030264486920288) (lf 3020005387) (lf 3020005387)) (node (lf 105015240155279) (lf 7969822176946659196936) (lf 105015240155279) (lf 105015240155279)) (lf 13758980235) (lf 16980484325)) (node (node (lf 14295670933) (lf 8264916051025648255006) (lf 14295670933) (lf 14295670933)) (node (lf 93696104730989123407855638) (lf 7674584206371291693076) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 134704470319301) (lf 974937)) (node (node (lf 14832279693) (lf 9298122875837170237480) (lf 14832279693) (lf 14832279693)) (node (lf 1466539) (lf 7969885260326791331908) (lf 1466539) (lf 1466539)) (lf 1008925627771322520) (lf 3391789))) (node (node (node (lf 1543577607) (lf 3449251) (lf 1543577607) (lf 1543577607)) (node (lf 128104984289417) (lf 1135012667535769664) (lf 128104984289417) (lf 128104984289417)) (lf 44535120453701) (lf 15638241445)) (node (node (lf 43433863667727) (lf 8264898033328603856920) (lf 43433863667727) (lf 43433863667727)) (node (lf 3288703017) (lf 6051171644292049518604) (lf 3288703017) (lf 3288703017)) (lf 130305886822541) (lf 16040960177)) (node (node (lf 118208171548823) (lf 7896026205547059920926) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076653869361651826838) (lf 6789194542823244169252) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 65426780905495) (lf 2072701)) (node (node (lf 532511) (lf 1008900880974069804) (lf 532511) (lf 532511)) (lf 2072765) (lf 8389369941) (lf 3506487))) (node (node (node (lf 13355901063) (lf 878294296917508126) (lf 13355901063) (lf 13355901063)) (node (lf 90671650296583557193433100) (lf 9298167936022699835476) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 57730333810761) (lf 6912794663)) (node (node (lf 5436219407) (lf 7527136356769936703512) (lf 5436219407) (lf 5436219407)) (node (lf 12148170899) (lf 8560027918612425900046) (lf 12148170899) (lf 12148170899)) (lf 5436465229) (lf 16577880243)) (node (node (lf 31337759301653) (lf 8265060166213724373022) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953443865) (lf 7674737337554715590692) (lf 35737953443865) (lf 35737953443865)) (lf 9076798002144061571222) (lf 1024065)) (node (node (lf 99517145063557) (lf 8265042160611307880494) (lf 99517145063557) (lf 99517145063557)) (lf 1581121) (lf 6375989279) (lf 3227975)))) (node (node (node (node (lf 1204359) (lf 3490133) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 1008905279020580916) (lf 1384489) (lf 1384489)) (lf 46734412161093) (lf 843843)) (node (node (lf 7379454317793297612932) (lf 900827140743299136) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 61026184060967) (lf 6789140484234552836104) (lf 61026184060967) (lf 61026184060967)) (lf 119311039013001) (lf 16040960235)) (node (node (lf 10182836929063844724740) (lf 6420223629252828135454) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 134702591025301) (lf 7969876223440722624526) (lf 134702591025301) (lf 134702591025301)) (lf 64327403610181) (lf 13798700558169410289718)) (node (node (lf 119309428007063) (lf 819747496393097256) (lf 119309428007063) (lf 119309428007063)) (node (lf 864792845361676440) (lf 8781623047872106397734) (lf 864792845361676440) (lf 864792845361676440)) (lf 119311441764505) (lf 3424537))) (node (node (node (lf 9463472261) (lf 3178857) (lf 9463472261) (lf 9463472261)) (node (lf 89464347826477860678565896) (lf 7822320312737077985344) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 98531217821735768226848834) (lf 1990819)) (node (node (lf 11610988677) (lf 6641539518842936737816) (lf 11610988677) (lf 11610988677)) (node (lf 131403384938639) (lf 7674728314962298044424) (lf 131403384938639) (lf 131403384938639)) (lf 59928820162629) (lf 16980484269)) (node (node (lf 47832447000599) (lf 7379481342685233922078) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802102669491) (lf 7305649325995941199894) (lf 135802102669491) (lf 135802102669491)) (lf 119311307415701) (lf 958569)) (node (node (lf 14765490316) (lf 8264925065921484406828) (lf 14765490316) (lf 14765490316)) (node (lf 4094074925) (lf 8560226106682844512324) (lf 4094074925) (lf 4094074925)) (lf 679963) (lf 3522861))) (node (node (node (lf 4764852231) (lf 3391869) (lf 4764852231) (lf 4764852231)) (node (lf 8560081976655523119240) (lf 8265105220901695832128) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 48933703852103) (lf 16443547845)) (node (node (lf 86871016292486) (lf 7379481339386699038744) (lf 86871016292486) (lf 86871016292486)) (node (lf 106114751783085) (lf 7674638245168773726220) (lf 106114751783085) (lf 106114751783085)) (lf 8707854107422429315212) (lf 15906709713)) (node (node (lf 100615985488019) (lf 7527136360068471586846) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339772813353) (lf 7969786163542802956324) (lf 31339772813353) (lf 31339772813353)) (lf 135804250415315) (lf 139104597409980)) (node (node (lf 794649) (lf 9298167914032467279916) (lf 794649) (lf 794649)) (lf 4228309023) (lf 16980386013) (lf 3440955))) (node (node (node (lf 1677795335) (lf 864780749256523806) (lf 1677795335) (lf 1677795335)) (node (lf 90673421238059478307602444) (lf 936838887815544859) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 99135754527527676485877768) (lf 15638257831)) (node (node (lf 663565) (lf 8265006119719660945432) (lf 663565) (lf 663565)) (node (lf 8929043885775664726162) (lf 9076536752677232869390) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 6510223437) (lf 8389566517)) (node (node (lf 5972893719) (lf 1134993975838097438) (lf 5972893719) (lf 5972893719)) (node (lf 94298575369917379513745432) (lf 8560226089090658467876) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (lf 1777753) (lf 3195139)) (node (node (lf 8412526037914533249156) (lf 8265096203806836424750) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 532529) (lf 1827031) (lf 3408201)))) (node (node (node (node (lf 1335435) (lf 3424599) (lf 1335435) (lf 1335435)) (node (lf 31339370061863) (lf 9298167918430513791028) (lf 31339370061863) (lf 31339370061863)) (lf 97926681115941660810297348) (lf 1925349)) (node (node (lf 1006739467) (lf 1008911880586788928) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943850287122169894) (lf 6494001586253917896712) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 7969930299079227113608) (lf 16040943787)) (node (node (lf 99516071190675) (lf 756691604051656734) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002839869819446395028) (lf 8560181040999756775438) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 64327135043605) (lf 16577781943)) (node (node (lf 119309428007049) (lf 8265006128515753967656) (lf 119309428007049) (lf 119309428007049)) (node (lf 417835) (lf 9002983982254581809200) (lf 417835) (lf 417835)) (lf 123709622493385) (lf 3490079))) (node (node (node (lf 10000375941) (lf 3309933) (lf 10000375941) (lf 10000375941)) (node (lf 97318121824393) (lf 918839882334961728) (lf 97318121824393) (lf 97318121824393)) (lf 98531217821735768159698950) (lf 7852597349)) (node (node (lf 1171471) (lf 7526983234382605828120) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715651726) (lf 7969885227341442498568) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 100344827939109294114947084) (lf 1648378493627318350)) (node (node (lf 84023517438318590189256710) (lf 9297942726354516951070) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 135802102669463) (lf 9002839852772854530070) (lf 135802102669463) (lf 135802102669463)) (lf 9003002018649834406084) (lf 7852597305)) (node (node (lf 86441664369572064459407374) (lf 8264952087519248678956) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953559213) (lf 8560262142076933308496) (lf 12953559213) (lf 12953559213)) (lf 1810635) (lf 3391797))) (node (node (node (lf 9597689991) (lf 3539325) (lf 9597689991) (lf 9597689991)) (node (lf 3154485291) (lf 963880277192065096) (lf 3154485291) (lf 3154485291)) (lf 48933166964745) (lf 7449944167)) (node (node (lf 783713206178758790) (lf 810731501045317656) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 106114751766697) (lf 6051207674188580175886) (lf 106114751766697) (lf 106114751766697)) (lf 61028197556295) (lf 130857723298000)) (node (node (lf 118209782210711) (lf 8265006123018195828766) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362543159) (lf 9002803831672416895012) (lf 4362543159) (lf 4362543159)) (lf 135804250415303) (lf 16577847519)) (node (node (lf 1368227) (lf 8264961095818015064110) (lf 1368227) (lf 1368227)) (lf 12953575583) (lf 1810645) (lf 3350935))) (node (node (node (lf 4899282953) (lf 89620801503262) (lf 4899282953) (lf 4899282953)) (node (lf 130303739125901) (lf 6493884492663606050824) (lf 130303739125901) (lf 130303739125901)) (lf 110514274869385) (lf 16577781959)) (node (node (lf 663601) (lf 7822320290746845429784) (lf 663601) (lf 663601)) (node (lf 64324987412517) (lf 7969741115451901263886) (lf 64324987412517) (lf 64324987412517)) (lf 14027432137) (lf 139104664576181)) (node (node (lf 3825410069) (lf 8265105202209998159902) (lf 3825410069) (lf 3825410069)) (node (lf 106115288719529) (lf 9076734923155465437220) (lf 106115288719529) (lf 106115288719529)) (lf 6510288983) (lf 3178761)) (node (node (lf 88859811084653856798556166) (lf 7084369478396991160372) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 869299194305118384) (lf 6510288977) (lf 3457357))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440975) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100617059360903) (lf 7822284277342989189172) (lf 100617059360903) (lf 100617059360903)) (lf 565315) (lf 1013431976714764496)) (node (node (lf 92919001325701) (lf 1008913530458210348) (lf 92919001325701) (lf 92919001325701)) (node (lf 6936768500368374268044) (lf 7231763262812585050120) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 128106595147913) (lf 13282128667113555558440)) (node (node (lf 10134659219) (lf 963853888912998424) (lf 10134659219) (lf 10134659219)) (node (lf 93091568007182266614972436) (lf 7969786151448175050766) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 14430150867) (lf 1135041812513849524)) (node (node (lf 48932092846089) (lf 7895981175048344272936) (lf 48932092846089) (lf 48932092846089)) (node (lf 101716973658265) (lf 8560081975002093977638) (lf 101716973658265) (lf 101716973658265)) (lf 5973385241) (lf 3375377))) (node (node (node (lf 1089541) (lf 3359067) (lf 1089541) (lf 1089541)) (node (lf 57727112241161) (lf 900819986267308086) (lf 57727112241161) (lf 57727112241161)) (lf 8412670172896167502018) (lf 1990887)) (node (node (lf 13624270987) (lf 138551552344142) (lf 13624270987) (lf 13624270987)) (node (lf 105015240155303) (lf 8560081958509419560968) (lf 105015240155303) (lf 105015240155303)) (lf 1663051) (lf 16980484331)) (node (node (lf 14295441557) (lf 7084324430306089467934) (lf 14295441557) (lf 14295441557)) (node (lf 65424633159703) (lf 8781623034677966864398) (lf 65424633159703) (lf 65424633159703)) (lf 102762974726248130400518164) (lf 7986913369)) (node (node (lf 972878684850651272) (lf 963862685006020648) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1548459) (lf 9002983986652628320312) (lf 1548459) (lf 1548459)) (lf 1008925627905638552) (lf 3326247))) (node (node (node (lf 13221798021) (lf 3252619) (lf 13221798021) (lf 13221798021)) (node (lf 128104447385737) (lf 954868679756595264) (lf 128104447385737) (lf 128104447385737)) (lf 8486466154191170060422) (lf 15906709733)) (node (node (lf 25840603750411) (lf 9297870665461944008728) (lf 25840603750411) (lf 25840603750411)) (node (lf 3288719405) (lf 8560262102494514708488) (lf 3288719405) (lf 3288719405)) (lf 121510062301381) (lf 1958063)) (node (node (lf 118207768879251) (lf 9297969747952281223198) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651925158) (lf 8560036937906308562980) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 65426915254343) (lf 7047159865)) (node (node (lf 122058542669966) (lf 8265006130714777223212) (lf 122058542669966) (lf 122058542669966)) (lf 16980091061) (lf 1810525) (lf 3359031))) (node (node (node (lf 11208351879) (lf 963877532842246168) (lf 11208351879) (lf 11208351879)) (node (lf 8633859947400709554314) (lf 8265105227498765598796) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 57730333745221) (lf 7449927719)) (node (node (lf 5435940873) (lf 7379517368183718068248) (lf 5435940873) (lf 5435940873)) (node (lf 1466419) (lf 7305649321597894688782) (lf 1466419) (lf 1466419)) (lf 1712209) (lf 16443662547)) (node (node (lf 1253401) (lf 8265042151815214858270) (lf 1253401) (lf 1253401)) (node (lf 31339638497305) (lf 9002839860469435924516) (lf 31339638497305) (lf 31339638497305)) (lf 135804653068487) (lf 15973728446)) (node (node (lf 99517413531813) (lf 7896071250339426730030) (lf 99517413531813) (lf 99517413531813)) (lf 12819226783) (lf 6510338127) (lf 3342661)))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 1335429) (lf 1335429)) (node (lf 8486285992611741450374) (lf 900818886755680308) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1663171) (lf 123709823844560)) (node (node (lf 756688309476966532) (lf 1008913530995081268) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 8707709974640019669132) (lf 9002650693891923230728) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 119310502109321) (lf 15638012073)) (node (node (lf 14161207443) (lf 8265105198911463276568) (lf 14161207443) (lf 14161207443)) (node (lf 99517816152213) (lf 9076590795872761413646) (lf 99517816152213) (lf 99517816152213)) (lf 8929188018558074372242) (lf 2023543)) (node (node (lf 119307280507029) (lf 8264925063722461151272) (lf 119307280507029) (lf 119307280507029)) (node (lf 864792845495992472) (lf 9002839861568947552294) (lf 864792845495992472) (lf 864792845495992472)) (lf 103971162662587912732344344) (lf 3162391))) (node (node (node (lf 4630585349) (lf 3514795) (lf 4630585349) (lf 4630585349)) (node (lf 31339370061833) (lf 9298167919530025418806) (lf 31339370061833) (lf 31339370061833)) (lf 8412670172895966150788) (lf 1925315)) (node (node (lf 5167751181) (lf 6198817661073102192664) (lf 5167751181) (lf 5167751181)) (node (lf 131403519221903) (lf 8560117987306438590472) (lf 131403519221903) (lf 131403519221903)) (lf 1053954476615417994) (lf 15906676941)) (node (node (lf 7822230218758660702340) (lf 9297933719155262193694) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93696104703966975552176150) (lf 6125057705276382412822) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 134705007239381) (lf 974905)) (node (node (lf 12617678988) (lf 9298167911833444024360) (lf 12617678988) (lf 12617678988)) (node (lf 104466222563498) (lf 8560181070686570725444) (lf 104466222563498) (lf 104466222563498)) (lf 761939) (lf 3440941))) (node (node (node (lf 2617319431) (lf 3187075) (lf 2617319431) (lf 2617319431)) (node (lf 128105521160329) (lf 7896161332227578953792) (lf 128105521160329) (lf 128105521160329)) (lf 48933166964805) (lf 16443613413)) (node (node (lf 96217938911371) (lf 7084324427007554584600) (lf 96217938911371) (lf 96217938911371)) (node (lf 4362477613) (lf 6051207673089068548108) (lf 4362477613) (lf 4362477613)) (lf 8707854109071898132676) (lf 16040927441)) (node (node (lf 100615582834823) (lf 8264961087021922041886) (lf 100615582834823) (lf 100615582834823)) (node (lf 9076653868811560468630) (lf 7231916400593078714404) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 103367511432038939215151174) (lf 8389566573)) (node (node (lf 794655) (lf 8265096202707324796972) (lf 794655) (lf 794655)) (lf 4362592311) (lf 8389369933) (lf 3178809))) (node (node (node (lf 13356032135) (lf 783715955963707422) (lf 13356032135) (lf 13356032135)) (node (lf 90673421238059478307651620) (lf 9298167937122211463254) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 48933703852041) (lf 16040927463)) (node (node (lf 106505) (lf 864774696573861912) (lf 106505) (lf 106505)) (node (lf 16308936883) (lf 8707601871202370748430) (lf 16308936883) (lf 16308936883)) (lf 5436465225) (lf 1108019665060905138)) (node (node (lf 48929945346069) (lf 9298077834343338311710) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362543145) (lf 7969885242734605287460) (lf 4362543145) (lf 4362543145)) (lf 9076770979996205891734) (lf 794689)) (node (node (lf 6641602578041397330052) (lf 8265060175009817395246) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4362543153) (lf 15101321431) (lf 3260743)))) (node (node (node (node (lf 1335431) (lf 3539285) (lf 1335431) (lf 1335431)) (node (lf 31338833174565) (lf 7896161325630509187124) (lf 31338833174565) (lf 31338833174565)) (lf 97926681115943860034904130) (lf 942187)) (node (node (lf 900812294652502150) (lf 918839888039215168) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 61026184060943) (lf 7674584199774221926408) (lf 61026184060943) (lf 61026184060943)) (lf 128107132035209) (lf 15906726091)) (node (node (lf 10182981044251920580612) (lf 6715371534432717832222) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 134702322458773) (lf 8560172033800502018062) (lf 134702322458773) (lf 134702322458773)) (lf 48933972254741) (lf 16577880279)) (node (node (lf 101715094446217) (lf 8264961092519480180776) (lf 101715094446217) (lf 101715094446217)) (node (lf 499763) (lf 9003056034351061729318) (lf 499763) (lf 499763)) (lf 123709622509769) (lf 3408159))) (node (node (node (lf 10000343173) (lf 3211625) (lf 10000343173) (lf 10000343173)) (node (lf 101716168335525) (lf 7896107289032050409536) (lf 101716168335525) (lf 101716168335525)) (lf 98530627489893313900199942) (lf 8929278100447367282850)) (node (node (lf 13758472325) (lf 6715326495137909162008) (lf 13758472325) (lf 13758472325)) (node (lf 7010555477762724118670) (lf 7969876220142187741192) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 44535388872717) (lf 15906480301)) (node (node (lf 47832446984211) (lf 783713201815928862) (lf 47832446984211) (lf 47832446984211)) (node (lf 135802505339063) (lf 7674584207470803320854) (lf 135802505339063) (lf 135802505339063)) (lf 134704738771093) (lf 958553)) (node (node (lf 120958896734348) (lf 7084360466799689891884) (lf 120958896734348) (lf 120958896734348)) (node (lf 8389107765) (lf 8560262135479863541828) (lf 8389107765) (lf 8389107765)) (lf 104576584825608356753915930) (lf 3408175))) (node (node (node (lf 2617434119) (lf 3416479) (lf 2617434119) (lf 2617434119)) (node (lf 8560118005452542083208) (lf 9298122889031309770816) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 57729796874311) (lf 16443547813)) (node (node (lf 95667109314694) (lf 783709903281045528) (lf 95667109314694) (lf 95667109314694)) (node (lf 11879702701) (lf 9003074034455920082956) (lf 11879702701) (lf 11879702701)) (lf 8707854109071898083468) (lf 15906709681)) (node (node (lf 118208171532435) (lf 864777995108745246) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339772813337) (lf 8560081973902582349860) (lf 31339772813337) (lf 31339772813337)) (lf 119311441748119) (lf 139104597278908)) (node (node (lf 794689) (lf 7084360467899201519662) (lf 794689) (lf 794689)) (lf 4228243487) (lf 1843421) (lf 3473723))) (node (node (node (lf 2751537159) (lf 878307491057238046) (lf 2751537159) (lf 2751537159)) (node (lf 97318390292645) (lf 936838890701586468) (lf 97318390292645) (lf 97318390292645)) (lf 99135754527527676485861384) (lf 16577847527)) (node (node (lf 5436219405) (lf 9298023787849274884120) (lf 5436219405) (lf 5436219405)) (node (lf 1482805) (lf 6494001589552452780046) (lf 1482805) (lf 1482805)) (lf 6510223433) (lf 7852433461)) (node (node (lf 31337759301641) (lf 7896161313535881281566) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115288719541) (lf 8707800041680603316260) (lf 106115288719541) (lf 106115288719541)) (lf 53332287348821) (lf 3449251)) (node (node (lf 8412526040113556504708) (lf 8265105211006091182126) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115691389105) (lf 14967038111) (lf 3490121)))) (node (node (node (node (lf 1597579) (lf 3473751) (lf 1597579) (lf 1597579)) (node (lf 26940786663433) (lf 7379562420672666271798) (lf 26940786663433) (lf 26940786663433)) (lf 117111747322053) (lf 1990885)) (node (node (lf 9597722763) (lf 1008913531800387648) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122169870) (lf 6789149491433807593480) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 8560226109437932765320) (lf 1071986469458493610)) (node (node (lf 12147925139) (lf 7895963155152276619294) (lf 12147925139) (lf 12147925139)) (node (lf 9002857885867424645268) (lf 9002902898769591320590) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 102762974726248130400632900) (lf 16577650871)) (node (node (lf 828746454143238280) (lf 9298023796645367906344) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 352283) (lf 9003056039848619868208) (lf 352283) (lf 352283)) (lf 123709622493337) (lf 3162407))) (node (node (node (lf 11074117765) (lf 3285391) (lf 11074117765) (lf 11074117765)) (node (lf 128104984289447) (lf 7822338327135587500096) (lf 128104984289447) (lf 128104984289447)) (lf 118210990497927) (lf 7047258181)) (node (node (lf 2080497675) (lf 711652309242986520) (lf 2080497675) (lf 2080497675)) (node (lf 8781505959783715618958) (lf 8560181037701221892104) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 114912724082885) (lf 1648378493627318318)) (node (node (lf 84023517546404981246148614) (lf 7084360459103108497438) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135801968418983) (lf 6494001601647080685604) (lf 135801968418983) (lf 135801968418983)) (lf 8117540287063797563540) (lf 7852466233)) (node (node (lf 105014031999119) (lf 8264961094718503436332) (lf 105014031999119) (lf 105014031999119)) (node (lf 1581245) (lf 9002983999846767853648) (lf 1581245) (lf 1581245)) (lf 1827027) (lf 3424565))) (node (node (node (lf 10134560903) (lf 3383707) (lf 10134560903) (lf 10134560903)) (node (lf 11745468587) (lf 8265096218100487585864) (lf 11745468587) (lf 11745468587)) (lf 57729259986953) (lf 7986815079)) (node (node (lf 1006739465) (lf 7822230218754297856024) (lf 1006739465) (lf 1006739465)) (node (lf 11879686313) (lf 6125057700878335901710) (lf 11879686313) (lf 11879686313)) (lf 61028197523471) (lf 130857723297968)) (node (node (lf 7895918115861830975622) (lf 9298023791147809767454) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825655849) (lf 9076590807967389319204) (lf 3825655849) (lf 3825655849)) (lf 119311441649815) (lf 16577847487)) (node (node (lf 1400995) (lf 7379562416274619760686) (lf 1400995) (lf 1400995)) (lf 1581247) (lf 16980353229) (lf 3547567))) (node (node (node (lf 79791760605869319544422404) (lf 107212987547678) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 103915728511141) (lf 7674476113383164837896) (lf 103915728511141) (lf 103915728511141)) (lf 119311039013063) (lf 16577781927)) (node (node (lf 10035389090457404407816) (lf 7896107267041817853976) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 64325255864341) (lf 8560036925811680657422) (lf 64325255864341) (lf 64325255864341)) (lf 15101206733) (lf 139104664461525)) (node (node (lf 31337759285257) (lf 9298122870339612098590) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288719513) (lf 9002983975657512042532) (lf 106115288719513) (lf 106115288719513)) (lf 5973401673) (lf 3211529)) (node (node (lf 88859811120682653817520134) (lf 8264961099116549947444) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 106115624304824) (lf 794713) (lf 3490125))))) (node (node (node (node (node (lf 1106053) (lf 3457359) (lf 1106053) (lf 1106053)) (node (lf 127005875364007) (lf 7896071253637961613364) (lf 127005875364007) (lf 127005875364007)) (lf 581699) (lf 123709958095064)) (node (node (lf 110511187370117) (lf 95668451000366) (lf 110511187370117) (lf 110511187370117)) (node (lf 8707709976289488486564) (lf 7969633025762309292040) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 119311039013061) (lf 15638257865)) (node (node (lf 12013707411) (lf 1008889885857792024) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593222676) (lf 8560081961807954444302) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 16309199059) (lf 1103514964915290292)) (node (node (lf 84628054252196339615170568) (lf 8264916056523206393896) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 106115288604825) (lf 9002803832771928522790) (lf 106115288604825) (lf 106115288604825)) (lf 6510288969) (lf 3408145))) (node (node (node (lf 872488965) (lf 3391835) (lf 872488965) (lf 872488965)) (node (lf 31338833158153) (lf 8265060179407863906358) (lf 31338833158153) (lf 31338833158153)) (lf 7822338331541218279556) (lf 1892547)) (node (node (lf 909820592747806859) (lf 1008922877850550356) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 97318524477583) (lf 9002803816279254106120) (lf 97318524477583) (lf 97318524477583)) (lf 5302231115) (lf 15906726093)) (node (node (lf 12147925125) (lf 7379472335485979164702) (lf 12147925125) (lf 12147925125)) (node (lf 93694038668630720082395158) (lf 9002983963562884136974) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 119311307530437) (lf 7986913337)) (node (node (lf 253979) (lf 8265096200508301541416) (lf 253979) (lf 253979)) (node (lf 1564851) (lf 9003056044246666379320) (lf 1564851) (lf 1564851)) (lf 977398781112287384) (lf 3457321))) (node (node (node (lf 1105927) (lf 3309943) (lf 1105927) (lf 1105927)) (node (lf 101716705222793) (lf 963875879145553984) (lf 101716705222793) (lf 101716705222793)) (lf 1035945575395639430) (lf 16443580645)) (node (node (lf 43432789794827) (lf 7379454317788934766616) (lf 43432789794827) (lf 43432789794827)) (node (lf 3288719401) (lf 9002983960264349253640) (lf 3288719401) (lf 3288719401)) (lf 114912724033677) (lf 16040960233)) (node (node (lf 87421443301511) (lf 7084369466302363254814) (lf 87421443301511) (lf 87421443301511)) (node (lf 9076653869361651925142) (lf 9002758795676143108132) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 48934106488855) (lf 13872483031964266987576)) (node (node (lf 253977) (lf 8265042159511796252716) (lf 253977) (lf 253977)) (lf 1548461) (lf 6510321741) (lf 3424567))) (node (node (node (lf 13355835527) (lf 1008913529116033048) (lf 13355835527) (lf 13355835527)) (node (lf 26941055131685) (lf 1008923970718318670) (lf 26941055131685) (lf 26941055131685)) (lf 48933166948361) (lf 7986798663)) (node (node (lf 401423) (lf 8264961083723387158552) (lf 401423) (lf 401423)) (node (lf 3691421747) (lf 7674584203072756809742) (lf 3691421747) (lf 3691421747)) (lf 44535523156041) (lf 16443662515)) (node (node (lf 1677910037) (lf 9298059819944828796958) (lf 1677910037) (lf 1677910037)) (node (lf 3825639465) (lf 7674728330355460833316) (lf 3825639465) (lf 3825639465)) (lf 135804116066455) (lf 135255903944894)) (node (node (lf 95119098552453) (lf 8265006131814288850990) (lf 95119098552453) (lf 95119098552453)) (lf 1564847) (lf 6376054863) (lf 3162439)))) (node (node (node (node (lf 1597573) (lf 3424597) (lf 1597573) (lf 1597573)) (node (lf 8486322021408760414342) (lf 8265042163909842763828) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1728707) (lf 843877)) (node (node (lf 900803497552822404) (lf 1008913531129298998) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1433647) (lf 6125057697579801018376) (lf 1433647) (lf 1433647)) (lf 128106595131529) (lf 1049465172316979368)) (node (node (lf 945853788350218387) (lf 9298122867041077215256) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 134702322573461) (lf 9002839848374808018958) (lf 134702322573461) (lf 134702322573461)) (lf 1744981) (lf 7986896983)) (node (node (lf 101715094462601) (lf 8264952085320225423400) (lf 101715094462601) (lf 101715094462601)) (node (lf 833265998702641304) (lf 9076626837863919976486) (lf 833265998702641304) (lf 833265998702641304)) (lf 123709622509781) (lf 3277079))) (node (node (node (lf 4630618117) (lf 3162467) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999369) (lf 7527172407557188288576) (lf 57728185999369) (lf 57728185999369)) (lf 1630279) (lf 1925283)) (node (node (lf 11610988683) (lf 6346391613663047041048) (lf 11610988683) (lf 11610988683)) (node (lf 96218744414351) (lf 9002839845076273135624) (lf 96218744414351) (lf 96218744414351)) (lf 1679437) (lf 15906676909)) (node (node (lf 1237015) (lf 6641611579735509680158) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407757334) (lf 6493992586751244533782) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 121510599237781) (lf 7986815065)) (node (node (lf 14765162636) (lf 7084333445201925619756) (lf 14765162636) (lf 14765162636)) (node (lf 4362575925) (lf 9002902928456405270596) (lf 4362575925) (lf 4362575925)) (lf 761931) (lf 3457325))) (node (node (node (lf 4764803079) (lf 3219847) (lf 4764803079) (lf 4764803079)) (node (lf 6789194545579406164104) (lf 8265096213702441074752) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 57729259987013) (lf 15906676933)) (node (node (lf 96217938911367) (lf 8264916047727113371672) (lf 96217938911367) (lf 96217938911367)) (node (lf 4362477609) (lf 6493992581253686394892) (lf 4362477609) (lf 4362477609)) (lf 8117504253868195217548) (lf 16040927409)) (node (node (lf 118207768879239) (lf 9297978755151535980574) (lf 118207768879239) (lf 118207768879239)) (node (lf 1515577) (lf 7305703376888051138596) (lf 1515577) (lf 1515577)) (lf 103367511432038939215151126) (lf 114852565098911132447113276)) (node (node (lf 6510092319) (lf 8265105209906579554348) (lf 6510092319) (lf 6510092319)) (lf 4362592303) (lf 15101305045) (lf 3359035))) (node (node (node (lf 7305658333200028598407) (lf 878297595452440606) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 90673421184014633310388236) (lf 738668406630473742) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 57729796874249) (lf 16577798375)) (node (node (lf 3288440841) (lf 7822284261949826400280) (lf 3288440841) (lf 3288440841)) (node (lf 12282388627) (lf 8781388847497343172622) (lf 12282388627) (lf 12282388627)) (lf 6510223439) (lf 2007157)) (node (node (lf 1677910025) (lf 963857187447881758) (lf 1677910025) (lf 1677910025)) (node (lf 4362543129) (lf 8560181053094384680996) (lf 4362543129) (lf 4362543129)) (lf 9076798002144061472918) (lf 3162371)) (node (node (lf 8412526040113757855906) (lf 1008901980485697582) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 4362543153) (lf 1843423) (lf 3293511)))) (node (node (node (node (lf 1597575) (lf 3359063) (lf 1597575) (lf 1597575)) (node (lf 22542605918217) (lf 8265096207105371308084) (lf 22542605918217) (lf 22542605918217)) (lf 97926090784102505085681668) (lf 106994141370981130044981282)) (node (node (lf 900812294652502148) (lf 107215269249088) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 61026049777679) (lf 8560027915313891016712) (lf 61026049777679) (lf 61026049777679)) (lf 128107668906121) (lf 15906726059)) (node (node (lf 83418980840614172431630340) (lf 7084306415907579953182) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 6936804533563976614036) (lf 9002893891570336563214) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 64327403610133) (lf 16577880247)) (node (node (lf 119307280490633) (lf 7379562412976084877352) (lf 119307280490633) (lf 119307280490633)) (node (lf 499755) (lf 9002839867066505691184) (lf 499755) (lf 499755)) (lf 123709622509721) (lf 3440927))) (node (node (node (lf 11074084997) (lf 3309929) (lf 11074084997) (lf 11074084997)) (node (lf 92919941079177) (lf 8265042170506912530496) (lf 92919941079177) (lf 92919941079177)) (lf 98531217785703672605851654) (lf 1876069)) (node (node (lf 13758734477) (lf 7084261376612771282968) (lf 13758734477) (lf 13758734477)) (node (lf 8781505959783715651750) (lf 8560172030501967134728) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 59928551661581) (lf 9298226494919463764140)) (node (node (lf 47832447049751) (lf 7895990176750040891422) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107859607) (lf 8560027923010472411158) (lf 101717107859607) (lf 101717107859607)) (lf 134705007206597) (lf 958521)) (node (node (lf 1302559) (lf 7527082324569524437036) (lf 1302559) (lf 1302559)) (node (lf 8389107757) (lf 8560226107782356140102) (lf 8389107757) (lf 8389107757)) (lf 1827037) (lf 3457327))) (node (node (node (lf 4764917767) (lf 3441021) (lf 4764917767) (lf 4764917767)) (node (lf 8560118009301034123400) (lf 9298167925027583557696) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 44535120453641) (lf 15369543845)) (node (node (lf 95668115988618) (lf 8264925054926368129048) (lf 95668115988618) (lf 95668115988618)) (node (lf 11879702697) (lf 6051198666989325418510) (lf 11879702697) (lf 11879702697)) (lf 61028331806791) (lf 15906513073)) (node (node (lf 100615985488007) (lf 7822284265248361283614) (lf 100615985488007) (lf 100615985488007)) (node (lf 3825655861) (lf 8707655926492527198244) (lf 3825655861) (lf 3825655861)) (lf 135804653084887) (lf 139104060407996)) (node (node (lf 319523) (lf 8264952088618760306734) (lf 319523) (lf 319523)) (lf 12953575607) (lf 14832804045) (lf 3506491))) (node (node (node (lf 2751668233) (lf 900809546275553310) (lf 2751668233) (lf 2751668233)) (node (lf 97318390292621) (lf 1098968476816801819) (lf 97318390292621) (lf 97318390292621)) (lf 119310502125765) (lf 16040911047)) (node (node (lf 401417) (lf 7527172385566955733016) (lf 401417) (lf 401417)) (node (lf 31339638579237) (lf 6789149494732342476814) (lf 31339638579237) (lf 31339638579237)) (lf 12396644407632502292552) (lf 68727329169461)) (node (node (lf 48929945346057) (lf 8265096195010743402526) (lf 48929945346057) (lf 48929945346057)) (node (lf 101717107974313) (lf 8781587017975575740452) (lf 101717107974313) (lf 101717107974313)) (lf 5973401685) (lf 3482023)) (node (node (lf 1368103) (lf 9298122879135705120814) (lf 1368103) (lf 1368103)) (lf 106115557171377) (lf 1826975) (lf 3391821)))) (node (node (node (node (lf 1335443) (lf 3490135) (lf 1335443) (lf 1335443)) (node (lf 57727649128487) (lf 864791189248278582) (lf 57727649128487) (lf 57727649128487)) (lf 125908377215173) (lf 1876163)) (node (node (lf 11476770955) (lf 1135012670153392192) (lf 11476770955) (lf 11476770955)) (node (lf 97318524510375) (lf 8560036922513145774088) (lf 97318524510375) (lf 97318524510375)) (lf 8560262138234951729288) (lf 1941613)) (node (node (lf 14295408787) (lf 8264898036627138740254) (lf 14295408787) (lf 14295408787)) (node (lf 1499191) (lf 8707800029585975410702) (lf 1499191) (lf 1499191)) (lf 102762089264516544363790356) (lf 1112522164304265398)) (node (node (lf 972861642219094152) (lf 7896107275837910876200) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 94905178124558540946620442) (lf 9002893914660080746552) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 119311307448473) (lf 3211559))) (node (node (node (lf 13221601413) (lf 3309935) (lf 13221601413) (lf 13221601413)) (node (lf 101716168335497) (lf 7896125303430559924288) (lf 101716168335497) (lf 101716168335497)) (lf 1035945575462789314) (lf 7852630117)) (node (node (lf 3154370575) (lf 7822131139562495524888) (lf 3154370575) (lf 3154370575)) (node (lf 1450033) (lf 7969930263337716285448) (lf 1450033) (lf 1450033)) (lf 114912724082829) (lf 13503516619794991923246)) (node (node (lf 84023517546408279848181766) (lf 7379508364282998194206) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 135801968418967) (lf 6789149506826970382372) (lf 135801968418967) (lf 135801968418967)) (lf 9003002018649834406036) (lf 860249)) (node (node (lf 104464276177038) (lf 7379562415175108132908) (lf 104464276177038) (lf 104464276177038)) (node (lf 16980123837) (lf 9003056057440805912656) (lf 16980123837) (lf 16980123837)) (lf 1827019) (lf 3473717))) (node (node (node (lf 11208302727) (lf 734173610880778264) (lf 11208302727) (lf 11208302727)) (node (lf 11611234443) (lf 8265105225299742343240) (lf 11611234443) (lf 11611234443)) (lf 48933703852101) (lf 7047274567)) (node (node (lf 122893) (lf 7896017195049270280216) (lf 122893) (lf 122893)) (node (lf 12953460909) (lf 6493992582353198022670) (lf 12953460909) (lf 12953460909)) (lf 100948774286038799349235726) (lf 129757943038128)) (node (node (lf 7896026205551489900690) (lf 7527172388865490616350) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 3825655833) (lf 7305739405685070168100) (lf 3825655833) (lf 3825655833)) (lf 135804250415255) (lf 16510730462)) (node (node (lf 1466531) (lf 7527136368864564609070) (lf 1466531) (lf 1466531)) (lf 12819292335) (lf 1810637) (lf 3178821))) (node (node (node (lf 92919001325703) (lf 1008913529518686238) (lf 92919001325703) (lf 92919001325703)) (node (lf 97318390243469) (lf 6051171642093026263048) (lf 97318390243469) (lf 97318390243469)) (lf 128107132035271) (lf 15503777959)) (node (node (lf 1204243) (lf 8265042148516679974936) (lf 1204243) (lf 1204243)) (node (lf 93089501971846011145191444) (lf 9002758783581515202574) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 15101206729) (lf 139104664461493)) (node (node (lf 48929945329673) (lf 9298167906335885885470) (lf 48929945329673) (lf 48929945329673)) (node (lf 101717107875993) (lf 9003056033251550101540) (lf 101717107875993) (lf 101717107875993)) (lf 5973401625) (lf 3260681)) (node (node (lf 88859811120685952352403462) (lf 7379562419573154644020) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 106115624304816) (lf 794705) (lf 3539277))))))
set_option maxRecDepth 524288 in
private def p20557 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x66c12380969723011c0708ae700ca019c0318b4117220894665884d10661a12665c1d70f3a07ec14780d7195b0fa42fb81c29903075c6404281800e005c32985310855026e0238b6701362a54016846901c22b9c032806700c62d045c88b6b166a0894665816f195909de1408277075914b65fe87e8813714b404d4c998fb61fc2296cb6700622cac023805f00c22e4402e8b351682000c02d8ae7037214b45b081950d02039c5a88247012e12645f28c838e662de25f2c00700261c1629a8313025914b60eb81710642088c09c8c9903f9026e5b3806116d6113c02d8ae700be2d0402e8b3517222dd434080471906084c111821f16c22d4404d8ad1037204d404b84990a5a166e3948b7a8a5b011c0308b6b00be2e4402e8b35089e016c57381b9026a025c5a08405000e00445f283f70e662de4296854308721fa416f884f199914b62cd85a50a5a14d40d8459b8dc6005400b859b19a20dd438387050c32186c2e9840299a31c7c33a8c4497cb075c2028047000e00441c98391063e0ba419a83c3075a09dc05c82e3095e0a3c20c8be503fd333e41587a2826b05940cd819516e22cac2a381010275026e0eb8405013612dc20c87e30fbe20ac42687a30ede1f9c0028c5f087204d406181fe999b1f8405c84af0831320e0eb844f1906332e227868499930a0c05c84af09962d9c01684188c73001c008863916ea18f41418b67099602e22aac5590aaa170a663cc4f1065331619d8b7a998700a45958105005a2d9c2048027004a03dc0708b5115ce027401181df03ba06a41d681bd19830aac6394cbf880a190c289841a8eff0bf408b4435880e06dc3f6877f086a01f406080270adf3194573456d8ada16f42b74cbd80da305265dc40500ae113c2a58cb9995e32c6658813c996f194c2988c52996b05bc03e4cb3864a327a015c7450e722d841898b78804f00ac0138ad08277101c21c813b1963325c3f64caf8cce152c21c4cad906e01f4655c82b0f010d2e33d806108890d261a483a7069532a60198c70994f191c3474c9f83ae327a652c55d0889328e0eb822103f6328662d807c993f198402a81fc993b102c21f4c9b83ae04040b5832103fa04f464cc7a1192f20f43c74c95849a125c04b431d80ce110a18dc31d07460c6a403c06d100d324e09285db0a7d32462ad843e991f0f8c3b141638066023400880b882bf058c009815e991b076401e81ec8e171c2c30e8704991700640588bd29913174c27f8608990f09c4642c8590f5f210c3d747dd8de61bd452847b38fba1eca641c833109a32063ce87e703f6030c6304c7f84b60a7263ec65703e921ce1a0833b04a1218e37186530e05217e43988630396217a439c1c703a221ca63dc3df068531e61ed83fc9723197c3308b9098ef04140964c75813a0352639c09d01a131c604e80b898df1b8c3834c6d87b60ffa5f1cbe30b8531ae1dd860d87ba0ffa305c60d0b6e182a3ecc39f0fba1f623e3c84b0f8d31a66338c6903aa073445b4c6998ce230c0e588f298cf071c0e981d112b5319604e80d284bf077412f802298c70c8c0fe4c618cd6317e203843698bb0ba41d64c5b81b21dea62cc68503f6315e06c883298ab004c00c80d2901f212c4074c538812123401c842a98a3101420c4433880e10ca627c84d0fcd2b4e07680f901ee2b4a626c4050c7a118420c46e58dca170a625c3e9038531262fb83e90ec920be1f0882e8dfb17cc38e87628df31bf437c8634988f0f742f787630cea0efc2e987570d26100a622c5ef18870f743b24c418eea1e5a61fc5dd0ead100e3aa87570dc6193431a440188060e842004097812e001c04a4c3d8086109a61dc699095930e605084bf0171111e03584468f27212c3c944478816159c33d8446986f0f9c3b34c358c921092619c1db066e09041074c3187c61d8229bc55b088914ae29585370b8530be0ed8673047a0832616c67b18571b8c614c33b0e3d309e17883ac984b0bf45bc415d80320572611c10502c1308628285c2983f11e41524c1d909e1e2a60dc6e30e3d0a963388c16853f0a9414f83ac904720f44114c198816110260bc40b088530562058c1483cf079c011479989be1ddc3cc4211842219e433e8766982b19fc2214c138cfa083a608c1db0421303e2ea8bc482530f1c5e1411f8252047c0114c0d84ba0aea5e1c5db1785302e2eb853c981319ec603c40b088d3016205867f088d300e0ed867f042130061de83fe97ff0efc1ff480190ba20023e1c6e30e011de63bc87c297fb213c3f048078cfe083a3bbc777100d1eae42a87aa902f205c42e8850903f20b440f47758eea206a5fdc81f105a1f2a5fcc5df17ef0ef40d94bc78bbe2f1a5e4cbc90fbd2fce2f08bf297eb1f84427883497e70f2c0d94bf18f7a212c42b4bef84ba0ada5f6c38317952fae05a81b297d307740ef83ac97cf09741454be58f3a21343ef43cd879a2f425f1c10d03851eee42a87ba97c3103420785c297bf1b8c3824bdd8aee140c2904bdb8a06153a5ecc2e904ba0f041d64bd7917224fc5eac3c3024606c25e9c1b3035e0f0c0964bd185ce0caa417c14903850366426879c81af035c00880d88ee31dc441786168f6f210c3db4bcf820a008a429c85510a52f3602d80d28f3720b43cd4bcb87720fe25e4c84d105d2f1e05b8bc5878e06ca5e1c1250361) (ReplayFast.packedGroup 6 0x2d043ed8c2f0fe22e4221ac0750c1e08f41248b4116c210d4334c04f00fa1dec4268c8115ce346c04e8322809301340248d1916810aae0eb8c62830b0374568415d82ea061459a8d1d16e101d6191815d042601d41558c330ce219a2155c15d042601d46848b67196a2d0410e8b5104422d84685853716ea2dc467c87e3105620fc1558c768ccb0ccc19a8276855731d414782ad16ee199434886bc80eb057465a8b41043a2d441108b6100ee01d410980e115ce0aac5bd871316d62dec2b78b3503261c3c1c8838f07ee0fd463a82a1075a0c2c390470f96d619ac20381d7063e31d414781ff0f3e1e9442787db10621fc436a84390e1e2dd22b7c66b080e075c192854b195e1fbc3f6882b107a1e8c3c781ff027e0a3c0db8c7285572dac6858b750cde08745a8822116c2084c2b782ab07ee0fd463a82ad0542348a155c66f043a2d441108b6104260e2c69082ab055a0a841e18d23875a1bac689871e9a4331cc3678c488adf027418f8333066a09dc2b783f7075a0a8406a456f8cd6075c2b74d1f820204f22b7c2e3051e07fc3d287db108215ba65ac15d0426076c339820d01ee33645a84669890214dc6538d008c2706dc632415d82ba01340248b4115ce06f468a432381da2b4214fc66903ae19c419281fd0f3a21343bd807d02ee05d45b88b6109020924653872082bb05745b58cf5053e2dec6758b410cd2075c65a8b351a3a2dc40c1807d0f0220ac3d181fb03fa0c8c5b0861319f62dd265ac66903ae0c940fe879d109a1dec65a4d1d8ce2102c68e4cf58ce2102c0168cf49a3b12046524d1995ce06f61538c2e82bb013c14f8b7b19d62d046788b3519860a7c5bd804f19d62d046788b3503ae199c07b8b5101c203b45738ad1013a346c03e8165030205e45b08b2b035204140ae8d190fdd0576203843902ba150c0de80d502c20a8419883ac9a37075c3c08d1990561e8c0fd8d17851e03520aec4070872150c0ae80d299e3101c1928caf19ce333e66787ee99d734546178cd9854e31de0708ae6853f0a7c36a8d14886b000c66e8cc3086a2dc22b0c4cb08510a7e5ba829f1682013463b8b6b0a6e2dc42b08cd916c2060c309807c8ac3102c3378025005a009c5b3864908f2111421485610aca132626484c10b85336629b8cee997f15842e14c77853e2d040268b750cd632fc63b8b7101ee2d4466c80e101da060c5738ad100fa000c6618cd3966a151c09d81b703960734639860b05b2266a21ac435166931de14f8b41009a2dd466e80f716a2336403e8165030205e40b78b6116562cd46698c76997f0a7c5a0804d16ea03dc5a8824916c2336465f8b71030a01f4001843519862cd221ac1850cd601341908547027a04ec3c7883d086932fe5ba829f1682013407b8b5119b209245b08cdd030201f219ec51b16f10a7e33781db19d62dac29b8b711a2e08341078d0906720cf41a08b6716c22cd4202802d030a012c03e877d109e1f846788cbf083603dc5bc850f16a2191c3718701078a0a7a29bc40b0cde120429b4ceb83b62dd43378407009e345c106820f063e0ce41a08b61166a05d4675807d000633745b88547027a1e3c41e87ed172210e45a8866301c62ddc1598ae699d70a3c02787830fb61fc44208b9116a2038c57382b316ee1a4433186bc97232e446758b770cc6317a68bc23d1a2b03dc5a84d138be61d92688c18b071d30d6204848b0a621c1c61a8701078a30fa687c68f09161c4a686c64316f133360278ccc986733dc5b848478dce0eb2396c72d16c11c4e3958b708c2b342c5bd8667009e101c10986c70daa2ddc5a8822d043a2d845a08c3303b6083c1068b35063e0a3c657854b0fde20ac41f88470d7a18543894d0b842619bc36a8b51045a08745b08b410672076c1074c1f983e2d9a684c67108f2341e324868e9a0b33bc5b04d0383062dc2390c72116f11aee29c83130e0d15be3678b770d22312435d84dd0add34065bc872116f533fe0bc8b2a99a70cec0b78b348c2f1b8430b86cf19a51c3e5bd86cf16ee1a44387861698c719a46314cfd8672083a67dc6c70daa33ec5bb4c238316308a66dc40919b5337e3718cde98ef157c61146138efa213c3f08613054a11e45b38405005a106c20c8cbf0a2a33e428784b716f22cac5bd8ad106260c9401d8b35031631da67dc29316a133e62028cf88c2701340eb877d0f02213c41587e10f4607f4309866916f60a9423c8b6719f300b420d8cbf0a2a33c45bc8313165533de3958b7a99eb2d9c23c844299e700b465f4cf1805a106c65f850f16f2191c6374cef8e862dc2676c1d70cd20c940fe4ceb97220a9c5bb84dd15cd0dce1f6837299b7010c66d4cdf8e0e143c2988cde99d31cb45bd4ce783ae19ac0fe4ce58ce630ca671c73716f13386287853319bf106c5b340db827200140db8099018e036c5734cdd804a00b40148b2b16ce14cc204864919b7122c2154cd98cde19ac0eb84070efa1e0c3c0884f0fb620ac36788310fe21e8c5bb8cd50d221b8430b4cd78e6a2de266ac40703ae19ac0fe8439063e150c38f4cd38d222dda666c4070cce151421c4b91855230ba04dc09b172211246698a9500c2016c5b58ae708b2039c5b88b51196e3332669c0e108ba2b9c0338b6a9723026c5c88a9500b62b9c0738b510e7e2dc465b848d199b2de439d8b611997)) (q (ReplayFast.packedGroup 6 0x40c2038007067a06a42fe801500220e3c1c8871f06120fd43158277075a0a8413245fd802a004419a83330cca0eb4150826501ae1a6c624433d96560cf43328c710bbe1c840d8448b952a06f40814175952a05d40318c7682eb05945b580df168219ac54a8103080e011c59a806f02ea2dc42a384390fce2134410819f043b33dc5b885fd0b1a1cd42878b790c8e0c4c63741bd849234520bacb3502ca101c66e8199165604040ba807d042608740768b5115a206f45bd854b195e0c9465841bd83322cac08081650cd6075c203866f037a0cf42a185930b2e166409d868f039a05fc52e433d8cde306c38f8b790c3a1a3c24586d516ce2dd428d86430c2e2f2420d41bd8cd6075c18f837d0cca0b8c36786d5051e2ddc5ba81ff0d221e943ed88410d7905d60cc8b2b19ba2cd40b2866b080e1df43c187810ef6213c3ed882b109a1f843f887a30f1a32bc21c8b7b0a8619bc0ba833d063e306c38f8b790c3a1a3c24581bd16cd0cf6080866b03ae07fc09c822d851e06060db80d682ff1924323833d16cd05d659a84070f061f6c3f88caf16f619ac21c878110561e8c0eb821304920e1c67381fb16a204dc1498b770eba1d6c34681c307e6254206fc0df1529040e5b5810316c233bc0ba805f00b6017459a8b61092e05c45a08b61166a0c8457388e5012e092c5a8829102fe234a0bac05f00ba016c5738047010201fc5b08cef02ca2d045b08b350642065c1168b2b03721b3c080813916ee1e4464c86a282072dac54a8d0516c2011c081806900c62d045738cdd030219ac6518291052e2d443678b76820733745b08047166a040c06f8b40820705d408147e38ade33823d3cb7905fa146c08b40bd817a0012351c66309ba317a309c063046331dc54a41bd8c86146c20d41058c8e1b8c38387010e3e0ba41e283168207088403e8c5b0129037e0328c76812b0c84673404996e6012454a8727012902ae0cb8035011d02560248a9516e62dac20380ab049a037c64a8095011a2dc4247800b004a00d40198b6716562b4428a810319ca08c45a080590cd606f421c8b510fd2213c3f08417096e1b545ba410380922a545b980ab049a037c0468035165602542478b67192a2dc459a816d0205037e5b98049152a02ac1268165031e066c0828091091e037a082c049152a2dcc055818f0336059401c80df82062d9a055cb610156037c5b0824b16a206f4082808e837b00cc0788ad081bf041404a40ab96c22dac08280ab166a064468240ab96c2184c0488035165604040198ad100722d9c0128057080e03c406f8b5115ce1b5436781bd16ea2ddc5a084b70c821a440eb84190fc61f7c415884d10761dbc35180ab0009184e02b8165080e084c121824b16822d440eb866b064207f43d287a10fb620f43f8878f0872151c5b881971656039c078810115ce2b4430981388e4f102c338848508851c4e0ed88068e1f14d42d54669806a0232308c1b915cd183e2f88608860b059c59542318a861514662816082072dc45b98049152a09345b58407166a015c2a381030cd610e43f4884f0f1608c40468025006a0c1459542318a8e101c02b84390fd2213c3c5819516560404018823082072dac5b88b350a8e015c5b98049152a09342038b410206076c339820f032a0c7c19c8b2b16f6040465c4305820208c628a811482072dac5b88b350a8e015c5b98049152a09341a784071682076c339820f063e0ce45bd856d195e23243f682310e4a20f43d38b790f1e210c09e87bf020604041828b2b0626237a29bc40908550cc62ed81ae853f1c9c5bc422d96822d845a8821b07da26440ae899682ff31ec1ef83ab056905de6398ae682bb0f5c1a183a307f1041624b8cee80eb19cc1218073891e341a024cb73066201240398b351a3a340a039c075066201240ae8b6100ee08b45a0810516f601cc67a829f1a2904160ae8b6102ca14dc5b8817f02ee2cac59a81050ace0cec0b0404980920cc433880750c6e183c109868f1a1212045b38b710c822dd46858cf68c1f33d4308860f045a2d04026807d0f0220ac3d181fb19f62dd43208c1e845b19c431b81db0482201c3478339090230ca024cb6100ea0cc41168cf501c203dc5738b51009206f403e8b410f0220ac3d1870f05562cd43898b7a845b08841168b410cd22d42389ccf50ce2102c308860f0ace111423c8b670c862de4371871f063e0d045a0804d194207f2334c23d0daa3424334470f8c22183c35fc32103f91586204803f0ac10cc61988d0302ca01d431b818116c203b40b7817915a22cd459581050ade00ec66d812d16ce0c4c686461589ba1afa2b7c5330a6a34345b3415f8abe0cec0af4435862614d4383433180ea10d407b8b5119d62d041108b6101c203b45738ad106622dc467b8b7104262dac02786370c1e01c43378d0b0d1e2dd424d86cf0c7e2de437186bb16561c4c59a833b0e3e17cc6248cc10ec90cc61108b6104262dac027870f16f615bc59a81930c2a19b4198839107ea1d82198cc7507be0cc415083ad0e430fdc1e183928c2b084c31b86151a1e19a63348b748e1f084c31b870e8e27151c080861302751c3e3378d0b0d1e2dd424586698c822d9a21acb6b009e01d43078d15086a19a4001802719ba2dc40708cc319a62b9a188c31106120eb2334c04f00ea183c03e86690f06) (q (ReplayFast.packedGroup 6 0x15bc5a081d703f605bc14780490cbe101c54a804f08721f9c426877b0fd2213c3f0807d004a000c013813b0aae06dc05f81768adf2a545b5840702ea2d440ed8239067219f41078185800e0194573855703090a86116852905420cec10d8529189202522b2cc2319fd0a860ba8b5116d614a42b28b41166a2a540b78b350ade14a454a804f009201f4016802905422d9a2b7c1d7152a013c024865f0f0220ac3d18c9f03f60c7c10d828f16ee0a5c5738c4901ad086e02486750435159659a8b6b03b608e419c867d041e082c1f3806505522b9c5bb84dd134a264c09b81bf1235155e0ba8b51152a012400886391992026a294c0490e822d82245c73f0091110e2a38438887701ac22043fb8a6606642d34323809a0c8c0ed8b4087df206c425882886e7156c2cd433d8e462de2191c04d00962d0459a8337100d0c2605085c285571c8c5bd42a587720ffa150cb2b19061b8c32986ba853f19f467e42898e622dea11ec741009108b65bd821d8e52012210dcc1b190505b6080816d027905f60ca817c8353159465f415f8892305a09ac06b1a39041629485c28207102c0358567088901d602a8c9a80e7102c081404980e62dcc33880490892102c03a810380c2110a03aca9500e604d4039804908920a945b9407380ea011c5b5840716e606a454a805d00be016c59a8b4115ce075c33580730cda19bc5bb8b7b052e13742a5832502bd01ce0248b7303522a54081824d16d601cc5b3844d02fe2dc2081c07503522a5402e8b3500be2d045b08321020604145a8410396d601d40d48a9500be2d0433581d700b62b9c0238b730d9e1b545bb8b75052e1a440ff81030c29041603a81a9152a016c08241a980922dac22d8b7108a22d9c10d81a91a29086e03a8b6b009211445b3844908b62dc41408b790e6e2d820afc1ff199e10ea03acb6b009211245b9807502be2dc422d844d152a2d9c12680390121057e024844902be06a45b3845119962a520d4cb730092112412486d50c921a3c312866f186a34020afcb7302be05fe0cd8c9482bf345454a40958326057a03acd0516d62d84024844916e6025403a8a9504960a7c33781a882fb00d4049407596d601245b9845116ce038c03a8c76822f14c42d341038f4a1f6c42040e38c920a2203acb6b00ea2d045b9804908a22d9c3248b610442337402c8449165605f407186290cde2dec155879f109e1e2c1918409007e027421580230a1e14c407f8c25022d038e5b58b73009211445b38649012a112434782d718ea0c8a04ac07501c62a5404a8b610092112467481910abe169c2d485cf01df17bc304409580ea038c54a8b4116c22d4410d8059009211245b98b35012a1e7c427878b01de04543238b790c922d9c0b5817f0062040a077c075168201645b08b5104362cd40718a950cd6012422480ef16f6152c64d811581562caa082c0e715cd03be024844900ea2d0402c8b6116a2086c59a80950f3a21343e6832101c62a540558b2b02d603bc5b38cb716f20bf41b940ef966a2d8403a80e3152a01242248b7316822d4402c821b012a19bc0558b2b02d604043358c9b0a861a3c3cf884f0f1603bc01880850b4e143c08a40ef80922dcc3378075168201645b08b5104362cd404a879f109e1e2c3b9866b03ae101c595816b193600c408085430862001404c80ef020a1e9a077cb3502022d840b58b510a1e045c17e8b790dc61c7c1f1834307de077c1d182ef07f6225c01140e396a201242248b7300e211441278b6708121924347866f16f608b4077407580ea038c5b8407580922dcc22d844d152a01d45b340e396e619cc5b080490892038c11e81a9994e338a071cb5103522b9c10e829f16e619cc0ed8341041e090c0718a94843b2cd40d48b730ce6076c5b0804908920a8454a824300ea1a3c106820f194e2d9c32283df16f22dd41848093006a00cc595831b15a205fc17e84b702d6237410e88d886132de459a8ae716a22d840cb81bf16560c6c0dc83ed05fa100449e42a195ce038c5a8429f8e5a2dea144c53319b509a642e87cf073d08b61168b6081df10ac01f80ef15a108b6298829e83532d445b9867303b62d84024844902ea090c03a868f041a329c5b38645055e2de45ba81a9006a00cc595831b15a20a240bf82fd096e09a44db89b9043b175c26a41a980921124048417581ee2a52081c1010efd0126024810300c22a5409ac06718ed040e024804716e62dac203810302ea017402f805b049a2cd45a08ae70cd604d464a8b710a8e10e43f6883d0f1e06e40b9813b027e040418f81a9165506f62b78c5316cd04d60dc813482eb2dcc024861302e906a61c7831319ad05d654a8b3502de037c59a817516d62d043358a950206101c02381a916e2151c21c87e7109a20840de822d043a2caa116c0290bf906a606f806f166a2dac5a0866b03ae101c02381a916f6152c65783250fde1fb4415883d0f461e3c0ff822d027d06a654a80f716a203b4568848b19ba037c0378b3502ea2dac5a0866b0206101c023800700260cf42a1855708721fa43f7884f10561f843d185fd165606a43f1812d0612185c1c883f5075a070c15080d68c2f075c18f866506ea07fc14782e28bfb101c21c87ed107a1e3c3f4884f0f16040409e831f02260bd41c7433d8cde2a5466e817516d6037c5a0866b03ae) (ReplayFast.packedGroup 6 0xc65b8b67006204040cd81d70092197c2038cbb16f60a041998335019207fc3cf87a50f42213c3ed883d0ee61fc43c78005086e04e404c81b7018e2f3457340c98006066c0eb828f01922ddc14b8ae700b604fa064c049000632dc5b3810119762dec018863d0336197c20380db0192317c3f4884f0fc2106466f80df0c9a2dd206dc049020200c432f840705ea032462f87e9109e1e2c08940c9851e012431e80030d962dd406f84190fbe21343b7878d000a036c064813a81bf000c25784b701be2b42140c6e30092197c1c885fd0a86306c668867511ce31240e688b4818b000c65b8b67006205dc080819b0092197c6788b7b018a17f418f8543026e306c4568675189103160018049196e03145b341778092000c109824716a205dc64142318092197c41c868482ef33c45bd81010092197c2038003196e1b8c5b3863d006205dc18f822d16ee19d438f8543041d08b60eb823082ef0124062c63d0cbe0314342417596562dc40ba80490502000c0cd804902ee08b2140c33b0b3508b6001805d045905d60978b7103ae012432f80030426091c5a8817516f218ec3918b7b0676157c10d8b7704630a4c62c41758006084c5b880490cbe101c65b8b670c7a05d4107c029087105d6001824716a2084c0eb80490cbe150c0ba8ce703f60c7c388829308862dea0bac00316e232dc5b380490c7a197c53a8a730e5205d2062c1d70092197c2038003106a20cc427884d0ee61e343ce87e7000a04e40ff8437018a0a3c06d813b80b62b9a023c5290092000c02f823f004e2dec02380030a5208fc02f8b6b0092066c09d8449089e024c01c8b668277000c294819b047e017c0138b7b03b62cac0248b6b0cbe1c8c5bc8cb716ce083c59a81010a9604ec65d831f04120e3c1c883b906160f641d682af0c21083e001823f00be009c0cd81db066e082410786790462156461b4231800608b60b0800b011906163a28b7082eb00c4203879f0f4a213c3ed87e10fe205d20c0c031080e20d4419884f109a1f843f381758832106c21c84370a3214442f384a70b6a0fbc2a7413f811a002406a40df84ee058a05ec1db0682304a014ccc70d09000e0248a950006084c1178b610052013c1918b6a80532a540248003042608945a0802902ea2d440ed806d0cfe3364106402980922a5400182251682076c1178b61042605d45a880bd152a05bc0248b6b0cbe101c54a845d0052150c21c87e9109e1f8406f8a950092000c5b5865f080e1174014854308721fb441e878f044a2d04109817516a231dc2a181db054e082418f8181027d037e0248a95000608940c28b40817b2cd419b806904120a9c1184029805205d45a88049152a000c1128b41042601a40ed822f16c20cdc66c82088137076c19c867d041500a654a8049000608945a080df166a012454a8003044a2d041178b610426009c5bd8029008f1cbc5b84029952a05bc54a8049000608bc5b08029165606645b5840708ba084c1128b41004e2dec65787ed107a1e3c2a581db0d02219447e849d0a66010c023820d0412186418f842d027a03fc011804d8bbe322a023cb6b00922a540018225168205d45a882a705522b9c5bb84dd120900a60248a95000608945a080df152a05a4080802900922dac22e865f080e000c1128b4103b608bc5b0821302ea2d440138b7b195e152c3f487ed0276213c41e87730f1e04f418f820f041219e41538b7715ce137445180bc804f076c14f4003952a0124001844908d211742388b6716d62dc42048027008e01340258b41166a19fc6524027952a0124001846916ce10242388b7108ba2dac22480270a66010c21586190ca62de421f855b0555009e54a8049000611a45b3847116e211745b58449004e1574204843a804f2a54595822d0092000c2388b7108ba2dac224817516a22cd408081690136150c2ad8b7b004e04f43c7883d0f42327c65e8b408137012454a800308e22dc422e8b6b08d22d9c22484cb00ce0a045738b790c76026a265c049152a000c22e8b6b089211a45b38409088111de33d8c908137026c06e864f0ac22b42221c21b16ed08b65b08a9500061124024846916ce11745b58471045a2dc21b9c855101908b620480490e761cc45bc8b7b0502156c33d84448007000c0fec48b16e1040e2038442804f0c7c1928b4104721c4a001c049004e0dcc0014027800605d45a88a950a52009c026832304722d02013c0490b36040c001856f166a01ac2948a950cf60cec2b280268207000c2b78b3500d614a454a80490efa1e04265884f10562d043f087a303ae19840fe831f18462cac014822d00d6308c59580490cf6040c60d847716f22d9c31d851b0c27101420d456f8c262dec54a85290ade01243918b7902de01f401380290c4a186421a8b2a8c272a542b780030cf605bc013456f800601243c187810fb620ac41c87a309962d043308cb3193e2dec18f867b18362de431d868489971e0c3ed88390a52000c205817516a201240ed806d0cfe08e4222880708ee0ce45b38b7b0c7a197434240278006102c0ba8b51152a012403e802d0052009c5b38b2b08ee14cc61e8445099618e404d455783ae07f2150c1d70cc21afa001c0490542000c0bbc55f0b35000e024859b166a2a545b5804f0a52012432f84070542150c21c87ef10561e8c3f4884f0fc2)))) (q (q (ReplayFast.packedGroup 6 0x4c448c416b918e267c099899080eb04f4001861500ea2b7402f81bd0a52132c01c8243012501d609e80970876185456d8003027a12b425b856f0a52038c56b8cb715e22b943358213049a2b8418d816b05fa01d421888da896f132c57584b7047a32dc579872315e115961218096869b0e841a645598072192409d44f58cc219ac5b744ad800618542568ae90ade114c572413d8aca18542cd843b09ea15640198003027a017c2218090827b2b6c0018add0852000c0b28ae5032e066c570864315d6092c09e86cf085904f6570832115ae04045728057043a1fb464b813d0a962bcc3378ca706362bc417e8a0c8c8719ac02b8223018a1cec06c8af1106632dc26e8ae28c730ef40d8463787b606fa2b2c59b0c2a2b9421d8adb15d2151c27a80030bf6182c52f44f5800613d42cd80e90a5113d62ac8033000618542b284cb15ca1924229853715d216740cb819b196e2b5c5708af106360bf431b842d09e918de36784288acb0184204856489eb13d4509461581d2000a308c5df035d14b6017865f091614b420744cf8a7a1704267413f8476017c1544053959a2cdc5998b310cbe1364029802f027e122a2dac5f10381166e0308c188adf0184204456787c206fa2b2caeb095a066c65b8ae10e762bc22b0c4ab014d156621b80028a532b942258ae28877000c21d8033086d146e5fa84dc8a23315c26e443b80ba000c21d8511011d045e57581170a331ccc5784511831e03a4570450d80a20a4433081fa89bb18f434244cb95d6115457244b795d6118457144ad95d211ac575448b896a3132222c0bd15e510ee02e843b0121110e11d842888830fb422040c9851219ac14880c888831004474443b887610a4001443f8be2071221dc24b00ba000c047819101d22ba43a28aea887317540d7443781d203cc565442d89b2135c57740c98fe203240fd42a9855210ae33c820c837b19fc0de442981d203ec56f44098ce206f2108c05919a905de330817683b7076c10840058812001207fc03301fd109e0cc8704884b0164678441b988e311220cc5df17d510563a4874e880b101420a4417880a105a1e6c351079906ee0d381ba881f101c21c41fb83ae07ea1f7c82d10250e7e41687fc872320b43fa434b8fb61e0a1a0c82b0fdd0cf642187fa866b212c3de42af90aa0aba14fc855053d0c8e42a87f685e72174179431d90ba1f12185c84510110c1641485b485e720942da42af904e16d2155c7d7073d0a9e3e9839e85431f541cf429f8fa20e7a144c66b00b2136462f428183322f92132c05919cd08f6205834a8463116c666422d88160c720ecc1d918f9087602c8c608437103461d420f881230f20eec1dd04c908360ed820c8417076c1054209881a12b20fac1d903e907ce0ec81f283df07640f741f183b207c20ffc1db041107f6204842683db102421641bd881611120c2c1df05e505d6207850c82bf07640f6413b881210a208ac409084902f603480bc81bf0f8c37e409580da300a024c05300b22b72002c4c70851000e0018b6b000a016409d8b40808f050401140038006011c02e840b00922dc4241855d0881012602380490e8a1cbc39c8b6116f62de42b38c2c808f000c04a805f166a011c02b8b6b0cfe305c02480df16c2000c59a804700ae2dac2418184808f037c001809500be0014023867f02bd037e0ba800301be2dc404a805f166a015c08a8b6a82eb000c06f8b71012a017c00281158cfe120c60b40df800602540638cf6812b2cd45a0809501be07f207fc2470119037e0018055000a018424180df02ce045206fc00300aa00140158b7b064a066c241804919962d4410f8c9f0f4220f43c780df027a03fc0808b2b006a1c1419e40df8006120c030840b0a86110204ac04916c2061459a8b4116c2012402a8005000600ac14440479a0a000c002804901be120c0158b7b0cba011c0ba8b77012a2d040bb8ccb16a105de10f822c82eb120c03080db8cee305a04ac48300c23052023c049000600140158b7b0e622d82015c4830816156c1a54005800601245b580470092036c11e8b61005600140b2804902ea2d442cd8003048e157c19d8095072217dc10d8c4282eb01242cd80df047a2d84015804916d6197c00180c70abe0cec5a0821f045a110a015c005166a00ac182413f8a5a317a015c48b16e200ac5a8800502ca08f45b0821d16f60124399813f0a6a2de209fc003048e01243998b790dc60c4c21a839317be19341fb80998bc21d5a015c00316d60124015804788b2113c0238b7080572cd45b5804902762d0410f8cf116f604fc31b863b0c7a02645bc8b6716e214e4371802b0e0d04fe5b58049043e001432f840704621f6c3d28ce70266083a09dc003009208f45b080c70b3504e61ef8bd881bf000c024863b0c7a2de465b8b66800b012400280db8e7e2dc2063c05f047e009a002c005009208f45b0821d16f6031c64140c98fb61e92063c003032e00d429a83130dc61c145ef84350042007c1e585e10c32186c20140c584460a8204cc003009218dc31e81bc800b012439f8b6b000601245b88005089e011e5b38cb7190500162948b71008e2d04595804916d605d459a8c8302ee000c0cd80490cbe32dc5b38031018a087c5a88005063e0c940fc839116f602642fe813718920b6445840998cea306c2a185fc800b) (ReplayFast.packedGroup 6 0x81415b82b517360eb406d8577066615222abc0f701ce0b1c5638a8d13ba15dc033825d07be28d41d683330ad9152e2f786048a9315b451a4539842e2e12297ca350bda181a294c5ef0c0d0c9e19381b90531122e32881f287770eec16f83fe85070f741dd83ff17e61784141875685a70eec169848a8a3714142b4432983f20ca228cc1110361145e2f685970c0d145625384e08a231edc3e4450d87760b7c30644f58ba61376359875689b3072c0e888b889ab17c441744d18cf63272265c6e50e0d12de2f5813708621e640dd44ad825606c2245c3d907fd11ee2ea8638888717b422144458b9e181a221c58f0c0d110632a81ee8877216419e84ba886f0f5c1ba8bca885b01040af442b84020ad2212c64b03dd105e2ea8bf687f707bc0af8619000e08321f6c5d503650e4e0358c1886430f5c1be83fc83e3192c01b81f0835706ac2e142b380ca0aca18fc063179d0c160838184847b08f41d642b38566035214ec29d0f6e0a82154c03b01710a261f485f70ec5036e03380da80a701940294281807a07c213dc5f503890996373818484c700fc0fe42438142086a11ec69b03b908ee016807c845b18ac30d8706843f14cc10740298cb6135c01440058c92122401f800483db19c40f6421d89521a72108c2e9068d07b623f822c837b19fc10640298052317a09fc13f18a10646290880f060906062db856a82fb0514087413f97fa20d434241178cae07c2089c03702bd041603087268207048c1e185df0361040626885bb09a903d668b81fa80a70acc21540498a3600ba018c52f02090096024805f0c2a00946028ae4804b18540248053000600940188ae901ea10b40808adb0a8e17ec3058a668203063c0c040f5827e10a2018c08b02ca017c2248497091a066c0c8819715d62b8c5708adb15ae197c2148057020200c4154842d18be1fa46278c1d1066045c1b38112804b1854024805f00a6112400181bd011a002c0128039006600d45718acb15ae12d407a8adf05522bbc216866302fa2bac24b8ae90a2a105c3ef8c4f0866040c2a2844515b505f6331802f0fbe313c62f805715b602f40b0817d15e506f602484430005040e02b810283031d0c570417d866e1cc45704177875a05ce13d869700a105ae174831682cf098c31a415d96961cc45ae413d8e822d2a07fc53903d9032634d8051813e0772024c0030852185456e805100a6112400180c915d2125c241848d15d613d45728ae30092057421b808302d604f4216874115c203fc3a08ae102d6020c02e8adb15ae059c01885fd189a152c3ef8af301b219d43998af11836199430b8163072605b62ef8638827b18f409e821c82d712bc259816305062bb20aec19103362b6c3218ae08193185456e805100a6000c2b985fb02ba2b94024874315c205ac0648adb0a8e05cc305890c82d719ac2248165010e063c0ca8adb15ae151c20787eb0fda0c2c64b882302da163418f83250a1e145428b8af315c62bc43298c1b03da19d4257842d09ed0576029848500c22bac3978c0915e504f63f5830b0fd22ff420284f70a1e17e42d240c980ba020c21b40c587c60eb2041c0330119014602984490426020c24b8485049609340288b3f0e862d0a028c05115c21d0c5744051800601440628b6d01922d4a062c00301d603143a18b5e81d71d0c5a54083800604f40418aeb01d62d52062c0510191020e09e80530426112404180c515ba2b7c02a866102ba2b942128af30e7e2ba42468ae30c7a13740bb883315de0364627867504221b8c28c415d89061cfc57440c58006014c09e815d02fa0314029415d8892120c23d815d0e7e2d0a0aec21302b9020e09e825100a6020c109844902d606f45388a6f15b62b74572866100921cfc574848d15c618f426e883301b2313c132840f063e1c44611818115ad06f60018053027a09440b580c502fb03ac59e40c58006112439f8661042603ac5a78b530512123462780c5169905ae1098449090611ec0b5815d15b62ba4397873915e630b4578416b965a2d0c3978739169230b45a3415d8cc21cfc5a98b690a22143209ec2470c2a2bac3a08ae0818b20cc26e409387d201d62fb81c480a710ec09e8075018a014c56d8097047e08ec04941178d0a137431d874515c62bc465b8ae881272b7c57081710881014e062813d0aca04f404b8003087604f403a80c500a6017c0de823f0476045c5a7809316bd00be017848a812706e40b883ed117218dc474405380be06f40ae8093007200cc029415d847603ac59740c580ea04f421d80c50c2a05ac04b824d15ba2b6c570832115be05c41f688e502ba23a208bc00309b2045c47c416b827a03141258096822f296c0998131144a159c4b040c580ea04f421d861515b62b7457580c515be087c0b5861515ba03141288aeb15be087c330843b15b6015403a813d0b362b9408b816702e62b5c57483fb15c6137441980d9189e327c099840e822f2b6c5758adf043e198402a88fd0a8e2ba42d481170b6a2b8c45c84dd026e20cc06c8556818b1854575843b00ea04f400180c5012d03fe1408518818b2b6c56e80ff15ca198402a824715c203143d18341081e151c3218ae881ff018411e8af30e622b8412380ff02fa024c5658ad700722b8c0b384b50c2223da0b5c16b0ace090a17ecb530a922d72121c8c7133e)) (q (ReplayFast.packedGroup 6 0xf9c60647e185da0eb23edc61d0c321c7a3ebc1c3038a018c06a47d5803205823e9c6e90c691f4602d832c8f9f017c0ff44cd883a13323e6c0a303b91f1e2fb83e90ecd1f1638b86348f47176c3d147c1815a13d627584f48f7b1a843de47bf8ed628223b7c59f0edd11de1f083ac861b0f0c23b428d861a0a323dec0ad04e112ee13884bb0f730e7c3d8462f878606c225bc3d3096d1036206862e84cf0ecc133402988aa00a2024c461009114b622a852c809b002402647998bc61e62265c50509951cc627487308cb7119c67944ad876e196a23bc5db0959102e2e98528861f102c23b424587b610fa08bc3bd1785041e187810681ff194c07f4045808a045a0f8c24503e11566247855883b301140ec47a787b609ca332c66504d51e960d9878101711e8e0d881b3013a047a101c20300b6094a3cfc20118f51e762f78c8e8adf0f1c2b747998aea2f6a215c3df08550e660a483e106850cbe1f386c50ec10cb61f481be84cb0cbc1cc832c820f041c13240ff808603fa3cbcadf15ea085c54147918b1616242bf8a5e8a63019463241bd82a2068208ac653022901b603681bc822b121c08a431580820c5208ac5310229012e02581691a3d1e3e100837f04ad1e3635386ad0c691e2e34c85c28f07176c05285c28f032fcc01d83b08eff05540ac80228cff14142c8853c862b0c5433f477384c20aea398c5c709e91bfe35586a50c691bee37d86ff0c6914be1f085f502b6070a1cbc6250c321c1a0a5c5f502960702139c5f50296070a137c273072e09ba15ac2d70569132e2c9876e864f2ecc5608451176d02663b98098856b080415c4099864e026415a81c711d110ee2e6843b0cb50ad61938099056a072c29743b18bc21cc218dc12306350b0e1d882c309951ce62f083cb0ea91a3e19a868e8caf178432b467f8caa07d215ec5e10e710ae615e83a905710cc609283308c2b0f0c33f44cb84b609c215ac32701320ad43b984ca85e7140c17944cb8e8a17542f784cb0e8a175430a86768e9f1b143a746158bde181c4ff8a390de61d244df83b30b3a28cc2e584fd145e1854428865a8ef71754304477383960262317c0230c5e08223b7c1250a791d760a781a28e9f0f9c3b247458baa2f5239cc1230e611cde2e980ee8e630f2c0d8472d8182159a35dc3dd0d450c9e15a8099064e152435d470585ce0d5c05f85668d771af43828727057e0ef45e181cd1342297416c89eb0d76096c39881b10222048c3968a0e8e6317842ef8a6114b20edc37886a1190e196a396c3b303c61bd434786178c2e09aa393c3bd0c191c861be84008e2719f41054705839a271a37ec3dd07f11b9e08c86bf8a16043a35ec3870cb91aee05480ad17f22962357c3bd06411aa61df87568a9317541de81b107ba17bc2a483fc8d470ee41c183fc8d3701940ff44458b3a1112180c33506011a5e2f98c428d1f0ecc0f18367060d19fe09181ac8cf31ba40ba467387720ff2193c099064e19462ea83bd188a183436880ee8197032c2b34327839a071c47f41ef8ca207ba150c1f907a6069c15382a10f8e1edc19344d997e20c0204cc2b5124e02644b384d912a21da44b28c450d8a19b44af86a10ce619de2ea80ee8ce724cc4b086c90da2035c16280c3161119b627e85d101dd110e2e784428ccb0e6c180466184020ada32ec2e10801106e1ee83fc813313644a8841b12ca0ad44938099076617840e98bd68c9f0efc2d9c6b1187d026626c809912ca254420dc87710f2106a1f7c3d905b20ffa134c3030f721f0413483ef0b66148204cc4d912a20efc1ee83ff057e0ff43328963056a249c32e866107060e1c49f89190dea078c32787bf0f5e09cc34f80988ccb13644a883bf178619860e988b88cbb02a45f9464f869e0c841c18387129224fc48c82e703c60c0226cc2b509b205940ea89650baa193c5eb465b8d42173420a465787961d5a327c2f50baa1dac4b385ef099714a407783cb17e616740d887570eaa04843558c390995192e1e58bc28c8b09c41818617866a1eb2133c39b04ce0c0227ac4a709750f261028c7a856b0ad430b83c90ed6259a1e4c617056a0f2427a81d512c9190e38b871b0c771abc35486348c371a0436e4617856a14344a8460585b6100215ac1c70a1a0ad40e588e90a5e04a45198bc7078e224c44885d50ade06c4088812313fe17f451c86f70c0a28d42cb814f0346016c03f89970e160d9c59d81b9161d181651781a70bd2140c37b87490b9215dc2908605101518562ce8a330b2e28d428185e9034e181617984a7146117f61e484f48bf7079418b45eb82220c1a2cdc20306850ad60e582b48b1b2fec195456f8baa163215ac2b50a1a14bc28681c711d215bc51c83c9112622442e9858d981e06c401d80af0232008a2b7c769146e17bc1e385d5036215260cc8606856b143415a852f839a28da15ac50d056a071c47483c70a9227741a785d5036202fc091819913fe0b9c297856787a617a409b871103760cac3e387968acb194c09d45578cf2082a222c5ef0889152612e82d509bb1b141f382b700ca0aea15ac50d0396073451b8c0f016602bc4488893038e23a41e385d5036204640118a1d06f227fc0948a330dea062c0ca819906fe265c26e870b0aae0ad44ee80bf0c0e17b451a80d70aee2c9a199c0d716150ad616a825d07be) (q (ReplayFast.packedGroup 6 0x181a4f5c3e504e527762db81b08a17142c22d847108ce2eb24e3c44d08b22ada4d7c5b71885264e2328abc907b11a441e463f8bde2f822aec3bd07dd144e2498197012d08ee234823a872715741c942378c7e144c2598404806f017c01b8237012126261de81ac930717c41ed81c29213016c047477187a2264a3b7c6630ee1153e2f4854e8ccb176c3b7429b87a60a6a0a1c37f02850a5e1de8c7885270ecc3324291956a1184562417d82fa2bec5928293160905f614882971705046e08d817c8af7142c55a857b1589006600c800b01711d662f08758903711a45d845dd902606c2285c50b176a11445dc457b889e2aea285c45d08d22eaa0bec50b02f913862f08bf3013a1e92114c3130bb903ee2bd858112e903c60788ad301e603ec53d417d85d605f2113c3e30e2e1382111c5890af6160448440c585d2031210ac2150446089c10c822b0451088e10a822f044608a2113ca93044a2cfa10ac81b13060854113822893072e2c10b8aac90372d8c5a28221152d1f4640d898280c7018c03287d093030b144f2429593020a524c1c925058a24c214ac295058e0b144c14295935e0b2c4c44291852a0a445c94297852e2e62491c6250c321c0248bc91705920b3c489491792620b1c48b481b859a0b24491432987a20ca22fcc5f918d1195618c86e30caa206a4c0c2cd05920b3c4c047d580221f5221dc6a1076e10ea14dc5e9026e06ea080c2c104b60a6a022c04503de3234080493f8bb21be43aa427784ee24fa4dfc1cb128526e6646842d035926de05484d2934b31544b147cd8bc21f32339c3dd0ce5257e37187030c32306a482c95f120a286a4afc6f312bd132e2ed84ca88370ef420d49a182160eb24cfc87f0396227211ec01905de08f24cbc2e71327096c14e484187d20f2c420433f816604840d6410b867e042a13bc289077a31e41f485f703860cec0498c4902160eb40ef82db04ee34440d640f195a629f40788aa290ef002443b47d397c21f4c2e14185830a0eb24c8cb530e7e2d52085c10b12c71bac0c2496183c6266a302c3870c0925260ff87cf00d20672158c5df024225220a1c143056119ce1c0867285030e0c09186150d460e9c14040b7878e02da2a0c44103de32340ec842d0a81257e3788a1692a311040f7875286070ebc1814949816a06ba3b9cbf30f021e946388772895716fc255429f84b60ecc14f493f877a31b220ac3b5082924ce1c38400924f002400c812c85f71eac14f82fb04d9246e00c801301a92466283871e920b1bd453548fd920a23f4504490586c60d5c51044e185e20d12168c2d104020f7c5f74301894e13ac27042a786020a9a3f3c4fb0fcd23f61ad89fc91f30cd415348f7877e0ff2472c2f904d50ac6177879e83bf0ac40ef48df86f6100217bc39b05ee09aa46ec6190e05236e02d80d491b30f1441f83fc91a70f6416c8bfe90832fa44204531857614c415b48c98022001c05c42ad81260f9415683fe8a83175c26985c10a810ab61568c4886bf0d7c464480d878620321bac3b906ea0ff2406c123050218522c2c80d0b16161452e480d9216160c47f435f901a0d7a464c80d1441231e1ec86a29173098405885608c5718ac311871e87931074605415782ae0f2245ac5f30ecd054e0ab81530045228e2fb88269127175c610487987d2209a43bc00701a921961ee82a490bb0f6c41348558b0a29a2420c5e10cae21043498c488fef1d3404747f198861d8431586230fed1f1628585c288330f0c09387c4862f0c341e185df0206106402687f10c5d0a0632a8281062d195618b86550631213e1918373097216c428e4271876e09c464284148b370f842cd447785d211da3f7c7ef109e279a416c84510591e6e2f986b918850aae3cd82aa909b096c42245dd8bba2132427c2c9058a2712426c6b10eb1212e12d826a908b0edc2568c850f79153e38885030aee04dc2a74229953a2a3c1148a9e843b1b0410e483f87620c4c39c4539907e2d5429c8aa4907f20fc112822b1679210e13f8316829b05341e44841851231242fb86750f99201e403899b06e223ca41fca9104322a6a053c5bf015e029a41ec44f15711f4617483428e9b01743e843998386018c0e243478782049c05981ac81a300cc047408d80b6023400480d083b72a343a68a8a829305241cc83470cfa076a41dc6b90ec90d7e1af88f28d4f155c38987608b37055c2cd40958e2602540ff80690ad901d62fb83e900e90876353821c8fef17cc38f47cd97c2100a3e2c1eb062d077e36087cc828f077c3fb4047828e011a05bc0b70f8920e6276843109bd20c62c98505192508ce03d8683046520b60818a408ffb033c3fe482b96021a6c5c041db873205240ed820c90531854413c1c5013a1f5a412c0690419208e2fb882e9043071405187d690371c0418c4813823a049c011480d86de0d6c47348098bae1332403c36d06de232a3e0c5cd0d421f02255c4ab0fad076e032832c80eb076c032807482cf0eac1d281668ffb033401147fb83862f8c0b046ed85da1bb23fbc2eb00451ec61868a4e873f0b1412d83b70b9a1a8405687bd0f620e7c27a8a488feb129c52447c58bbe06d238dc71b0f891fc608e8022855306c415481b282cf2fa40b383ac8fdf0b2416689b28fdb019401347e98d8a31223f3c68d0dbd094e0f282528fc7) (ReplayFast.packedGroup 6 0x175407785ef0e72195c5f983970c9a1a94364831f0df60aea291c5d50bda1ce432b864d0d4a1c0c15d86c30c6218a4372831f0412249c43845098e2a06c2210c4210cfd141e27f8676899f02c405a806100450a1e29185ad0a4900f612e83a305de0a1c293803d00450f2620e859f0bae049433283c9099e1424283862d0162020434384a28edf0f2c2f087728e3f251c0e68a208813019c20445f18be2054c0e144e18796138233ac2c504b61f043dc87bc801b003433a471b801a223238ac00d0edd1c260068860810300340404703801a1c52007c00d001d14a600685288dff00343fe4245801a09120f3c00d03cd0e5600683948df700343e946f9801a1c6a36ec00d0e111b5600687cc82a700340a94047801a011a18bc00d062d1ade00686fe8c87003437d463f801a190a31dc00d0df118d6006863a8c67003436e4631801a1ada316c00d0c7d18a60068634823f003408f456f801a15ba310c00d0c61100e00684028c1300343164023801a008a02ac05519d917064238754899b129c41c43c9899a17041e445bf835a06bc1d085b7038506e60dc8b388b6b00c42d345558be21dea26ac6d50cad10360f18306803f063421c400d90de221c2df800d1136221c43a401b87820312006c887001a227c2ea81cb03a22204434851710f900562f8886b0fad0036006885f010e17542f886090be2175400f863309fa10342da87fb0b8615540188174801b1d143b584d50c4218cc4438703001a005400d888b0de6021c2ce85a1113214dc448886b0cda0354433889508262c5a26aca0d09aa18a431985970e3d11865cf8ba708c22e8a3fdc5d5001a006c0d8886d087110360068015003e006c27e840c8ebf155c389875e80d719c40358c068eb327740e142b3919231d2025c5430095086e04e82b28143028425f821a8a4f0b545f344c587961d620b0c13b0a6e131425e85270b85002e005800702c113362eb84cc8ecf116c4e344c388c220f211bc45f046d0ea61f3876682cf0ea40b3431f89860c7a2eec3990ff50e561e185dc85ef0e5417b48398bce20e23dec3b70f7922362f987150ec519d62f983bf07ba19d4621488780361aca181c35105ce0c0a442c3e70759220e010840a90ff063c0cd856a90fb18a431984d50e3f1c7c144487b8936093424c48758eda1dac45448718bc22212437c3dd10dd133627d84cc827f118409f40f18da603c2437c3bd17d116d62f88015003616d40e183e501a921b61e380b889f313e4305486790ce21b4060888690d717bc3a74867817e030c43d469d87c617dc0e1833b0ec516fe3b68769113d16ee35285bb0eca16dc2df8757074a1a722ddc3a107521d5c2dd869c90c31bec61848138e32174a3b3c6c50ecd1ff637f80928f47271c55845b1826e0d5c38883d317a10c66174837906310abe3a485cb055d147e25c85b10a3d1e5e2f384ed0862138a3c6c5f714b11dfe32387c28ceb19d43b14245877a17541f6824503611c5638c87150c5909164c1876f04890bee17d84148ba717cc3af400f8be210fc00781c28a5317bc2e987630cea1d92043c5d50a510206043808100451dbe04e803b001d1a4e0e283a1036519d633a87570d26100a34ac0c50e3d0c7e34a80a10411003e007831e8bbb003c2ee4147801e051a38dc00f127d1c26007881282a7003c0a94047801e011a18bc00f062d1bfe00787fc82cf003c0b346fb801e1c6a321c00f0c851be600787a28adf003c2b7463b801e18ea36ec00f0efd1ade00786fe8c7f003c3c64635801e1bea08fc00f023d097e007825e8c63003c37c4403801e100a316c00f0c69008e0078022880f101c3b74627932a073448a461f807207f22fdc08f006a06d2145c03500ba062404741e7801e0a2c143809d03cd0fe61ee88b484df078c13743bb824617ea18dc80f0ff10aee2f7875e85730f8c3b2420d87b60eea0f9c383063506161ee876081a726bc35440918d6e1b72013c45508de2ac2007c00f0c7e1c22010c7390a6a0ec200ec3bd07f1005e22e8ab2801f1db443386270c3e005c007801d10ea21fc0698883039a21f44358021004e083443782c701862c0c57a81f910e210dc0f98adf0f2e08640488495160d0086316801d05be0b640ee802103a62182010c3dd004218c420d83bd07060df40c2402787ba1b1419782bb0572009c1d286fc9107223443fc3e90bee007443f4875802e007444182e105ae03540e6809310e9223e3588656910700744418727111b073443a48838bee0fa443fc74f0fad21ce14488730659219e43f88830c9e13bc433488389de225a43fc4f309de2282433c76911491e961ee83ac8e131e9444e887f0f4a22741de860d10ce1e9444e800f003a0b7c384810301721852384c8ab0f4a22741de88670642045c453861f0c62223438486f7110521fe4478bf290cf219c3d2889d077a005c00e83ef038e283c43f47a594620fac51285f7133d1ace2f083cb0cae16cc35987a485ff23e417f42bb8d8a0aea447c00f003a193c05c88898d66195a442c3cb036909ce1f482729107223444786270c3e005c00782d905be0b844448c11110a07d444181e303f22d1a52dc35d03f22e3a52cc3e90fad28c63b588aa944b17845f04a1d87ae0d0a509c6d11891283e06a80928a97174c2a5463f8baa18fa13dc3db04f528362f889ff8baa))))) (q (q (q (ReplayFast.packedGroup 6 0x18a43aa43378ed2288a0adc76914a1036e3b680410bf2074c47588d1119a23b433a884111e900f612e803c8137056c38e80da80db01b404d83370ad905564b181548a7b0e5c20145158d6a1f9a178c5e50a29097e3458608840f1da449042058ed2240a01ec205075a0bc4103803c811f141428d825f011d146e01c80350a79097e02e80610a35079e12f81e68c77019402d82568c4302fc06188bc8c1f210c0d645f18ed225722ecc769149513663b489e889431da4505443d887a128220ac4d9082917462388465156515a62e8856912a9174606080c3126117062f9874e8ad302fc4f0455784ba22122a4c3c70361082634c80a5041114fe4f880c1127513d63ee8a0b0de22812193c327099506062dc8180875719fc431853e864f1594418428d87560a3200bc3270986005c5d4412d801204b443843db829e0f6a078c0af01e110d60a7856900c2067a142c25d05090fe62ab871307f10f6e0a28022808314340204347828a04640d040cd8b3203320aac25f0759033601180810eb9010602081d5039a1da4444895c808317d41e3815507ca09740e281c3019a18cc05981ad00820a1616a828482ab10d41ed83c707fa09dc2fa83db038605541cc834704be209c1888988886b09cc0ea81d310820eee3b488f485470f1c1dd4245802a09bc12287390bc21aa4326811717aa1c1c37183b1077e0c840838bf702e60f641ff85c1054606120b9c1730f49091612280150bc209bc1df8bf707621acc3548739013e1aac27a83d7184e0ffc1fe84350dae182c2ec44f5802a178413783b10e722fdc359809f077e10ae08387a4882f190c19743038d922c0a169c013000e04b2111c22310aa2432137c24505a600541d88bf3022202a42a486b3111e195c39c809d013e1a7c377841703960744494896f12d2230416687450c9625044ba85c909ea1fe43ff83350f660c0c161826f129624dc48e82d70855105e4ac81c7082e23c22a4c2d30bfa005220bc74505b7192c29242d385a6294c0e5824512f50b4e0e681d512b209164208014821b239414f40f18166008a073c6e9021a05d200ac01505b60afc07380f105a62744165824485a703c407382db002a0b4c15f89f7058e091649989aa81e3039c16d8a55059227dc435841701cf0b6c00a824501ce03c443586bd0ba103c643580f0859f0f7c33040f18be21522073c2db057e31ac073886b0489039e16d82cf01e2091416d80150e8a04a42b786210e1601fc073860581ee035c54640f1802a0b6c16782bf01e10b3e16789990592262a167c2cf058e2792122c2db057e005412286050ed2273c16589331351181612282db002a1da4169860513ea0b1c4d4454993620b244e140a787ca09741e3833f031216b435b8047014e07120c4c14102321d62078c3c707d217dc0498cad10f220bc3eb8399028206b403a80a303ce062c0c480f104ad0b6e00a860f0a920b6c52a863b039625f231dc60f002a007e435801e8c1f183c16d8a6d039a0a5c4be401f803e021a307c2db082f183c53642db85b6105c16d886b0c7514c616a85308c771dac31d401f8bde0fa46568827003d1a4e20984b88c770b6c3368a3f0bde279400a85d50e8a021c5038a470b3a168437980c30cea29343858a351386104c19f8bc503fa21e431bc0d7162d0b6e12283eb0aba0b6a310c6f30de228520acc68b05ae05643c742458ed6091219fc3c7067d0b6e122876913ea005408b83bd14d20b6c28689cf04b61bc44228a6517f2040c50c89cf13ea25ec05f83dd0c1a0c8406b82e1145626a464686a7087307e40f18adc85b7005408b8a6913ea0f6c10689cf04b61bc44228a6511462fe213ec0b517f100761c382db003909d613a827d075909163b48a52824304840598988802b0054487824503a2295200ac76b0029098e3218288802b00544788245882e1882107c5cb0dee105200ac621082e00540e389588077098c1078438802b18844358621048a27942aa84fd148e28fc33a89c3078e00ec00a46218c7629b431b86208d0f1adc45c463b8ed218dc307432985ce0ca2067c0cf0c7519f63f086948c6f0a5c2ec46218ed6294a307c76d14a917c616689808bb3176448681c712f517660e681d3118117462e889b10596262a2e8c2c5058e2612034c69b03fe01a431b443f80a20eb201dc5d507da06c401d83e10be2027421f4507868e185404e8046807b18d401e42ad8ba213f43074297877a024c2fb83e90a1a310c14b8277055a077c18885068a4f09741f386c505aa0cbc5f785310dd619f431a8526865b19ec19645bb8be60e8438d878b0ec911e63388479193915ae2ec86210ea10cb6603844700ce0cb2210c26102a50c2636085ba81b71f1c28285f7065a036c2b5411f8be6176c28285c30842047c00480a5061110862f98c4a82b302140a1807f004502d605880b50045047e2ed81590c66047c21043c989f60f22184c5f50a0a176c0e08693061218ca29fc5db0a0a14fa2b8c6570e721a9431086c31025036e2b8859101b514fe2c8853e8ccb011c65645ad87ca1adc0df42d18d8a0b42283c3e90bee209c4c4426583f2099220bc507082e15242d38086882f021c2ea80ef0c02175431c8417188a0284018437587ae0dd2268c5ed13fd0aee64e84d10d860aea00ac3e9195a1f5400a459f836206cc12180308a4b) (ReplayFast.packedGroup 6 0x1f6c0048331025e042c05d83ad05ce0f44087815b044e0f1c2a8868d011607d40994201866e1fa403a84d909d2030c27782f5071614a416381f906a620ac5098b8882b308f40ac416785aa2fba0acc20106fe0adc0b3826102b10ca61a98328835f323421681ae8aeb07340ea89308acf0f6c373802285e30ecc17845518b1a1e62271c76912890cb62b388af03c622b218ec32d051103ee2a180fb127a0c744ab42f18dee1a8420a41918e921bdc0c842278bc6089c40e877705e2138c2188a2e844f089c2f185510f3210c4519456781b600344594525894e2782119c1e304650e56186839488bf15cc22f433985b20ce228ac5150b0908f6311823c839f073c4eb40db85ea036a1d5c5db075514861e3860e8a3f220c2924161890e058228cc5df0a3103361588bf901620332149c36703c60b2c149431d8b8e140c290880b10220c7419e873112aa16c450f44ab86460dcc28f423385960d9c11942a185ce0d4c15041c385ce0d5c2b341418662011c413410f995a05041f485f704e6177c02384ab0b8619e414440478562043c0a08687008d043e1f285ad038604640c485bd021d020604085a28acb07544a9414d902e153a0a1c38507860ba40a18041029a1064011450b8dae195a01fc03f0ac908965c38aa7044a2e721ddc76d07750e562ef804d072913ce2bd84f30a161d9c4c940db801a07340e980db07ba23642ec456b858a31fa2afc76d0be1073e0e7800d039a24ba0e7c769039d09d6091838307720f5c174872104ea05aa0e7c55f0d76157c006856b039e0af44f4456b857a24ea2afc00d0d2913663b684d88a47246c29144a18c4a2372006c00d0eda09dc42084a08aab21dc48445298ed22672006c00d0bee0fa441445238146008a006c42107d217dc1cc8c4905121b0c1e18317001a19f2113c5750af228ca0e0c1230c2a18bc05980af0b6e011c0e088db0339077e1f48c490512024c0ef8cac82cf0f7c362822702ce0ada17fc2e707a20bfa273c36715c113861128adc85f70ed43a4885305f5137e26f8a9916fe08945a3429188be0a421a6c3a30699043e1d1810e83bf077c4d044df89be08641158aa089bf2e5410b8ac888bf117c2e8851088bf117c235846d156d0a461488abe86370c6c49544cd92560c6c4a1422382ca088a25bc6dd0761102e35883090b6615ac1d086c30ec219bc36d437b931e0b9c4ca436d8d3a0e32111c57f04450c6e0f1891e83bb0d8c0ee42878a9e310414d426d86120cbc3a785b7080509960f1899482930f840a4420d86f2083209bc71106ba04dc2a78bfb04c90836174880c83bb0db44c74021841a1944106826d11d623b401081dd0bfa23d422188ef0baa021c60783c70ae6165405481b111d20444378841306f60c6c14341dd8042110c476886b11a223ac46686750a4623d2010c8ed10d62344475826f004223d433a88cd0bce030c33b84ff11d215f421884cd100a1dd420581dd0511102e474826f11d623b427584a70bde22dc2ea8087078e12dc2d388e30b3e0ae2010c5fd119a02b443588d10bde102c39b8c8911da139447484a70bce10c406184df10060c8c1bd802111dd0bce25382f310a109b6106826d041321ac104426d89c2220c13644e18baa03bc04384ff0b4e1884136c76b04d910ae2e48bdc85e7179c179437b8b92129c273869284db23d40e588c484cf0f14294420d89c2099c106826d1222099c48088cf0fd20dea133c4e11202230c136891104ce1434467426784ce0b641bdc8d70cea241a136c4e1077a2fcc1d886b30e72027c096842a84cf0edc3a481a710ca2384379826d095a215c42d833506f6239c1e9835705ce099c3ec437b8672100446b837b0c3109b61db8749034e1bcc256885110b60c7413688e707a60b9c2d887d9121a096c2e088d684db1bcc136825b11ae0ce61eb86c506720cba136c4ad10b21ebc1db86a104da078c46f88ca89c31384488876b11e5138644484e1012631a2154c3a504c20aa2104cc4905120fa42f785d50aaa283427f8827195a024c0d7855f041216d2310c5710a45186616088ca8a232ecc5dd8467158113ce2bd850b0f45105e1e38556825b195c35588890bc20c241e583e309e6105c09641018a2204022f2c09f017113ce18485e5047b1864361870883bb32b438684f282670d3c12a412d8e121b0c11e86f90c62309c064812d03b904c60998131128d149e160884a86730fbc20083a506720ada20bc309082e1aac3ab44f3825e1542210c5f707d22082206c5270aad0106130804085ef108423b427b85ee0a7a102c3690766103206dc76d116d00362e0800c80830f7c62e400d81b60034020869904f6074c102400d81b60a5c06d800d077a01042f9869503a61a2c33f86a11886183406b84f30d961b443108b1e84f70f742f981c304f60efc621876303be1c641d68629021510ee379843a82030f440804699839a074c45d410183f2040234ac1cd03a622c2345c1cd115d19fe0e688c48cc31da449d464d8ed225ca2ecc769118916263b4892c8b0f1da44a7400d8bc200322c0c2e111bd14562c485870b0223ea274c76d0bb101b6036809487830b7428a42f189d20bc2146c3c105190a8e1c282a28107016c041438187021c2a09fc63d027d190e1e586d48c530c241e285e50c5216e43a986ab0c621c0c37645e5878a)) (q (ReplayFast.packedGroup 6 0x3401d801b017603ee05082bd040102ee006895b03a6288200dc03b01760f1c05081230c2a006c1bc827902d502ee006888914ad028600689be807700ec00f800d017604a44f3812f05ea028401d80930bee0fa407d89b3021e27cc19881410565043e00682cd0e92143c37b85cb021e27b442284ad13de0e7417940fb87d217dc07d8288825f208c01d412980760bd413b40bb81761dac05040bb801a00ec17a8823195a024c14b85f707d2288409780bb11fa0f44173871106561f243db8289189203ec35c856b1389028601d801f001a028401d884113f102de37286308143028400f803a814300ec050800d05920f3c17a8823108232b404985f707d228b409780bb0e220f343e487b70ec6312407d86b918fe274a050c03b001a210414b8a5680fb112403e4087834e0ed43a482e705560a6a01dc0870ed600ec32880b6807702dc04380a112621bcc01d87d1124a096c422866d12a500ee04380a10de602dc3a582f5025200ec4ab40a1816e111404380b701421d2c17a84f50312278c4e082c504b621143368a3c8313021c05b874b05ea13d401dc70b0baa150c33680ef09fe035c2b482bb00762c7458b8099082610c451d40a1816e1754043874b05ea150c1e3856f181e04a40d8801309ea1c2c0c489e3017e02840c681bb0665062604380b7025217541e381b105ea1d2c38584f5031202fc0d581bb8baa17bc30381970c0903de07b8a8c835706ac04380b70252062405f82f50e961c2c27a85430666063616e85d5078e06c42b785ef01de181c3af84ff0a26063406b82bb00dd06ae05b8191825217541e381b10ade004c6078543014317bc07783e30eca1e740508679035506262e585030baa0f1c0d88111178e17a40d389df0aee14940c840b7816e003417a80870a1a045c1de874b120a062449c89771256172c162825b108a25ac2ef8bf90c7202a40888bdd102220543d787790c1a0a4c170891e8313003408b82f5010e1d2c38589050a1a1abc0c481ba839b0afc30641bb801a27cc3828a28831304341de82f50c1a035c17089b915e20a1c0b9c00d03e9043600680c1017e27ba05bc00d010e1bcc4f3895b07aa02fc0d38749016e2714162825b108a29040b98a4f024a0f2451b8bc306620e8405480d7149206ec3d587bb053e0624086829305ce2b644cd837f144106ee006857d13ce2714162825b108a29041ea80bf0bd21e543da880310920a6c0dd8c7f053220e4510812f0d7207dc2d781cc821b096c1da87490f5604320b9c00d0de6279c4e282c504b6211452085df07aa02fc2f481a70a06172c2bb828714420f8c0b987950f6a206442481bb18fe0a6409786b903ee073408881910ec2292438684db0a9907362ef8611036202a41d1834d04e20d0c386869f069e0dfc3a382e30c3505ce2bb85cb0a06096c37983b50e921eac1b982fb053e0abc5ee851d0d3e0be42528411136e09aa05bc00d010e02dc0948a4e816f00341e3895b0bd2069c28185cb0aee02dc4018bc7148205cc08887f5032105ce00689e712b602fc1438a2107c617a40d885b7149220ec18040b7801a15dc2e585030de60dcc42982af17ba14741078111096202dc5204081822e26240d0819d015e0202043c173010e07340e5893a839b081c0438173001a072c49c408782e6073411385d505ea150c0e5866d01de021c4b684ff0b3a25cc15d896712f200ec38584310dea104c5d74227839a081e17a851e839b00340b981cd0403072c4bf41cd82e600340e58889111e24ac4b587390cae02b4377869f05861eb4407800d0c960ec40e6897683eb09944de41898f5609ea0b9c17303120ef4327832103a906260068173031219b452b4189911e05ce0c483bd064205cc0eac00d022e19444bf89f914d628b40e9c0bf050d05ce0c483bd06421ce432b8bf30762041c0b94189801a0bd40c48a5712ba27a452180bf010e16742d087dd14a21c2c51c803b082618da0c4c2f50cae1a7c44481890c962fcc054851f001a29044f38a4f138a13ac25385c907660b1412d84ba839b0444215418985ea147c0b3c00d149101de03b8a92807b0b541ef803d02cd06161e380f117cd04ce1d2856081b709741f386c50a61034e29f80c3017e25ca006c76d001a073406d80d3127a04cc15e85f8826700340e6855f01b7034c00680db030a04cc0e681d31165036e35d855d01b5061600680d3039a138a006c0d30fd200320aacc8d085a06d207dc3c707320cfc0c4815481a7034c14b80fa8203040419440d381f614342ff83dd05ea07340c283bf17fe234c170895101a6000c0e981330659034e36b86d101a506160e680fb0a1a0f7417a864d0b12074c2ec83bd0aba106c19080d70cc20e1c35385870186081c4dc843882670c241df83dd0bc21ce432b811718020e5c3658403030903ee099884102660c2417a80fb07c608f40ea8bf30796195c444828f00a2309c31840fb82660bd407d81d5861217e42ba864b065e17841e5853d0e71056e325839681f70a3c3b6813305ea035c2b485ff0bf207345f983b107961ce432b888f11122f0c05481110dde1a7c2b287d101f609bc2f983090e72195c1cb86430ba61b2c18141338266074c1dd413385ea17fc0ea81cd0abe09cc3f485f7051231241f488230fae209c65680930842005426c84e90e1a1ae403a83370402) (q (ReplayFast.packedGroup 6 0x36c01dc00d00de00ec05b80f703e2006c122827301be02142e088fd007e050c090810f0e1624141258b96807f09341c5403b80de03dc00d8245016e028401f8273001a241438580df0b8223f40a1803b0716092455380e1066500ee00689050e162e5c55786d90075028605b808580de006c12280df0d1a0e2c0a3406f8036091405b8085026601bc0c7819b032a02842ed88310a0a2f0c19884cb0a360e8c329886302761afc267856c8143003405b89050e160214037819b01ee006c12285f301be1d3c1c58143048e2e6c39f8b9c80df04cc00d824500de00fe09288310662164c2658159007d01be00680b7120a1c2c099808501ee006c12282730be6037c3a7838b028602c407d80a10bbe0ac40ac818b02b608e403781b30742344c3688185013101be00685df0be61d3c482870b016a035c04c818500de30e436881a90ba5056e0ad80988143006c12280f7016e09cc05040b181ee02dc042870b0036091413980df071617cc3a78199032602842ef82b10c2206c406b80b107460e841d285670ec604bc2ad85530d5a01bc26482350cb102862f9874f01410566158819f0c2202c41ed4133810a006c1228159003609142cc80fb016e03dc13985f30e9e035c05082b109f610f42ef80b5004604cc0d940a18142062600689c514ae29041cf89e682b3022c06f838a810b006c122818d0322048413980848243176c09285050662164c28d8327068e06840a780b4810b003405b89050e1606440c680f70036091406f88fd174e170404c814302422e5c042807f031217cc0cb81a303fa177c0ac861083472e9c5cf8461089e1b445d0855b0ba506460c6808b016e051a0c6c0b7003609140c6859304e60034482870b01be23f455785c101c2035c587418d801a02dc00d8245034606940a8812511fa1c2c4828ba703131cfc5d2410f801a043c385890516ca05040e58144816f006c12280b717e506160c28189159211ac561418988e211b45df4185958e2f042378bbc82b72e7455384711735056626087c501690536148845f029a14442318bb4829b11bc40d4147801a03dc00d82450b82051c41889050241051e2f9870b0bb6049428284cb0756107c1e4852b0b76174c12181b4816f17cc2b880b6828b00344e289611411050e00687ee82830034266412f843a1c6a090c10f052a0b8c5cb410f801a07745048367133503ee08c8145033d03de28680a78036091405380db8b2e1342053c0db014e0f1c00d82450aae17cc06f82d50d8a0ea44d287e281b700341e3801b048a2f0c5e38889120a1c2c13980db0143072c05040db801a037c47e89e71482256c05f8a4901ae13ac5878b210716140416e808b01ee2c2a050c00d0ed625fa00dc0090036231c023c01b0fd20034050804700121d1417a801b00ba040c06d80fb0396031452089c50e3e1bc40a684ac81f700343b5895a81b7050c10640a18012006c05380db0c29011e15e8008807b03040e14009803621ac004403b81f22e8a004c00d0012006c01d855d141100ee006876b14362104050400980361574004876b01f5002600680fb0036002447e8a2105ce00f44e2810f1482011c01d410f801a1bcc2568859067a1f04524403d878e029c0874009801a03ec3a586f30036150c00489c5007a266c1b382cb03c604840948a41025e293c385857716ca2df42d1819b09f62a6409bc0f9000504be00683c9149228dc218857d0d0608cc03d84ed08e60e443d44129876a1734350884507361052090c00d138a07640af81ef022610942208c8d000e048452080450a8213ec2d18c1909e628da090c6a1015a2b5201ec6c507ce0b5c0ac400980361b141e3825d014e105c16882d5007a036c17784dd030a00242458284821f0034510895b0b621f2c5e1881f0a9e293a05bc5e10e72195c1cb831f016d03ee00d87e9001a03ec00d83cb04da056c39c40fb92fe072c52b403b801a28844ad872d1491006e00d86510076006c05d874513aa0b6c3b589d88177006c328801b003e03ec00d874500760b6c05d876b0e8a24f44fd80bf050e111450240fb81f61dac07d801b0e8a00ec087866d1401043e3a28191136a19d450140fb80361d1416d803b0177282c0e5894480bb00344bf81cb0039006e006803b0036073c15e861517aa27e42db805d12721dac42e89e680bb00340e586bb13cd006e00d82970036024c656805d0206185428382b280bb003402e803b0f7d0176006803b003621042fb83e91052286a00dc00d0076006c02e811707ba1a8c50b405d801a02ec006805d022e285c15e8a6a80bb017400e40bb81760f0c06281cb178625da062c00d0f6102ee00687be803700ec00d80c501f61dac35d80ba81f700ec00d80c500ba02ec15e81d4818b00344fe81d31285017600680fa8037006c01d805d0ed61abc040c00d138a2824162825b0de220b202ec03b0d5e007405083c302460ba4062837902d6040c406861503d6179200ec00d14ae0af4504401b801a143c01d854300361d2c087876b01760f74090801d0252048c1c18bed0c2a2524290827f015e0bac176814703e60204380805d0c8e085448f81d30c4d04a600689fd128604dc4c7410f801a1d2c28783e3021e1dac3578a08821f0f1c09182e906f20c641518655068a248c41282108037003401d801b0506286c13a81d48037) (ReplayFast.packedGroup 6 0x10209dc7e9081904e609d8138838b17cc63483e907320c5a03cc079013106fe2e484aa82ef1e5c04c4157897e224a0a5c14b07060f0c20083fd05c20e9c406414b82960176091862f00820bd4040876b00b9052e020801b002a18540a589eb0565054e2188098827307ac1a881f6802f127400b809880c713cc04c40418e96004415e804106ea31a2020c2e9078a018c020813902ae12da09cc06302720f1423b85e1076208a4154406387c20ba403183b1062605da031c781078a11dc1f08063038a06fc2db8153013e06ca031c0630a45042e2098098806f0dd42c081d50376089c1eb818d028200dc07d82c107660f5c1de810b0a4e1eb419a83fd06420d3c14a86f30252081428c8234806f00dc47b41d5877a0fbc143410b81522fe408541c18b16026206dc74b077e0c8400840998382036c103866d0132007c06d820703830a5c04c40db8132036c0e0866d0411070606d83eb0161036e1f58099043a006c0b1803f0496040c0a589eb0566036c0e041c98ed6004206dc3eb01b600fc0ea822b039208e2115c3eb01b600fc1b640db87d6087415e80da843b07440ea401f803e082210cc21906d60d940fa4219830a0d840cf42178d92312201dc387070a00ea10ac1ff0ed604920ffc0c50e4d07660ad836703e501361f485f70d8a1f5a023cc69008e0f9402685f7020d01363a580810c5e049c08e86fe808f0f0c3a580470042074404081b318d218bc0938189015e01343198cac809b1d2c0408c4905121d6c1f482430bb9011e1868c69009a1e32008c011008e0764447802083b3011c05bc2bd016d072e0b98276821b043414380c3021d04060dd82c5050d011e00881dd008e00440ee86bd0022077402386bb002207740f9826d008e056c28681c30202006c123410187ba17cc2e086970ec609fc35c870d020106f610781cb01f6058c19f80af0cc9011e0de804704e6091a0dec20f039603ea008c1bd0022071c0e888410439073e0b380c3024906f600881d1041d00460e38011052e03ea008c1c7002106b614b81ba833b0a5c113410b815a0a5c11a401180220a0c1df83ef0c9e0a5c0dd8227046608d4143825b058a02b41d986570e720ec417383550d3e1bbc08886448023059414183bf07de1ce435983b1107e004418a865d080219a40ff80ff09aa0852078c43501e102062ef820d0bb609842e285b70b72083c378874f024a042c634803f02c6011c09182f501520924040811b00fe03c40c284350ae6166410384f108261a0c03d884f0fe611d2085c5b70e9e177c1f48c490512209c65686c3031210841e383ad035a1bac08586350519064e25384eb097105ae0b5836906ce068a0b5c19f06e207da0b1c615007d054616e81d882931a2412f413b86b20d8413b41338b5614545d24035858a00d2083c1d1020e0082013c02715122bf410b8aea804f009c540821914fd009e11584e0802f04cc00b84c3004d04ce00b813308c6112c55e4133956e115c5d6412f838e0082083c3990729031616c80c481ff0a5c0c640c585c20b7c1de80c50502106c1de80c5064209e40e782e705c2064c1a982df05220ecc0f18297050e0f4c00d8133022e09740d383f5006e09fc15187490b960bc4153813b04b2177c09783ad0c72187418240c5852e0a1c0e3828481470c841be83a302910286083822d087d00de1d8864f077a17843aa80ff016e1d5c14b878117e600640b1838f084e0f5c5ff84d50dae128c0504035858e0642019c0350066262200ec0a3069e007401b8299004205441084037803a0d3c01b803a803b0a6c14f82f502d609c41ae818500fe031400e8bd5010216dc3a7812482d70a6c1ad81cb0466006c139824482a30d8c0fb82e918d2166c1ca403785d2006c09183c3061a0af4122816b0caa05440de8349033a166401b40a382ca0a6c1b7836903ea0a641a782e918ce10641e18cad0126054c051847685ab070c3b581a8859b0774161c76b0421036e06d876b040d0aee09281f904e10ac63b5815a855f123c01c853682ef13141e5817717e50036006837a8557003418d4021801a0082151c00d12090a7e00688fc853700341af4299801a201a14ac00d11850a4e00688ce852300344d94287801a24e2142c00d11ad09fe00689f884f700345314279801a276a13bc00d13f909d60068a2684e30034510426d801a28b2135c00d12ed0996006890a84c30034527425d801a27ca125c00d14bd09260068a52848f00345364239801a259211ac00d12d508ce006894c844f00344a1421d801a256a108c00d11e5083e0068a56841b00345204207801a28da100c00d137507f60068a1083ef003447041f5801a28220f9c00d143507c6006890c83d7003447341dd801a24420eac00d11fd074e00689bc838700344e941bb801a24aa0dac00d139506ae00689c8835300344e241a5801a27320d1c00d1195068600689a8833f00344c74193801a26320c8c00d130d0636006891e831700344ca4185801a266a0adc00d1359056600689a6829b00344d14147801a13da09dc00d13d904ce00689f4824b00344f34121801a241a087c00d12e103ee006897e81b7003453040b18baa2f5401f40a797aa029a03fc0f700360e141518123048a0bac30a833f015e03c41ed807f033902860a68098810b175400d806f8a2e091201fc01b048a)))) (q (q (ReplayFast.packedGroup 6 0x16742c789090049021e043807b00ee2a4424b84fd02fe00845a5817102f62cbc1458b28810f01ec03b8a91092e01145a7819b0b3a165c5a58401040a0fc45a6826f02a6291408584fd147501ee03b8a9102fe2d2c200801c80ef03e40018045169e12441168b4d000a01b60768ace80d32ff4141405582d22ca2022c481020a2a4402a800304ba01146848b4c80ab041454881ed0097038456f4045842604d45978481020a01b41208b3d00d22d7402a87a1192e0c94548825d008a2d3456f80e30812012c594406f861e2d72036ccbd049d01a6240830e808b09340728a90806f2ca438a8b2e804f07440104015804e19b4006c2df018a01b412d800d036e06b2006c0c505be01b412d81bb017e0b8416c8027013e014417a8069008a003401b864f022e1c2c151801480db0b8416c82df004e027c02882f500d200dc0368077008a0df400680d7021a139a036c069001a00dc04f8051004e193c16f82e100d90116022811303de057c22084fb10ee01ec08681da80db031403683b50e920afc2ef81170c722fe408880a900de0d9c17f83070c2e074a037c2f5054501b617a85df077a045c0aa870b054629da034c2e100d20b8404f803705be063406280bf001a014417a80270c9e0b6437985df077a045c0aa870b002b035c578400d806e027c02883b505ea1d2406282df05c20afc00a819104b601b415581a707aa02fc037837d02e60034043829d0f360682037c2e1013e00dc00a82df0322014403682ab018a02fc1ea825b076a0bd43a480270c9e1bcc2ef83bd0176045c31c8119048a03340ac870b022209f412f85cb029e01bc1348b0f05ca00340328a1c80df0d5c190818a80db0b8400a8069836e03fa00ac03700a2027c06280270c9e0b7c16c82e100da1e9c00a806f00ee1bcc034407785b20b84051406985ea0d9c034817303f21c445c6895f14b501be17a806e80db01440f181e1006e0bd404f80c5004e193c16f82d905c20aac05f85df0176045c31c811917f209140d280b50dee1c2c1b380770066066403684df0d9e1a5a03bc0cd161e01ec02d8aae806f009c2ef863905be014401382e1013e044401b81a30526078c06283b517f202a429387ad0de61a3a01bc2df077a014417a80270bbe0b840aa829702d600dc04681c7031a050403b408d806e0b8402882f5004e05ac16f83bd0bbe055414b82d9011a071c0a0810d15c100de170805105ea0b7c14b803681431f7c6278280806f0e3c0e3803680a30b7c05083750772009c16c85df0c5e2fe41ee83fd0622014406487f0814302840fb81c70339028606280270c9e0b7c16c82e10bbe0ef408180bb022e05545fc816d033e09141ee80df07f21a5c1fe80a105461b3c01984de813f009c327809f014e040c0f940a785c20b7c013864f013e070c0ad80c505ea078c1d980a70a4e1eb419a811702da076415185ea814f02a45fc409f83ba0a5c0e380fa80df0fdc0ef4027852e0b64013806f018a021446a81c7126901be1de865100de008408b802706420b7c0a580a7057e004405b82a3109a06d2037c651004e0a5c0e3810e804f029c16f8027013e01bc01081c70ca202e2037c2df05c202ec03781a1032219d4061c0df0021027e14b82d905c203144898095838e02140104027813e0a5c16c80d7077a029c16f82e101b6008405d8117048a01bc0a589b90642030c27580110cea074c0d2820103f20d4c37b811b00e201ec2cc809515f21b64013411b82361f3c10583971519046e540800915ed02e614b80b881b70a5c05382df038e194405cc1ad006e19d400840a7814e008414b81c70ca208d2053c0a704f60b7c05381ab029607f41d982e1029a078c04f825b05b20afc0618297077a26e406b823514e20a8413a837d09cd029e04f806f8baa02ec037409f8ca2031204cc26b0132255c05881d1117d0266328826a806b042c04c81bf0fe500ce0198009032a11ea019c0b1001300241bc837d007d002600480330033040c0a540098012072400c803380120e2a00cc2bd0102029a004c0090a1a006415f82cb006a0a441ec83ff065e1b141d280c7056d00661c1850d0226036c1c1850d032a0ef44c48033022e0ec431c801b02da1c2c15185b90b6e091400c80b916b621fc4b1809f07ea0eb206dc3830a1a063c0ca80db13120a5c08b83b102da050438582a3195206e458540db8706143408d8009032a0b6406287cf03f2036c4c48297022e05b40a0870b054632a405f8afe8237072400482710a1a0e0c0e981cb05960e0c13b850d03a606541a780110de604a40b6827481e30fac0b1820700362f54081826f0b7216dc0a5811b01e10026004838b05360612004c383033e14340c7819b032a0ef44c48033001218e412285df0302006405c8963013e1e9214dc2bd05610a662248684851b112420242878892184a141c44918a10a06224840e84ff112421941478892051a04cc475013109e6233809884e711a404c426d88ca026203dc07b0131099e276809884bf160c04c425d88c6026212cc46d0131092e2be80988493117404c424788b60262121c459013108e622a80988467114c04c422d88a20262115c44f013108a62268098844f112c04c421d88e20262104c46f0131021e1e98086840f0fac01f400985ea002205dc28f0175039e2b180e6840b192415741d584ce) (ReplayFast.packedGroup 6 0xddc093818905ee1e7a01dc14b007d00e6008814b008d00ce00a88df0ce613fc008874b002a0064346800509f60a5c1de86fd00661704362832f0fb618ac04840338022035c08681ff160e00cc39981fd109a0802019c74b00662c1a00cc50d003100ce37987290e7e2c2c5868b05070212842c88c1a804b07445e28bf3010100661e3813b00660f1c27f82dd0032246c43b802500b6085c0f3402589fe0b7400c80250d1a01d4129825700760e3201bc13904e20d540fa403389fe024c00c4025878e0b7434680250066312401781e910e500ce01282d10d1a312443b891b05ba1b240f3820303d200be3608262804b13fc00cc01918d1001627f8005005e00946248c68805f00bc14b84ff005e13ec36280330a1a0402019c005025d00be36284ff09f60014010814318d207444448081178a02bc026402d83a20204317402b8fd231a2014c02916262c641158b22805300a4588826d163500a61148243162900160028025877a0732011c01b0489006603f8009803200fa002c0b1000a048c01f400587e600fc5ea83b10101000e020808117a900060008b5300122a44011821d04b2091c13c8b5500062d3c5a6800503da2b3c06e8ade80470024548800116a6060c0008b53005200ac5aa866f00122a440008b53005a2d3c01280210e6a2d6c32386e30c1213ec31684a91012008a016c02b16aa002401c8a9080570004340899080471b8c380854b00450026004802d091e00aa016c009000200b42428990805b012c5a78009005e011401b800300922d6426b827f0fd60c2c5a6802d169600cc01780030012051c25a842901062b3a025c001001200bc5a9887b01d501265a78001001200bc24c8045169a00dc0018b530d8e2d5c0248b5b0e7a1c9411b8b4b16ba1f7c0638c4f167a01641404049969a00bc0018001001212643638b57096619045a78045006e2d4c323860b0e861cac5a58b5d018e008c59e850f00b20284146404580022d4c333866b16ba2cf406380ea805f002424a802a801300045a98045169e090c119822916aa000c5a6855909fa00bc1268009012d0116039800116a619c433d8b550e5e2d7201bc001006e2642019c08b006500de0008b530afe092c2bb8543006e0124242848f169e15142a38b5d165e19bc00d82650042175c027403780022d4c125854300a6012c01b8b2f0a8e2d3c2428045152100de000803715221254305405380022d4c125857f0042000427c4049805600045a9857f049615dc2a1804904ca008420e85d7009619bc0298b2f009f013c0754053805600045a9824b1522151c01c8b4e809f30ac19d89190a75012e0008b530a862d7417e8545165e01ac5a7404980562a442a18045804a2d3c0228479169901160128b4f00022d4c13c803988fe04da01bc025088e2d3a012c00116a6091c0128b4d026e1224015402f969600b6000874316a500ae000899080471b8c01187c280531cac5ae4025800210bc0388411093613fc016804f02ca00943ef87e5069601f4000842f00e2104424f8b53189e08c45ae866f0426126c02786cd0da62d645ab86630c821a4414085430a8e2cbc05e8b3d03ae08842038b4b0dc230a2012c001085e01c4208849f16a6196c5ad8647093600b43698b570c820a1c287872b16ba1b8c3bf802380821c1a000c03916aa00ac000849308fa121c5488b4f169a197c027863d004600940b2823b195601b2012c023005600042498a9108fa2d3c0278487169a00e45aa8025005a18f411d80210efa12bc034402581da03840bc816f159e00dc56f402380ee00ac0008493152200e45aa822f169614e410987ed0095000602280290056008c2ca85a1000600e45aa848d090600945a68b4f00b618f432f802f00920a6456788351066020c04e8bfd01b208fc59e800101e900be01580230b2a00942d080030426020c0798ace80532d2c01c874116a9008e0158023169e120c022402380aa2d340018039085e005c0298025004603cc56780830336065c5a5801d0a1a05b4654402380b600e45aa865f0c7a00ac109808b011201bc41a883317fa03640178acf013a008c000802916b2246c10d828f03f62cf2000c02f159e000402b8059189a2cbc59e84af0e2a08fc0108b2902f62d2a037c21300722d5432f863d053200aa029c05500722d34001802b16aa150c029821300de197c140827f000213ac09f406f805600e45aa865f0c7a0d04036c8370531014e02a8039085e005c5a6800300a603a456f4053805616642a1803916aa197c0418acf005e14b43ef8059189e2cf413f805309ae2d6202ac02b091a011609b8a90805700e45aa804500aa000c11c8209005501560368b4d00aa011401c8b55098e2b3c0768a91033604f2036c04500722d54139822b00572a445a7819b0055015602280551522066c01c8b5500da2d341158b4f005700ac0ae406d808a0154548819b169600e45aa8cb70e762d6a02ac03916aa09241398209169e2d34001811516b600e45aa872300dd011601c8b5500f62a441248b4f008a01ec01c8b55152208240018273169a0154263806c80ab00e45aa807b152209cc5a68021043e015203dc03916aa01ec5a68cb70e662d6a03dc03916aa08ac5a7802b00ef2d7401c872916a901161c98b2e807301145a780771522125c03d80870006089c5a682050072)) (q (ReplayFast.packedGroup 5 0xbc0078079003a008c00a838d0022000c0e8802b03ea059c0e086f304ce024c2fa85050aaa1e0c43b8aa915562abc319802d02ae1c3c2df402f807e008e1868002801f008c00782948047008400180250816077416180230a1a0a4a011c0210006009420581dd0e92069c1db812101821dac108802301be0f742e0803b0d2e07ac14281f70d720f4c1628996803f00cc00f4025804a13f404a4025836e000c1868019003f00fc634401b8cda007a00ac297002a000c00086c505ae0ad416783a5019d005604980150bee000c2ed80011046026c1f0876318920c7411e87170d8200bc0a4801b0c5a108c02080d50e9a005c00285a900c5006e022802d05ba18fc36f401590460092004c0d10bf5000e00c8009000609bc00d8c688013030c0018009002a00ce02e8c68802b00241ee80150549002600c8009007e0b0a004cc67000700242978003052e210438582a3003a00e42d2800f04460db45d240098392000c008874b054600e414b838d0e1600dc09980051746000453c874904e207d401982e70fd200241e08c49042a073c16a81430d721dc201cc003052e00fa001c093195a0fa40ea82970bee0a2462487e901ce013441380a50072020430a81068003000c00040398bee170a001c2ad000500261d783b5041d000e00f80018002000c14b8009004b0744007c8410071000600182971082083c00783c30fd20b8c000400f852e2104040800f036500060c281a9024a0b040fa8145000210940d7844102260fec2ed82250dee0982007c2971082011a001c00f178e0a5c001802103a200941e38889008f024c65680810a11000e14b80f700060af43b581bc801f303c05780b3078e17540d883e9001d0106052809d09a500f6069876b0ad100de09c8037042100ee17a81c500a20a9201cc2970599008e00a8039050a0f7401182a503ed008e01181eb024207c4173835701960a5c14a403987b2008c0f5812103e21fa414a82a5007a07da011c50d002a008c19c828480470a4c162843703ee0a4c01085df077a237c0aa8023034500ce10684eb02cd00b600285008047078c0004005800a006600a8726800b006400284ff09f600b40e88021004600fc2cc812301e100b60018c690fd2000c010802d0432061463481cf00660e2415d8a13105500ce0018c6900420f8402288a3004900b6001802118d201041e1802d041e0204093811d008e06cc1f088a305ee16b2001c003007d006627f84fb003200cc01c80490076009a024c4e5035208340b381f5015a129c21d8011041e01141ef82d70cae1b243b74045807604b40c440398076008402083c3007231a401681d105d2) (q (ReplayFast.packedGroup 4 0x744542895312ba042c01840178032000c01280230fa1000e00c8025002a009c4a98569000a00e4010807909ca0704001836902f624f41e1830d005e255c054810b01fa06fc3c34003802a0094013856901ae000c00f895d0a161ce41d8803706262c02001c0050072005401081c1004a009c4a98569006601e400784e5111215245e2895d022202a42e680fd0f0a1e1c3c4880106461e4c0c981870216005c4ab8003001a091200bc017000a037c15c82450d7205da019c02512aa009e01c8015004d008e444803c8037187c011801a806302640188535063e076a016c00f0065007e4aa8953124a19d4498401d85a602aa008c0110056087c0218533098e12f40b085c30c3a0074084801f02e90076021810917a5006e016801d011d000600d80008073021400040378a3e0002019c0ef000100be1f68000805b17b4000402b8c020002011c58f0001007e2cb8000803b173c00040178bde000200ac4fd000100463018000801f1754000400d88860002005c86b0001000e0e881308003000400687268003007c0058015005e000c65687d50002024a005c02f002a000c00e8023071a32b4005800f0f2216a403c87f7155500060178023002a0e3400080110fd20352008c68d000a1d3403380650c7609540a880168007004408f80028023) (ReplayFast.packedGroup 3 0x2d0002002c001802500321f44444800505921dac49d4005800a00e400a80210382007c0078003004a00643e883c70012017c0308017057e035c4aa8931000e2c640be81530d9a091400d8028800f006400180250fa222244ae8955002a254c00280390042070400f800f078e002402f8061000e004c48b8017057e01e406b84e50a922f140888011015200344ab801d021600d437881e50d022c5c2138250801b04ac0068535127a091437981531639007e001802500321f444448017000a00e400a802100f2003c06b81c1150e00ac2a48bc50022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20557 : (runProg 6 (evenMask 217) (s20557,get4 s20557 0) p20557).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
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
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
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
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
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
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [12] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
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
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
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
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h8 h16 h60 h64 h72 h78 h80 h103 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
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
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s20557 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3680,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z967,Z5599,Z967,Z967⟩,(R (R Z1657 u80 80) u128 128),Z2466⟩,⟨⟨Z176,Z4246,Z176,Z176⟩,⟨Z1135,Z6735,Z1135,Z1135⟩,Z1852,Z2628⟩,⟨⟨(R u1 Z408 1),Z5024,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1329,Z7107,Z1329,Z1329⟩,(R (R Z2078 u72 72) u103 103),(R Z2993 u124 124)⟩,⟨⟨(R u16 Z582 16),Z5313,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1450,Z7567,Z1450,Z1450⟩,(R u60 Z2254 60),Z3357⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3725,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z997,Z5658,Z997,Z997⟩,Z1753,(R u113 Z2510 113)⟩,⟨⟨(R u65 Z227 65),(R Z4592 u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1177,Z6815,Z1177,Z1177⟩,Z1869,Z2754⟩,⟨⟨(R u78 Z496 78),Z5206,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1368,Z7149,Z1368,Z1368⟩,Z2159,(R u64 (R u60 Z3053 60) 64)⟩,⟨⟨(R Z614 u80 80),Z5377,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1484 93),Z7702,(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2286,Z3503⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3825,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1024,Z5720,Z1024,Z1024⟩,(R Z1813 u103 103),(R u49 Z2528 49)⟩,⟨⟨(R u8 Z309 8),Z4931,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1202,Z6857,Z1202,Z1202⟩,Z1957,(R u127 (R u120 Z2815 120) 127)⟩,⟨⟨Z539,Z5241,Z539,Z539⟩,⟨Z1406,Z7493,Z1406,Z1406⟩,Z2187,(R u64 (R u60 Z3070 60) 64)⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z5457,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u93 Z1531 93),Z7820,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u109 Z2322 109),Z3569⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4056,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1082 93),Z5781,(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z1830,(R u49 Z2579 49)⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z4986,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨(R u120 Z1245 120),Z7084,(R u120 Z1245 120),(R u120 Z1245 120)⟩,Z2001,Z2893⟩,⟨⟨Z562,(R Z5269 u103 103),Z562,Z562⟩,⟨Z1425,Z7514,Z1425,Z1425⟩,Z2229,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨Z883,(R Z5534 u103 103),Z883,Z883⟩,(R u93 Z1591 93),(R u109 (R u78 Z2365 78) 109),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3691,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z983,Z5603,Z983,Z983⟩,(R u113 (R u65 Z1695 65) 113),(R (R Z2485 u80 80) u128 128)⟩,⟨⟨Z183,Z4404,Z183,Z183⟩,⟨Z1144,Z6742,Z1144,Z1144⟩,Z1856,(R u120 Z2661 120)⟩,⟨⟨(R u65 Z441 65),Z5036,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1336,Z7113,Z1336,Z1336⟩,(R u109 Z2116 109),Z2997⟩,⟨⟨Z593,Z5329,Z593,Z593⟩,⟨Z1460,Z7580,Z1460,Z1460⟩,(R u60 Z2261 60),Z3394⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3737,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1004,Z5688,Z1004,Z1004⟩,Z1761,(R u113 Z2514 113)⟩,⟨⟨Z247,Z4702,Z247,Z247⟩,⟨Z1181,Z6831,Z1181,Z1181⟩,(R u109 Z1905 109),(R u120 Z2764 120)⟩,⟨⟨(R u78 Z503 78),Z5216,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1382,Z7203,Z1382,Z1382⟩,Z2166,(R u64 (R u60 Z3057 60) 64)⟩,⟨⟨(R u78 Z714 78),Z5403,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u93 Z1490 93),Z7733,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R Z2293 u124 124),Z3514⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3859,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1033,(R Z5727 u103 103),Z1033,Z1033⟩,Z1818,(R u113 Z2551 113)⟩,⟨⟨Z316,Z4946,Z316,Z316⟩,⟨(R u8 Z1209 8),Z6871,(R u8 Z1209 8),(R u8 Z1209 8)⟩,Z1968,(R u120 Z2869 120)⟩,⟨⟨Z544,Z5248,Z544,Z544⟩,⟨Z1410,Z7499,Z1410,Z1410⟩,Z2199,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u16 Z783 16),Z5476,(R u16 Z783 16),(R u16 Z783 16)⟩,(R u93 Z1535 93),(R u45 Z2334 45),Z3577⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4114,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1111,Z5838,Z1111,Z1111⟩,Z1834,(R u49 Z2590 49)⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z5002,(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨(R u93 Z1281 93),Z7088,(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2032,(R u113 Z2933 113)⟩,⟨⟨Z567,Z5279,Z567,Z567⟩,⟨(R u60 Z1429 60),Z7524,(R u60 Z1429 60),(R u60 Z1429 60)⟩,Z2237,(R u64 (R u60 Z3276 60) 64)⟩,⟨⟨Z922,Z5540,Z922,Z922⟩,(R u127 (R u93 Z1595 93) 127),(R u45 Z2395 45),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3712,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z988,Z5620,Z988,Z988⟩,Z1712,(R u49 Z2494 49)⟩,⟨⟨(R Z190 u72 72),Z4514,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1154,Z6794,Z1154,Z1154⟩,Z1861,(R u49 Z2682 49)⟩,⟨⟨Z459,Z5049,Z459,Z459⟩,⟨Z1345,Z7128,Z1345,Z1345⟩,Z2145,(R u60 Z3009 60)⟩,⟨⟨Z600,Z5353,Z600,Z600⟩,⟨(R Z1464 u124 124),Z7597,(R Z1464 u124 124),(R Z1464 u124 124)⟩,Z2270,Z3430⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3767,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1013,(R Z5709 u103 103),Z1013,Z1013⟩,Z1770,(R u113 Z2518 113)⟩,⟨⟨(R u78 Z282 78),Z4923,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1190,Z6839,Z1190,Z1190⟩,Z1930,(R u120 Z2774 120)⟩,⟨⟨Z519,Z5224,Z519,Z519⟩,⟨Z1389,Z7310,Z1389,Z1389⟩,Z2176,(R u60 Z3061 60)⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z5425,(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u29 Z1502 29),Z7741,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u45 Z2306 45),Z3533⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3873,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1037,Z5736,Z1037,Z1037⟩,Z1822,(R u113 Z2555 113)⟩,⟨⟨(R Z347 u72 72),Z4968,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1228,Z6951,Z1228,Z1228⟩,Z1973,(R u120 Z2876 120)⟩,⟨⟨Z548,Z5258,Z548,Z548⟩,⟨Z1414,Z7504,Z1414,Z1414⟩,Z2214,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z5497,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,(R u29 Z1564 29),(R u109 Z2357 109),Z3591⟩⟩,⟨⟨⟨Z141,Z4208,Z141,Z141⟩,⟨Z1119,Z6115,Z1119,Z1119⟩,Z1838,(R u113 Z2604 113)⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z5006,(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨(R u93 Z1293 93),Z7092,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u8 Z2043 8),(R u60 Z2958 60)⟩,⟨⟨(R u16 Z571 16),(R Z5287 u103 103),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u60 Z1433 60),Z7539,(R u60 Z1433 60),(R u60 Z1433 60)⟩,Z2241,Z3318⟩,⟨⟨Z932,(R Z5564 u103 103),Z932,Z932⟩,(R u64 (R u16 Z1625 16) 64),(R u109 Z2412 109),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3718,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z993,Z5638,Z993,Z993⟩,Z1735,(R u113 Z2506 113)⟩,⟨⟨Z194,Z4526,Z194,Z194⟩,⟨Z1169,Z6803,Z1169,Z1169⟩,Z1865,(R u113 Z2719 113)⟩,⟨⟨(R u78 Z486 78),Z5198,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1356,Z7138,Z1356,Z1356⟩,Z2154,(R u127 Z3042 127)⟩,⟨⟨Z607,Z5367,Z607,Z607⟩,⟨(R u29 Z1473 29),Z7669,(R u29 Z1473 29),(R u29 Z1473 29)⟩,Z2277,Z3464⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3800,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1020,Z5715,Z1020,Z1020⟩,Z1789,(R u49 Z2523 49)⟩,⟨⟨(R Z296 u72 72),Z4927,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1197,Z6848,Z1197,Z1197⟩,Z1946,Z2787⟩,⟨⟨Z533,Z5230,Z533,Z533⟩,⟨Z1395,Z7340,Z1395,Z1395⟩,Z2182,(R u60 Z3066 60)⟩,⟨⟨(R u16 Z729 16),Z5436,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1527 93),Z7776,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u109 Z2314 109),Z3563⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3877,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1042,Z5756,Z1042,Z1042⟩,Z1826,Z2574⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4982,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u120 Z1236 120),Z7042,(R u120 Z1236 120),(R u120 Z1236 120)⟩,Z1984,(R u120 Z2885 120)⟩,⟨⟨Z556,Z5262,Z556,Z556⟩,⟨Z1419,Z7508,Z1419,Z1419⟩,Z2222,(R Z3209 u125 125)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5519,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u93 Z1581 93),(R u109 Z2361 109),Z3596⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4216,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1127,Z6521,Z1127,Z1127⟩,Z1847,(R u113 Z2614 113)⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(R Z5013 u103 103),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1315,Z7099,Z1315,Z1315⟩,Z2067,Z2978⟩,⟨⟨(R u16 Z576 16),Z5296,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1442,Z7543,Z1442,Z1442⟩,Z2247,Z3339⟩,⟨⟨Z941,Z5579,Z941,Z941⟩,(R Z1653 u80 80),Z2435,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3682,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z970,(R Z5600 u103 103),Z970,Z970⟩,(R (R Z1658 u80 80) u128 128),Z2472⟩,⟨⟨Z177,Z4296,Z177,Z177⟩,⟨Z1137,Z6736,Z1137,Z1137⟩,Z1853,(R u60 Z2648 60)⟩,⟨⟨(R u1 Z420 1),Z5027,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1330,Z7110,Z1330,Z1330⟩,(R u45 Z2084 45),(R Z2994 u124 124)⟩,⟨⟨(R u16 Z583 16),Z5316,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1451,Z7571,Z1451,Z1451⟩,(R u60 Z2256 60),Z3359⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3729,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z998,Z5661,Z998,Z998⟩,Z1755,(R u113 Z2511 113)⟩,⟨⟨(R u65 Z232 65),(R Z4625 u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1178,Z6821,Z1178,Z1178⟩,Z1870,(R Z2757 u56 56)⟩,⟨⟨(R u78 Z497 78),Z5208,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1369,Z7152,Z1369,Z1369⟩,Z2160,(R u60 Z3054 60)⟩,⟨⟨(R Z616 u80 80),Z5385,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1485 93),Z7709,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R Z2289 u124 124),Z3505⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1025,Z5723,Z1025,Z1025⟩,(R Z1814 u103 103),(R u49 Z2530 49)⟩,⟨⟨(R u8 Z310 8),Z4932,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1203,Z6860,Z1203,Z1203⟩,Z1960,(R u127 (R u120 Z2818 120) 127)⟩,⟨⟨Z541,Z5242,Z541,Z541⟩,⟨Z1407,Z7494,Z1407,Z1407⟩,Z2189,(R u64 (R u60 Z3071 60) 64)⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z5458,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,(R u93 (R u78 Z1532 78) 93),(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3570⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4078,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1083 93),(R Z5791 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z1831,(R u49 Z2587 49)⟩,⟨⟨(R u8 Z359 8),Z4991,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R Z1248 u72 72),Z7085,(R Z1248 u72 72),(R Z1248 u72 72)⟩,Z2002,(R u113 Z2921 113)⟩,⟨⟨Z563,Z5270,Z563,Z563⟩,⟨(R u60 Z1426 60),Z7516,(R u60 Z1426 60),(R u60 Z1426 60)⟩,Z2231,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨Z894,Z5535,Z894,Z894⟩,(R u127 (R u93 Z1592 93) 127),(R u45 Z2383 45),Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z984,Z5606,Z984,Z984⟩,(R u113 (R u65 Z1701 65) 113),(R (R Z2486 u80 80) u128 128)⟩,⟨⟨Z187,Z4426,Z187,Z187⟩,⟨Z1145,Z6743,Z1145,Z1145⟩,Z1858,(R u120 Z2667 120)⟩,⟨⟨(R u65 Z446 65),Z5037,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1337,Z7115,Z1337,Z1337⟩,(R u109 Z2122 109),(R Z2998 u124 124)⟩,⟨⟨Z594,Z5334,Z594,Z594⟩,⟨(R Z1461 u124 124),Z7582,(R Z1461 u124 124),(R Z1461 u124 124)⟩,(R u60 Z2262 60),Z3413⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1005,Z5693,Z1005,Z1005⟩,Z1762,(R u113 Z2515 113)⟩,⟨⟨(R u8 Z250 8),Z4704,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1182,Z6832,Z1182,Z1182⟩,(R u109 Z1906 109),(R u120 Z2771 120)⟩,⟨⟨(R u78 Z504 78),Z5217,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1383,Z7207,Z1383,Z1383⟩,Z2170,(R u64 (R u60 Z3058 60) 64)⟩,⟨⟨(R u78 Z715 78),Z5406,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u93 Z1493 93),Z7734,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R Z2294 u124 124),Z3528⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3861,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1034,(R Z5730 u103 103),Z1034,Z1034⟩,Z1819,(R u113 Z2552 113)⟩,⟨⟨Z320,Z4947,Z320,Z320⟩,⟨(R u8 Z1213 8),Z6887,(R u8 Z1213 8),(R u8 Z1213 8)⟩,Z1969,(R u120 Z2870 120)⟩,⟨⟨Z545,Z5252,Z545,Z545⟩,⟨Z1411,Z7501,Z1411,Z1411⟩,Z2209,Z3158⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R Z5483 u103 103),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,(R u93 (R u78 Z1536 78) 93),(R u45 Z2335 45),Z3578⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4192,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1116,Z5845,Z1116,Z1116⟩,Z1835,(R u49 Z2591 49)⟩,⟨⟨(R u8 Z363 8),Z5003,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u93 Z1286 93),Z7089,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u8 Z2034 8),(R u113 Z2934 113)⟩,⟨⟨Z568,Z5280,Z568,Z568⟩,⟨Z1430,Z7531,Z1430,Z1430⟩,Z2238,(R u64 (R u60 Z3277 60) 64)⟩,⟨⟨Z923,Z5546,Z923,Z923⟩,Z1606,(R u45 Z2397 45),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3713,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z989,(R Z5627 u103 103),Z989,Z989⟩,Z1723,(R u49 Z2497 49)⟩,⟨⟨Z191,Z4516,Z191,Z191⟩,⟨Z1155,Z6795,Z1155,Z1155⟩,Z1862,(R u113 Z2708 113)⟩,⟨⟨(R Z480 u14 14),Z5194,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1349,Z7130,Z1349,Z1349⟩,Z2150,(R Z3025 u63 63)⟩,⟨⟨Z601,(R Z5355 u103 103),Z601,Z601⟩,⟨(R Z1465 u124 124),Z7614,(R Z1465 u124 124),(R Z1465 u124 124)⟩,Z2272,Z3434⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3793,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1015,Z5710,Z1015,Z1015⟩,Z1786,(R u113 Z2519 113)⟩,⟨⟨(R u78 Z290 78),Z4924,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1193,Z6840,Z1193,Z1193⟩,Z1936,(R u120 Z2775 120)⟩,⟨⟨Z522,Z5225,Z522,Z522⟩,⟨Z1390,Z7311,Z1390,Z1390⟩,Z2177,(R u64 (R u60 Z3063 60) 64)⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),Z5426,(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u29 Z1505 29),Z7742,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u45 Z2308 45),Z3534⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3874,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1038,Z5738,Z1038,Z1038⟩,Z1823,(R u113 Z2556 113)⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4969,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1229,Z6974,Z1229,Z1229⟩,Z1975,(R u120 Z2878 120)⟩,⟨⟨Z550,Z5259,Z550,Z550⟩,⟨Z1415,Z7505,Z1415,Z1415⟩,Z2218,(R (R Z3206 u125 125) u128 128)⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z5501,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,(R u29 Z1565 29),(R u109 Z2358 109),Z3593⟩⟩,⟨⟨⟨(R u8 Z146 8),Z4210,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1121,Z6369,Z1121,Z1121⟩,Z1843,(R u113 Z2605 113)⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z5007,(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1304,Z7093,Z1304,Z1304⟩,(R u8 Z2045 8),(R u60 Z2959 60)⟩,⟨⟨(R u16 Z572 16),(R Z5290 u103 103),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨Z1434,Z7540,Z1434,Z1434⟩,Z2242,Z3319⟩,⟨⟨Z933,Z5567,Z933,Z933⟩,(R u64 (R u16 Z1626 16) 64),(R u127 (R u109 Z2420 109) 127),Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3719,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z994,Z5645,Z994,Z994⟩,Z1736,(R u113 Z2507 113)⟩,⟨⟨(R u1 Z195 1),Z4534,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1170,Z6806,Z1170,Z1170⟩,Z1866,(R u113 Z2720 113)⟩,⟨⟨Z488,(R Z5200 u103 103),Z488,Z488⟩,⟨Z1357,Z7139,Z1357,Z1357⟩,Z2156,(R u127 Z3043 127)⟩,⟨⟨Z611,Z5368,Z611,Z611⟩,⟨(R u29 Z1477 29),Z7670,(R u29 Z1477 29),(R u29 Z1477 29)⟩,Z2279,Z3465⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3816,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1021,(R Z5717 u103 103),Z1021,Z1021⟩,Z1791,(R u49 Z2524 49)⟩,⟨⟨Z300,Z4928,Z300,Z300⟩,⟨Z1198,Z6849,Z1198,Z1198⟩,Z1948,(R (R Z2808 u56 56) u63 63)⟩,⟨⟨Z534,Z5233,Z534,Z534⟩,⟨Z1396,Z7350,Z1396,Z1396⟩,Z2183,(R u60 Z3067 60)⟩,⟨⟨Z750,Z5438,Z750,Z750⟩,⟨(R u93 Z1528 93),Z7797,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u109 Z2315 109),Z3564⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3879,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1044 29),(R Z5762 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z1827,(R u49 Z2576 49)⟩,⟨⟨(R Z352 u103 103),(R Z4983 u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1238,Z7054,Z1238,Z1238⟩,Z1989,(R (R u120 Z2887 120) u128 128)⟩,⟨⟨Z557,Z5263,Z557,Z557⟩,⟨(R u60 Z1420 60),Z7509,(R u60 Z1420 60),(R u60 Z1420 60)⟩,Z2223,(R u127 Z3254 127)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5527,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u93 Z1582 93),(R u109 (R u78 Z2362 78) 109),Z3613⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z4222 u103 103),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1131,Z6719,Z1131,Z1131⟩,Z1848,(R u113 Z2615 113)⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z5014,(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1316,Z7100,Z1316,Z1316⟩,(R u120 Z2068 120),Z2979⟩,⟨⟨(R u16 Z577 16),Z5298,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1444,Z7544,Z1444,Z1444⟩,(R u60 Z2248 60),Z3351⟩,⟨⟨Z959,Z5587,Z959,Z959⟩,(R Z1654 u128 128),(R u16 Z2453 16),Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3683,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z979,Z5601,Z979,Z979⟩,(R u49 (R u1 Z1669 1) 49),(R Z2483 u80 80)⟩,⟨⟨Z181,Z4352,Z181,Z181⟩,⟨Z1142,Z6738,Z1142,Z1142⟩,Z1854,(R Z2651 u56 56)⟩,⟨⟨(R u65 Z434 65),(R Z5030 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1331,Z7111,Z1331,Z1331⟩,(R u109 Z2110 109),(R Z2995 u124 124)⟩,⟨⟨Z585,Z5321,Z585,Z585⟩,⟨Z1453,Z7572,Z1453,Z1453⟩,(R u60 Z2258 60),Z3392⟩⟩,⟨⟨⟨Z35,Z3733,Z35,Z35⟩,⟨Z999,(R Z5664 u103 103),Z999,Z999⟩,Z1759,(R u113 Z2512 113)⟩,⟨⟨(R u65 Z233 65),(R Z4644 u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1179,Z6823,Z1179,Z1179⟩,Z1871,(R u120 Z2762 120)⟩,⟨⟨(R u78 Z498 78),Z5211,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1380,Z7154,Z1380,Z1380⟩,Z2162,(R u60 Z3055 60)⟩,⟨⟨(R Z617 u80 80),(R Z5391 u103 103),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1486 93),Z7715,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R Z2291 u124 124),Z3506⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1031,(R Z5725 u103 103),Z1031,Z1031⟩,Z1815,(R u113 Z2549 113)⟩,⟨⟨Z314,Z4935,Z314,Z314⟩,⟨(R u8 Z1204 8),Z6863,(R u8 Z1204 8),(R u8 Z1204 8)⟩,Z1961,(R u127 (R u120 Z2822 120) 127)⟩,⟨⟨Z542,Z5245,Z542,Z542⟩,⟨Z1408,Z7495,Z1408,Z1408⟩,Z2197,(R u60 Z3072 60)⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z5459,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,(R u93 Z1533 93),Z2329,Z3572⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4100,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1091,Z5802,Z1091,Z1091⟩,Z1832,(R u49 Z2588 49)⟩,⟨⟨(R u8 Z360 8),Z4992,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1254,Z7086,Z1254,Z1254⟩,Z2030,(R u113 Z2927 113)⟩,⟨⟨Z565,Z5272,Z565,Z565⟩,⟨Z1427,Z7519,Z1427,Z1427⟩,Z2232,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨Z920,Z5536,Z920,Z920⟩,(R u93 Z1593 93),(R u45 Z2384 45),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z985,(R Z5609 u103 103),Z985,Z985⟩,(R u113 (R u65 Z1704 65) 113),(R (R Z2487 u80 80) u128 128)⟩,⟨⟨(R Z188 u72 72),Z4452,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1146,Z6745,Z1146,Z1146⟩,Z1859,(R u120 Z2673 120)⟩,⟨⟨(R u65 Z447 65),Z5042,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1341,Z7116,Z1341,Z1341⟩,Z2133,Z2999⟩,⟨⟨Z595,Z5335,Z595,Z595⟩,⟨(R Z1462 u124 124),Z7585,(R Z1462 u124 124),(R Z1462 u124 124)⟩,Z2264,Z3422⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1006,Z5700,Z1006,Z1006⟩,Z1763,(R u113 Z2516 113)⟩,⟨⟨(R u8 Z263 8),Z4921,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1184,Z6833,Z1184,Z1184⟩,(R Z1920 u103 103),(R u120 Z2772 120)⟩,⟨⟨Z509,Z5220,Z509,Z509⟩,⟨Z1384,Z7307,Z1384,Z1384⟩,Z2174,(R u64 (R u60 Z3059 60) 64)⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z5410,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z7735,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,(R u45 Z2298 45),Z3530⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3866,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1035,Z5732,Z1035,Z1035⟩,Z1820,(R u113 Z2553 113)⟩,⟨⟨Z340,Z4955,Z340,Z340⟩,⟨(R u8 Z1215 8),Z6918,(R u8 Z1215 8),(R u8 Z1215 8)⟩,Z1971,(R u120 Z2872 120)⟩,⟨⟨Z546,Z5253,Z546,Z546⟩,⟨Z1412,Z7502,Z1412,Z1412⟩,Z2210,(R u64 Z3169 64)⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z5489,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,(R u29 Z1554 29),(R u45 Z2337 45),Z3581⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4198,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1117,Z5855,Z1117,Z1117⟩,Z1836,(R u113 Z2602 113)⟩,⟨⟨(R u16 (R u8 Z364 8) 16),(R Z5004 u103 103),(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨(R u93 Z1287 93),Z7090,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u8 Z2037 8),(R Z2942 u125 125)⟩,⟨⟨Z569,Z5283,Z569,Z569⟩,⟨(R u60 Z1431 60),Z7532,(R u60 Z1431 60),(R u60 Z1431 60)⟩,Z2239,(R u64 (R u60 Z3283 60) 64)⟩,⟨⟨Z930,Z5554,Z930,Z930⟩,(R u16 Z1623 16),(R u109 Z2409 109),Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3715,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z991,Z5632,Z991,Z991⟩,Z1733,(R u49 Z2499 49)⟩,⟨⟨(R Z192 u72 72),Z4518,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1158,Z6798,Z1158,Z1158⟩,Z1863,(R u113 Z2713 113)⟩,⟨⟨(R Z481 u14 14),Z5196,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1353,Z7131,Z1353,Z1353⟩,Z2151,(R u127 Z3037 127)⟩,⟨⟨Z605,Z5358,Z605,Z605⟩,⟨(R u29 Z1469 29),Z7620,(R u29 Z1469 29),(R u29 Z1469 29)⟩,Z2273,Z3462⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3794,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1017,Z5711,Z1017,Z1017⟩,Z1787,(R u113 Z2521 113)⟩,⟨⟨(R u78 Z291 78),Z4925,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1195,Z6841,Z1195,Z1195⟩,Z1937,(R u120 Z2776 120)⟩,⟨⟨Z528,(R Z5227 u103 103),Z528,Z528⟩,⟨Z1393,Z7312,Z1393,Z1393⟩,Z2178,(R u64 (R u60 Z3064 60) 64)⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z5432,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u29 Z1507 29),Z7748,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u45 Z2312 45),Z3538⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3875,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1039,Z5741,Z1039,Z1039⟩,Z1824,(R u113 Z2557 113)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4971 u103 103),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u120 Z1231 120),Z7028,(R u120 Z1231 120),(R u120 Z1231 120)⟩,Z1976,(R u120 Z2879 120)⟩,⟨⟨Z551,(R Z5260 u103 103),Z551,Z551⟩,⟨Z1416,Z7506,Z1416,Z1416⟩,Z2219,(R (R Z3207 u125 125) u128 128)⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z5510,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,(R u29 Z1567 29),(R u109 (R u78 Z2359 78) 109),Z3594⟩⟩,⟨⟨⟨(R u8 Z147 8),Z4212,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨Z1122,Z6371,Z1122,Z1122⟩,Z1844,(R u113 Z2612 113)⟩,⟨⟨(R u8 Z369 8),Z5010,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1307,Z7095,Z1307,Z1307⟩,(R u8 Z2048 8),(R u60 Z2962 60)⟩,⟨⟨Z573,Z5292,Z573,Z573⟩,⟨Z1440,Z7541,Z1440,Z1440⟩,Z2243,Z3333⟩,⟨⟨Z934,Z5572,Z934,Z934⟩,Z1637,(R u109 Z2421 109),Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3721,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z995,Z5653,Z995,Z995⟩,Z1749,(R u113 Z2508 113)⟩,⟨⟨(R u65 Z221 65),Z4536,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1172,Z6807,Z1172,Z1172⟩,Z1867,(R Z2731 u125 125)⟩,⟨⟨(R u78 Z491 78),Z5202,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1359,Z7142,Z1359,Z1359⟩,Z2157,(R u127 Z3044 127)⟩,⟨⟨(R Z612 u80 80),Z5371,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1480 29),Z7675,(R u29 Z1480 29),(R u29 Z1480 29)⟩,Z2281,Z3498⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1022,Z5718,Z1022,Z1022⟩,Z1800,(R u49 Z2525 49)⟩,⟨⟨(R u8 Z302 8),(R Z4929 u103 103),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1199,Z6850,Z1199,Z1199⟩,Z1951,(R (R Z2809 u56 56) u63 63)⟩,⟨⟨Z536,Z5236,Z536,Z536⟩,⟨Z1401,Z7489,Z1401,Z1401⟩,Z2184,(R u60 Z3068 60)⟩,⟨⟨Z767,Z5449,Z767,Z767⟩,⟨(R u93 (R u78 Z1529 78) 93),Z7800,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,(R u109 Z2318 109),Z3566⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3881,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1070 93),Z5769,(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z1828,(R u49 Z2577 49)⟩,⟨⟨(R u8 Z354 8),Z4984,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u120 Z1240 120),Z7082,(R u120 Z1240 120),(R u120 Z1240 120)⟩,Z1996,(R (R u120 Z2888 120) u128 128)⟩,⟨⟨Z560,Z5266,Z560,Z560⟩,⟨(R u60 Z1422 60),Z7510,(R u60 Z1422 60),(R u60 Z1422 60)⟩,Z2224,(R u127 Z3255 127)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5532,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u127 (R u93 Z1583 93) 127),(R u109 Z2363 109),Z3620⟩⟩,⟨⟨⟨Z165,(R Z4224 u103 103),Z165,Z165⟩,⟨Z1132,Z6723,Z1132,Z1132⟩,Z1849,(R u113 Z2616 113)⟩,⟨⟨(R u8 Z376 8),Z5015,(R u8 Z376 8),(R u8 Z376 8)⟩,⟨Z1323,Z7101,Z1323,Z1323⟩,(R u120 Z2070 120),Z2989⟩,⟨⟨Z579,Z5301,Z579,Z579⟩,⟨Z1445,Z7549,Z1445,Z1445⟩,(R u60 Z2250 60),Z3352⟩,⟨⟨Z960,Z5593,Z960,Z960⟩,(R (R Z1655 u80 80) u128 128),(R u64 (R u16 Z2454 16) 64),Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3684,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z980,Z5602,Z980,Z980⟩,(R u49 (R u1 Z1675 1) 49),(R (R Z2484 u80 80) u128 128)⟩,⟨⟨Z182,(R Z4390 u103 103),Z182,Z182⟩,⟨Z1143,Z6741,Z1143,Z1143⟩,Z1855,(R u120 Z2660 120)⟩,⟨⟨(R u65 Z440 65),(R Z5031 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1333,Z7112,Z1333,Z1333⟩,(R u109 Z2115 109),(R Z2996 u124 124)⟩,⟨⟨Z589,Z5322,Z589,Z589⟩,⟨Z1456,Z7575,Z1456,Z1456⟩,(R u60 Z2259 60),Z3393⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3735,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1003,Z5675,Z1003,Z1003⟩,Z1760,(R u113 Z2513 113)⟩,⟨⟨(R Z244 u77 77),Z4656,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1180,Z6826,Z1180,Z1180⟩,(R u45 Z1873 45),(R u120 Z2763 120)⟩,⟨⟨(R u78 Z502 78),Z5212,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1381,Z7155,Z1381,Z1381⟩,Z2164,(R u60 Z3056 60)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5398,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1489 93),Z7720,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R Z2292 u124 124),Z3512⟩⟩,⟨⟨⟨Z88,Z3856,Z88,Z88⟩,⟨Z1032,(R Z5726 u103 103),Z1032,Z1032⟩,(R Z1817 u103 103),(R u113 Z2550 113)⟩,⟨⟨Z315,Z4942,Z315,Z315⟩,⟨(R u8 Z1207 8),Z6866,(R u8 Z1207 8),(R u8 Z1207 8)⟩,Z1963,(R u120 Z2867 120)⟩,⟨⟨Z543,Z5247,Z543,Z543⟩,⟨Z1409,Z7498,Z1409,Z1409⟩,Z2198,(R u60 Z3076 60)⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z5468,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,(R u93 (R u78 Z1534 78) 93),(R u45 Z2331 45),Z3575⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4104,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1096,(R Z5823 u103 103),Z1096,Z1096⟩,Z1833,(R u49 Z2589 49)⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z4997,(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨(R u29 Z1255 29),Z7087,(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2031,(R u113 Z2928 113)⟩,⟨⟨(R u16 Z566 16),Z5275,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u60 Z1428 60),Z7523,(R u60 Z1428 60),(R u60 Z1428 60)⟩,Z2235,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z921,Z5537,Z921,Z921⟩,(R u127 (R u93 Z1594 93) 127),(R u45 Z2393 45),Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3710,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z986,Z5612,Z986,Z986⟩,(R u113 (R u65 Z1705 65) 113),(R u49 Z2490 49)⟩,⟨⟨(R Z189 u72 72),Z4496,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1148,Z6793,Z1148,Z1148⟩,Z1860,(R Z2678 u124 124)⟩,⟨⟨(R Z455 u77 77),Z5045,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1343,Z7125,Z1343,Z1343⟩,Z2136,(R u60 Z3002 60)⟩,⟨⟨Z599,Z5347,Z599,Z599⟩,⟨(R Z1463 u124 124),Z7586,(R Z1463 u124 124),(R Z1463 u124 124)⟩,Z2269,Z3427⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3765,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1009,Z5708,Z1009,Z1009⟩,Z1765,(R u113 Z2517 113)⟩,⟨⟨(R u78 Z281 78),Z4922,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1186,Z6836,Z1186,Z1186⟩,Z1924,(R u120 Z2773 120)⟩,⟨⟨Z512,Z5222,Z512,Z512⟩,⟨Z1385,Z7308,Z1385,Z1385⟩,Z2175,(R u60 Z3060 60)⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),Z5420,(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u29 Z1501 29),Z7738,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u45 Z2299 45),Z3531⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3868,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1036,Z5733,Z1036,Z1036⟩,Z1821,(R u113 Z2554 113)⟩,⟨⟨Z343,Z4961,Z343,Z343⟩,⟨(R u8 Z1218 8),Z6947,(R u8 Z1218 8),(R u8 Z1218 8)⟩,Z1972,(R u120 Z2873 120)⟩,⟨⟨Z547,Z5256,Z547,Z547⟩,⟨Z1413,Z7503,Z1413,Z1413⟩,Z2212,Z3183⟩,⟨⟨(R u16 Z787 16),Z5494,(R u16 Z787 16),(R u16 Z787 16)⟩,(R u29 Z1555 29),(R u109 Z2356 109),Z3589⟩⟩,⟨⟨⟨Z139,Z4200,Z139,Z139⟩,⟨Z1118,Z6113,Z1118,Z1118⟩,Z1837,(R u113 Z2603 113)⟩,⟨⟨(R u8 Z365 8),Z5005,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u93 Z1292 93),Z7091,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u8 Z2039 8),Z2946⟩,⟨⟨(R u16 Z570 16),(R Z5286 u103 103),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u60 Z1432 60),Z7533,(R u60 Z1432 60),(R u60 Z1432 60)⟩,Z2240,Z3317⟩,⟨⟨Z931,(R Z5561 u103 103),Z931,Z931⟩,(R u64 Z1624 64),(R u127 (R u109 Z2411 109) 127),Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3716,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z992,Z5633,Z992,Z992⟩,Z1734,(R u49 Z2505 49)⟩,⟨⟨(R Z193 u72 72),(R Z4524 u103 103),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1167,Z6800,Z1167,Z1167⟩,Z1864,(R u113 Z2714 113)⟩,⟨⟨Z483,Z5197,Z483,Z483⟩,⟨Z1354,Z7134,Z1354,Z1354⟩,Z2152,(R u127 Z3038 127)⟩,⟨⟨Z606,Z5363,Z606,Z606⟩,⟨(R u29 Z1470 29),Z7640,(R u29 Z1470 29),(R u29 Z1470 29)⟩,Z2275,Z3463⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3799,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1018,Z5712,Z1018,Z1018⟩,Z1788,Z2522⟩,⟨⟨(R u78 Z293 78),Z4926,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1196,Z6842,Z1196,Z1196⟩,Z1943,Z2785⟩,⟨⟨Z531,Z5229,Z531,Z531⟩,⟨Z1394,Z7314,Z1394,Z1394⟩,Z2179,(R u64 (R u60 Z3065 60) 64)⟩,⟨⟨Z724,Z5434,Z724,Z724⟩,⟨(R u29 Z1509 29),Z7770,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u109 Z2313 109),Z3540⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3876,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1040,Z5745,Z1040,Z1040⟩,Z1825,(R u113 Z2558 113)⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4974,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u120 Z1234 120),Z7039,(R u120 Z1234 120),(R u120 Z1234 120)⟩,Z1983,(R u120 Z2882 120)⟩,⟨⟨Z555,Z5261,Z555,Z555⟩,⟨(R u60 Z1417 60),Z7507,(R u60 Z1417 60),(R u60 Z1417 60)⟩,Z2221,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5516,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u93 Z1580 93),(R u109 Z2360 109),Z3595⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4214,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1124,Z6389,Z1124,Z1124⟩,Z1846,(R u113 Z2613 113)⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z5012,(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1309,Z7096,Z1309,Z1309⟩,(R Z2051 u56 56),Z2965⟩,⟨⟨Z574,Z5293,Z574,Z574⟩,⟨Z1441,Z7542,Z1441,Z1441⟩,(R u60 Z2245 60),Z3335⟩,⟨⟨Z936,Z5575,Z936,Z936⟩,Z1643,(R u127 (R u109 Z2424 109) 127),Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3722,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z996,(R Z5655 u103 103),Z996,Z996⟩,Z1752,(R u113 Z2509 113)⟩,⟨⟨(R u65 Z226 65),Z4546,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1175,Z6812,Z1175,Z1175⟩,Z1868,Z2734⟩,⟨⟨(R u78 Z492 78),Z5203,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1360,Z7147,Z1360,Z1360⟩,Z2158,(R Z3049 u124 124)⟩,⟨⟨(R Z613 u80 80),Z5376,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1483 29),Z7694,(R u29 Z1483 29),(R u29 Z1483 29)⟩,Z2283,Z3500⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3824,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,Z5719,Z1023,Z1023⟩,(R Z1812 u103 103),(R u49 Z2527 49)⟩,⟨⟨(R u8 Z308 8),Z4930,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1201,Z6856,Z1201,Z1201⟩,Z1954,(R Z2810 u56 56)⟩,⟨⟨Z537,Z5237,Z537,Z537⟩,⟨Z1402,Z7490,Z1402,Z1402⟩,Z2185,(R u64 (R u60 Z3069 60) 64)⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z5454,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u93 Z1530 93),Z7805,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u109 Z2319 109),Z3568⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4054,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1076 93),Z5774,(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z1829,(R u49 Z2578 49)⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z4985,(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨(R u120 Z1242 120),Z7083,(R u120 Z1242 120),(R u120 Z1242 120)⟩,Z1999,(R (R u120 Z2892 120) u128 128)⟩,⟨⟨Z561,Z5268,Z561,Z561⟩,⟨(R u60 Z1423 60),Z7513,(R u60 Z1423 60),(R u60 Z1423 60)⟩,Z2225,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5533,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u93 Z1590 93),(R u109 (R u78 Z2364 78) 109),Z3632⟩⟩,⟨⟨⟨Z175,Z4236,Z175,Z175⟩,⟨Z1133,Z6734,Z1133,Z1133⟩,Z1850,(R u113 Z2617 113)⟩,⟨⟨Z406,Z5016,Z406,Z406⟩,⟨Z1328,Z7104,Z1328,Z1328⟩,(R u120 Z2073 120),Z2990⟩,⟨⟨Z580,Z5305,Z580,Z580⟩,⟨Z1447,Z7554,Z1447,Z1447⟩,(R u60 Z2252 60),Z3355⟩,⟨⟨Z962,Z5598,Z962,Z962⟩,(R (R Z1656 u80 80) u128 128),(R u64 (R u16 Z2455 16) 64),Z3679⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20557 ok20557)
