import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1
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
private def s28647 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309923) (lf 57349) (lf 57349)) (node (lf 86441664369572614550798350) (lf 7896161305839299887120) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12953575583) (lf 1144031966518755400) (lf 12953575583) (lf 12953575583)) (node (lf 7852597349) (lf 1062930883167911956) (lf 7852597349) (lf 7852597349))) (node (node (lf 13490135185) (lf 900809545872900120) (lf 13490135185) (lf 13490135185)) (node (lf 1908921) (lf 1144026465739309080) (lf 1908921) (lf 1908921)) (node (lf 128107132035269) (lf 138004279394336) (lf 128107132035269) (lf 128107132035269)) (node (lf 1957999) (lf 9003056025554968707094) (lf 1957999) (lf 1957999))) (node (node (lf 18143082831885) (lf 139649655005230) (lf 18143082831885) (lf 18143082831885)) (node (lf 26941189365777) (lf 6641611579735509680158) (lf 26941189365777) (lf 26941189365777)) (node (lf 14027399313) (lf 1130517868967493702) (lf 14027399313) (lf 14027399313)) (node (lf 16577798329) (lf 7674674287159932289060) (lf 16577798329) (lf 16577798329))) (node (node (lf 30238650327059) (lf 864776900026007568) (lf 30238650327059) (lf 30238650327059)) (node (lf 1515577) (lf 1008906383766503470) (lf 1515577) (lf 1515577)) (node (lf 2056413) (lf 8781532961585907662860) (lf 2056413) (lf 2056413)) (node (lf 3326245) (lf 8560172056890246201400) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1597579) (lf 3342711) (lf 1597579) (lf 1597579)) (node (lf 319523) (lf 1008892088638734360) (lf 319523) (lf 319523)) (node (lf 581699) (lf 1044920335097200652) (lf 581699) (lf 581699)) (node (lf 15369543845) (lf 8560081965106489327636) (lf 15369543845) (lf 15369543845))) (node (node (lf 15944059559941) (lf 900809546141335580) (lf 15944059559941) (lf 15944059559941)) (node (lf 59926672416781) (lf 864785696924467228) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344827939109294114947140) (lf 1062939682415673380) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449944145) (lf 828759092217905184) (lf 7449944145) (lf 7449944145))) (node (node (lf 11879456911) (lf 112163071557699) (lf 11879456911) (lf 11879456911)) (node (lf 3691421747) (lf 918839887703670814) (lf 3691421747) (lf 3691421747)) (node (lf 7852433477) (lf 1130534363923857512) (lf 7852433477) (lf 7852433477)) (node (lf 1148555360443678910) (lf 8707800041680603316260) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 118208171532423) (lf 1144001176434622480) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288703129) (lf 139653010538542) (lf 106115288703129) (lf 106115288703129)) (node (lf 761933) (lf 828740400520101902) (lf 761933) (lf 761933)) (node (lf 3178801) (lf 8707908146763358076998) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074117765) (lf 878285499884830736) (lf 11074117765) (lf 11074117765)) (node (lf 15369412773) (lf 7895981166252251250712) (lf 15369412773) (lf 15369412773)) (node (lf 125907840311429) (lf 1130534357884059662) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911047) (lf 891795194289324054) (lf 16040911047) (lf 16040911047))) (node (node (lf 112711552868493) (lf 105564056305694) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709976289488486564) (lf 7527082315773431414812) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8117504253868195217548) (lf 882802294390292528) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7986913395) (lf 1071964470836232224) (lf 7986913395) (lf 7986913395))) (node (node (lf 1220629) (lf 918844288233209928) (lf 1220629) (lf 1220629)) (node (lf 101716973740181) (lf 1144031963700183070) (lf 101716973740181) (lf 101716973740181)) (node (lf 7986667591) (lf 7674521151578461880332) (lf 7986667591) (lf 7986667591)) (node (lf 3244301) (lf 8560181054193896308774) (lf 3244301) (lf 3244301))) (node (node (lf 3825410069) (lf 7822203192758487072784) (lf 3825410069) (lf 3825410069)) (node (lf 2056381) (lf 954868686333313078) (lf 2056381) (lf 2056381)) (node (lf 17114587351) (lf 7674593210272011567118) (lf 17114587351) (lf 17114587351)) (lf 3473723))) (node (node (node (lf 10134610055) (lf 918813493921341456) (lf 10134610055) (lf 10134610055)) (node (lf 8486322024707295297670) (lf 7527091320773662916632) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1646665) (lf 1130512368188047382) (lf 1646665) (lf 1646665)) (node (lf 16040943787) (lf 7305703369191469744150) (lf 16040943787) (lf 16040943787))) (node (node (lf 9961448981879765196806) (lf 900827139401121836) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 91277957880799342247591950) (lf 1008916278163341340) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 16040648847) (lf 1130511270958104632) (lf 16040648847) (lf 16040648847)) (node (lf 2023543) (lf 6789149506826970382372) (lf 2023543) (lf 2023543))) (node (node (lf 117108525703317) (lf 5829855753602429288464) (lf 117108525703317) (lf 117108525703317)) (node (lf 65424633159703) (lf 7527172396562072010796) (lf 65424633159703) (lf 65424633159703)) (node (lf 5839167561) (lf 8707610877302113878028) (lf 5839167561) (lf 5839167561)) (node (lf 3440925) (lf 8560181059691454447664) (lf 3440925) (lf 3440925))) (node (node (lf 18143888187405) (lf 1008906381753237520) (lf 18143888187405) (lf 18143888187405)) (node (lf 4094009373) (lf 123158725656648) (lf 4094009373) (lf 4094009373)) (node (lf 1925349) (lf 8560181040999756775438) (lf 1925349) (lf 1925349)) (lf 3391821)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260777) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 855771350710796430) (lf 1144031962760658960) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 17114325175) (lf 139653010784332) (lf 17114325175) (lf 17114325175)) (node (lf 7315693605) (lf 6125057704176870785044) (lf 7315693605) (lf 7315693605))) (node (node (lf 1138699) (lf 954846689523949592) (lf 1138699) (lf 1138699)) (node (lf 3154468875) (lf 1144031963297529880) (lf 3154468875) (lf 3154468875)) (node (lf 1044949476249747652) (lf 135250333057056) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 140203773485231) (lf 828752495148040224) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 44532435656719) (lf 963869282075697204) (lf 44532435656719) (lf 44532435656719)) (node (lf 1369121227842879504) (lf 7895990176750040891422) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 123709085524113) (lf 1130533262130511942) (lf 123709085524113) (lf 123709085524113)) (node (lf 16510779576) (lf 9076626836764408348708) (lf 16510779576) (lf 16510779576))) (node (node (lf 84023517546404981246148614) (lf 7895909104260166680592) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 171527639580696) (lf 954868685796442158) (lf 171527639580696) (lf 171527639580696)) (node (lf 2056415) (lf 8560226075896518934540) (lf 2056415) (lf 2056415)) (node (lf 3260711) (lf 9076861034940148318264) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1089541) (lf 3375485) (lf 1089541) (lf 1089541)) (node (lf 1466531) (lf 6715326495137909162008) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 698140415144149006) (lf 1630403) (lf 1630403)) (node (lf 7986815079) (lf 7674674278363839266836) (lf 7986815079) (lf 7986815079))) (node (node (lf 42334217805837) (lf 918841536836894748) (lf 42334217805837) (lf 42334217805837)) (node (lf 90673421238059478307651596) (lf 7895981168451274506268) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912724082829) (lf 882796796832153638) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449747505) (lf 1044931877552914464) (lf 7449747505) (lf 7449747505))) (node (node (lf 114910844559501) (lf 116561320345684) (lf 114910844559501) (lf 114910844559501)) (node (lf 12282388627) (lf 139650862923806) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726246480931749908) (lf 1099008061853302892) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3162371) (lf 8707908128071660404772) (lf 3162371) (lf 3162371))) (node (node (lf 7896026205551489900690) (lf 864785696119160848) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12953526425) (lf 954868686199095348) (lf 12953526425) (lf 12953526425)) (node (lf 15101305037) (lf 1071934784021987342) (lf 15101305037) (lf 15101305037)) (node (lf 3424565) (lf 8707908152260916215888) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221798021) (lf 878288798419763216) (lf 13221798021) (lf 13221798021)) (node (lf 1368103) (lf 864786796167675928) (lf 1368103) (lf 1368103)) (node (lf 8412670170696942895236) (lf 1130500273425743892) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15503777959) (lf 1098960780235374614) (lf 15503777959) (lf 15503777959))) (node (node (lf 6346382602072256233604) (lf 900806791725080606) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709976289488437388) (lf 7527091322972686172188) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898083468) (lf 936845489918836784) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577880243) (lf 1062958370958917664) (lf 16577880243) (lf 16577880243))) (node (node (lf 46731190542357) (lf 954875276826345539) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857885867424759972) (lf 7822203208151649861676) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038389123694614) (lf 882782497342226444) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3375377) (lf 7305739412282139934768) (lf 3375377) (lf 3375377))) (node (node (lf 101715094462613) (lf 6715425569931664982032) (lf 101715094462613) (lf 101715094462613)) (node (lf 2056383) (lf 7822320307239519846454) (lf 2056383) (lf 2056383)) (node (lf 17114587295) (lf 7305703364793423233038) (lf 17114587295) (lf 17114587295)) (lf 3178821))) (node (node (node (lf 13355901063) (lf 123158389719056) (lf 13355901063) (lf 13355901063)) (node (lf 1450151) (lf 900825488791502872) (lf 1450151) (lf 1450151)) (node (lf 5436416071) (lf 90170355646496) (lf 5436416071) (lf 5436416071)) (node (lf 893005) (lf 8781442895090918227990) (lf 893005) (lf 893005))) (node (node (lf 9731956871) (lf 963877534184423468) (lf 9731956871) (lf 9731956871)) (node (lf 131403519221931) (lf 7896161312436369653788) (lf 131403519221931) (lf 131403519221931)) (node (lf 1071971074081079438) (lf 1130531062167699512) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16577880279) (lf 8560036937906308562980) (lf 16577880279) (lf 16577880279))) (node (node (lf 117110136348821) (lf 6715299469142098378768) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802102669491) (lf 1144024268058198060) (lf 135802102669491) (lf 135802102669491)) (node (lf 189121772027928) (lf 8560081960708442816524) (lf 189121772027928) (lf 189121772027928)) (node (lf 3359007) (lf 9076689893756261417008) (lf 3359007) (lf 3359007))) (node (node (lf 85837127663780156267462668) (lf 954868683783176208) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559213) (lf 123158994092108) (lf 12953559213) (lf 12953559213)) (node (lf 1925351) (lf 8707908115977032499214) (lf 1925351) (lf 1925351)) (lf 3391829)))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1335429) (lf 1335429)) (node (lf 8191210140077751713934) (lf 6420169582758764707864) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115557171377) (lf 85221546655756) (lf 106115557171377) (lf 106115557171377)) (node (lf 15906709733) (lf 7305649324896429572116) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476770955) (lf 139648177823768) (lf 11476770955) (lf 11476770955)) (node (lf 15772000427) (lf 864778000342958108) (lf 15772000427) (lf 15772000427)) (node (lf 1925323) (lf 1130500274499485732) (lf 1925323) (lf 1925323)) (node (lf 16040911023) (lf 1044925280483049504) (lf 16040911023) (lf 16040911023))) (node (node (lf 44533509398541) (lf 900819985864613942) (lf 44533509398541) (lf 44533509398541)) (node (lf 11879702673) (lf 7822230222052832739358) (lf 11879702673) (lf 11879702673)) (node (lf 14430150867) (lf 1044949473161969744) (lf 14430150867) (lf 14430150867)) (node (lf 2089211) (lf 8707745998485074772004) (lf 2089211) (lf 2089211))) (node (node (lf 118207768879251) (lf 6420178585559972954128) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416639157) (lf 7822320302841473335342) (lf 12416639157) (lf 12416639157)) (node (lf 1728667) (lf 9076861010750892507148) (lf 1728667) (lf 1728667)) (node (lf 3391789) (lf 8781541999571487998020) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2483200005) (lf 3473789) (lf 2483200005) (lf 2483200005)) (node (lf 10773132750418740527108) (lf 7822131139562495524888) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 46734412161093) (lf 792718756098211854) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927719) (lf 8560172037099036901396) (lf 7449927719) (lf 7449927719))) (node (node (lf 86321394720907) (lf 123155771580444) (lf 86321394720907) (lf 86321394720907)) (node (lf 95119232770189) (lf 7379481341585722294300) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724033677) (lf 936839992360697894) (lf 114912724033677) (lf 114912724033677)) (node (lf 893009) (lf 882806686598234144) (lf 893009) (lf 893009))) (node (node (lf 1543675923) (lf 15033958435) (lf 1543675923) (lf 1543675923)) (node (lf 64324987412517) (lf 1008916278297559070) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510330671253) (lf 7231763265011608305676) (lf 121510330671253) (lf 121510330671253)) (node (lf 3285391) (lf 7231916401692590342182) (lf 3285391) (lf 3285391))) (node (node (lf 1253401) (lf 7895981161854204739600) (lf 1253401) (lf 1253401)) (node (lf 499755) (lf 1008916279773954100) (lf 499755) (lf 499755)) (node (lf 14832738461) (lf 6789140487533087719438) (lf 14832738461) (lf 14832738461)) (node (lf 3473719) (lf 9076870070726705397868) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4764852231) (lf 783715955024183312) (lf 4764852231) (lf 4764852231)) (node (lf 10847144912193109418018) (lf 1144009973064646680) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12027736542807803314182) (lf 936833944576983060) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1908967) (lf 6789140491931134230550) (lf 1908967) (lf 1908967))) (node (node (lf 7527046286980775231620) (lf 123158389833758) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26941189316623) (lf 918839887569453084) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040730823) (lf 1062946276330831899) (lf 16040730823) (lf 16040730823)) (node (lf 7852564533) (lf 1107999865461932064) (lf 7852564533) (lf 7852564533))) (node (node (lf 83418980840614172431630340) (lf 963886881576763476) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857885867424645268) (lf 7822230229749414133804) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122609976533143) (lf 6493992581253686394892) (lf 122609976533143) (lf 122609976533143)) (node (lf 3358995) (lf 7305793455477668479024) (lf 3358995) (lf 3358995))) (node (node (lf 237595) (lf 7822230214356251344912) (lf 237595) (lf 237595)) (node (lf 1400987) (lf 7822338321638029361206) (lf 1400987) (lf 1400987)) (node (lf 123709958095056) (lf 9076590795872761413646) (lf 123709958095056) (lf 123709958095056)) (lf 3342661))) (node (node (node (lf 13490135175) (lf 702645109250031640) (lf 13490135175) (lf 13490135175)) (node (lf 1450149) (lf 123158188458008) (lf 1450149) (lf 1450149)) (node (lf 57729796874309) (lf 138000520839200) (lf 57729796874309) (lf 57729796874309)) (node (lf 130307900154029) (lf 8560172038198548529174) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10671480971) (lf 123158389948460) (lf 10671480971) (lf 10671480971)) (node (lf 131403384938639) (lf 1144031963565965340) (lf 131403384938639) (lf 131403384938639)) (node (lf 1712209) (lf 936856485035114564) (lf 1712209) (lf 1712209)) (node (lf 17114783927) (lf 7305703376888051138596) (lf 17114783927) (lf 17114783927))) (node (node (lf 7822230218758660702340) (lf 7822104113566684741648) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135801968418967) (lf 1008923975818592300) (lf 135801968418967) (lf 135801968418967)) (node (lf 778333) (lf 7674674273965792755724) (lf 778333) (lf 778333)) (node (lf 3490079) (lf 9076734929752535203888) (lf 3490079) (lf 3490079))) (node (node (lf 990878240020267148) (lf 7527172381168909221904) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12684992669) (lf 123159665180758) (lf 12684992669) (lf 12684992669)) (node (lf 1990891) (lf 8707538824106122330132) (lf 1990891) (lf 1990891)) (lf 3277145)))) (node (node (node (node (lf 1335431) (lf 3162487) (lf 1335431) (lf 1335431)) (node (lf 18143888220177) (lf 7379400274593406222360) (lf 18143888220177) (lf 18143888220177)) (node (lf 106115624304816) (lf 882790748511567884) (lf 106115624304816) (lf 106115624304816)) (node (lf 15906676933) (lf 9076536755975767752724) (lf 15906676933) (lf 15906676933))) (node (node (lf 7453250302387237781643) (lf 878297595318222876) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8633859947400709554314) (lf 7895918118056491204636) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928820162629) (lf 936838892849070116) (lf 59928820162629) (lf 59928820162629)) (node (lf 909421) (lf 828753594659684384) (lf 909421) (lf 909421))) (node (node (lf 10035389090458612408334) (lf 109964049014856) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 106114751766673) (lf 7527091324072197799966) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430134419) (lf 1130534362313244752) (lf 14430134419) (lf 14430134419)) (node (lf 958557) (lf 8560181053094384680996) (lf 958557) (lf 958557))) (node (node (lf 118207768879239) (lf 7526983229984559317008) (lf 118207768879239) (lf 118207768879239)) (node (lf 12416639129) (lf 1144026467215704110) (lf 12416639129) (lf 12416639129)) (node (lf 1810525) (lf 6493929531958414721038) (lf 1810525) (lf 1810525)) (node (lf 3408175) (lf 9076843027138708570180) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1220741) (lf 109962102112323) (lf 1220741) (lf 1220741)) (node (lf 12148121765) (lf 6641602569237720039448) (lf 12148121765) (lf 12148121765)) (node (lf 97926681115943859833552900) (lf 1044920335231418382) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040927463) (lf 9076861015148939018260) (lf 16040927463) (lf 16040927463))) (node (node (lf 112710479093899) (lf 139648446259228) (lf 112710479093899) (lf 112710479093899)) (node (lf 130304007577741) (lf 1008901984511967260) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306960629957) (lf 1062940781927301158) (lf 130306960629957) (lf 130306960629957)) (node (lf 860209) (lf 1107986671322202144) (lf 860209) (lf 860209))) (node (node (lf 14161191059) (lf 17047224483) (lf 14161191059) (lf 14161191059)) (node (lf 64325255864341) (lf 7896161313535881281566) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269653364884) (lf 6051198665889813790732) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3482023) (lf 8707655927592038826022) (lf 3482023) (lf 3482023))) (node (node (lf 2214797335) (lf 6715398548333900709904) (lf 2214797335) (lf 2214797335)) (node (lf 1564861) (lf 1008922876843819060) (lf 1564861) (lf 1564861)) (node (lf 1843423) (lf 8560027918612425900046) (lf 1843423) (lf 1843423)) (lf 3309881))) (node (node (node (lf 1171591) (lf 105562780491792) (lf 1171591) (lf 1171591)) (node (lf 12282355879) (lf 1008905282778464280) (lf 12282355879) (lf 12282355879)) (node (lf 127008023060679) (lf 747682760361295894) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449976939) (lf 8560027923010472411158) (lf 7449976939) (lf 7449976939))) (node (node (lf 25840603750407) (lf 878297596391964716) (lf 25840603750407) (lf 25840603750407)) (node (lf 61026049810471) (lf 139650862907420) (lf 61026049810471) (lf 61026049810471)) (node (lf 13624729743) (lf 1130534360165761072) (lf 13624729743) (lf 13624729743)) (node (lf 16443547861) (lf 1108015258624950304) (lf 16443547861) (lf 16443547861))) (node (node (lf 99516339626131) (lf 123159665205334) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339772698647) (lf 1008906383632285740) (lf 31339772698647) (lf 31339772698647)) (node (lf 999917328870719638) (lf 7674584201973245181964) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3293463) (lf 8781532981377116962864) (lf 3293463) (lf 3293463))) (node (node (lf 1302683) (lf 7379517363785671557136) (lf 1302683) (lf 1302683)) (node (lf 1548349) (lf 1144031965310795830) (lf 1548349) (lf 1548349)) (node (lf 942181) (lf 7305793436785970806798) (lf 942181) (lf 942181)) (lf 3260743))) (node (node (node (lf 13490069637) (lf 878297595049787416) (lf 13490069637) (lf 13490069637)) (node (lf 1908901) (lf 1008916277894905880) (lf 1908901) (lf 1908901)) (node (lf 13490512069) (lf 108862053597216) (lf 13490512069) (lf 13490512069)) (node (lf 1067481769849749676) (lf 8560226081394077073430) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 11745222791) (lf 900827139535339566) (lf 11745222791) (lf 11745222791)) (node (lf 8781505959783715651726) (lf 7527046288075924013086) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1513254010118275088) (lf 1130533261996294212) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 140204310192311) (lf 9002803831672416895012) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 17044108140563) (lf 5829873768000938803216) (lf 17044108140563) (lf 17044108140563)) (node (lf 9076653869361651925142) (lf 864791195690647598) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765570287955020955674) (lf 7305793435686459179020) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3195173) (lf 9076843016143592292400) (lf 3195173) (lf 3195173))) (node (node (lf 1302559) (lf 1144024266179149840) (lf 1302559) (lf 1302559)) (node (lf 4228309023) (lf 1144026468960534600) (lf 4228309023) (lf 4228309023)) (node (lf 1990819) (lf 828743699054985236) (lf 1990819) (lf 1990819)) (lf 3391835))))) (node (node (node (node (node (lf 155653) (lf 3342691) (lf 155653) (lf 155653)) (node (lf 86441664369572064459407374) (lf 1008922874427899920) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17114341567) (lf 139653010751560) (lf 17114341567) (lf 17114341567)) (node (lf 7047258181) (lf 1071938082556870676) (lf 7047258181) (lf 7047258181))) (node (node (lf 1646737) (lf 900803493190197272) (lf 1646737) (lf 1646737)) (node (lf 1044936280432230564) (lf 1008922874964770840) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 14027399365) (lf 129752774836256) (lf 14027399365) (lf 14027399365)) (node (lf 7449960495) (lf 9076861016248450646038) (lf 7449960495) (lf 7449960495))) (node (node (lf 26939175854093) (lf 105565197197364) (lf 26939175854093) (lf 26939175854093)) (node (lf 3288719405) (lf 864786796570329118) (lf 3288719405) (lf 3288719405)) (node (lf 15101206673) (lf 1044943975603830854) (lf 15101206673) (lf 15101206673)) (node (lf 16443580601) (lf 8560118002699601379364) (lf 16443580601) (lf 16443580601))) (node (node (lf 47832447049751) (lf 7379400270195359711248) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772813337) (lf 1144014372587618350) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810587) (lf 7674737324360576057356) (lf 1810587) (lf 1810587)) (node (lf 3162407) (lf 8560181064089500958776) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (node (lf 1351843) (lf 1144000077459849240) (lf 1351843) (lf 1351843)) (node (lf 614467) (lf 1130531059214909452) (lf 614467) (lf 614467)) (node (lf 9003074085041038983332) (lf 8707655917696434176020) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 24740957921293) (lf 900805692213452828) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926403915789) (lf 7379472334386467536924) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344237589254090412032012) (lf 1071946881670430756) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449944113) (lf 882802288551657504) (lf 7449944113) (lf 7449944113))) (node (node (lf 14026940559) (lf 112163273834572) (lf 14026940559) (lf 14026940559)) (node (lf 12282405043) (lf 954868684722700318) (lf 12282405043) (lf 12282405043)) (node (lf 5704818709) (lf 1130537662458789992) (lf 5704818709) (lf 5704818709)) (node (lf 1148555360443547838) (lf 8781587017975575740452) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 118209782210711) (lf 6420241635954756255760) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953526453) (lf 7379517383576880857140) (lf 12953526453) (lf 12953526453)) (node (lf 6241755165) (lf 882783596853854222) (lf 6241755165) (lf 6241755165)) (node (lf 3211569) (lf 9003056051943247773766) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221601413) (lf 734172510832263184) (lf 13221601413) (lf 13221601413)) (node (lf 99517413499013) (lf 1008900884731887640) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670172896167502018) (lf 85222083526676) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040911015) (lf 1044917583901622294) (lf 16040911015) (lf 16040911015))) (node (node (lf 95118293049477) (lf 105563720015902) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707655931444491223180) (lf 7896017197248293535772) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707800064226900869260) (lf 1130511270421233712) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13651122103080490516530) (lf 1098986069003108384) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 29138736029715) (lf 963880277192015939) (lf 29138736029715) (lf 29138736029715)) (node (lf 134702591025301) (lf 139653010407454) (lf 134702591025301) (lf 134702591025301)) (node (lf 5839052823) (lf 8707538819708075819020) (lf 5839052823) (lf 5839052823)) (node (lf 3293453) (lf 8707908129171172032550) (lf 3293453) (lf 3293453))) (node (node (lf 3825475609) (lf 7895990169053459496976) (lf 3825475609) (lf 3825475609)) (node (lf 1564851) (lf 963875885588070454) (lf 1564851) (lf 1564851)) (node (lf 14967038111) (lf 8707610878401625505806) (lf 14967038111) (lf 14967038111)) (lf 3506491))) (node (node (node (lf 11208351879) (lf 918841536031588368) (lf 11208351879) (lf 11208351879)) (node (lf 1368229) (lf 7896026202248525037592) (lf 1368229) (lf 1368229)) (node (lf 44535120453701) (lf 1130517865746268182) (lf 44535120453701) (lf 44535120453701)) (node (lf 9224444023324234301610) (lf 7674638250666331865110) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9961448981879698046982) (lf 918828892922937388) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 91277957943850287122169870) (lf 1144024266984456220) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16040845455) (lf 1130512370469748792) (lf 16040845455) (lf 16040845455)) (node (lf 65428660084791) (lf 7231871364596804927524) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 99516071190661) (lf 6346364587667236257808) (lf 99516071190661) (lf 99516071190661)) (node (lf 93694038668630720082395158) (lf 7822320301741961707564) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5839167513) (lf 6789194529629104635916) (lf 5839167513) (lf 5839167513)) (node (lf 3473693) (lf 8707755012281399296048) (lf 3473693) (lf 3473693))) (node (node (lf 85837127537679366701088780) (lf 1144014370574352400) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 499757) (lf 139651400073288) (lf 499757) (lf 499757)) (node (lf 1990885) (lf 8560226076996030562318) (lf 1990885) (lf 1990885)) (lf 3457357)))) (node (node (node (node (lf 1106053) (lf 3309929) (lf 1106053) (lf 1106053)) (node (lf 999886538786652302) (lf 139653010292752) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819226783) (lf 139653010849876) (lf 12819226783) (lf 12819226783)) (node (lf 7852564549) (lf 6493992585651732906004) (lf 7852564549) (lf 7852564549))) (node (node (lf 1006739467) (lf 954870333587488792) (lf 1006739467) (lf 1006739467)) (node (lf 7181033515) (lf 139653010358296) (lf 7181033515) (lf 7181033515)) (node (lf 1663051) (lf 138005219033120) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 882795691481792544) (lf 16040943791) (lf 16040943791))) (node (node (lf 44533509398543) (lf 105565331415094) (lf 44533509398543) (lf 44533509398543)) (node (lf 11879702701) (lf 1008901984646184990) (lf 11879702701) (lf 11879702701)) (node (lf 1008921229187940496) (lf 1071965573368102982) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 135256306679992) (lf 7305793448880598712356) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 84023517546408279848181766) (lf 1008892088101863440) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 171527639564312) (lf 963875885051199534) (lf 171527639564312) (lf 171527639564312)) (node (lf 1826971) (lf 8707800028486463782924) (lf 1826971) (lf 1826971)) (node (lf 3309863) (lf 7674737355146901635140) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409392645) (lf 3391869) (lf 1409392645) (lf 1409392645)) (node (lf 1351717) (lf 864778000074522648) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 85221680873486) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 8560117993903508357140) (lf 7047274567) (lf 7047274567))) (node (node (lf 80999653353768227677749252) (lf 954848888547205148) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90673421238059478307602444) (lf 1008900885000323100) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 112713566560397) (lf 1130511269750145062) (lf 112713566560397) (lf 112713566560397)) (node (lf 893033) (lf 1062946276330831904) (lf 893033) (lf 893033))) (node (node (lf 14027202705) (lf 117660630409302) (lf 14027202705) (lf 14027202705)) (node (lf 8929043885775664726162) (lf 7527172388865490616350) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704470319301) (lf 1108015261108060268) (lf 134704470319301) (lf 134704470319301)) (node (lf 3187075) (lf 8781695104366632828964) (lf 3187075) (lf 3187075))) (node (node (lf 7896026202252887867526) (lf 7379472327789397770256) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1581241) (lf 123158188687412) (lf 1581241) (lf 1581241)) (node (lf 15101304989) (lf 1107963581577822222) (lf 15101304989) (lf 15101304989)) (node (lf 3359031) (lf 9076861048134287851600) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1105927) (lf 774708755769425936) (lf 1105927) (lf 1105927)) (node (lf 30239724199943) (lf 7379481339386699038744) (lf 30239724199943) (lf 30239724199943)) (node (lf 8412670172895966150788) (lf 882790749048438804) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870068535266164902) (lf 1107967979624333334) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7526974222789667537028) (lf 918841536971112478) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1433647) (lf 7896026204447548293148) (lf 1433647) (lf 1433647)) (node (lf 14027415751) (lf 1130517867491098672) (lf 14027415751) (lf 14027415751)) (node (lf 9224480056519836713138) (lf 1098987168514752544) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46732801155093) (lf 963882476215304259) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759956) (lf 1008901985585709100) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116164807) (lf 1044912086343483404) (lf 135804116164807) (lf 135804116164807)) (node (lf 3408145) (lf 7674674293757002055728) (lf 3408145) (lf 3408145))) (node (node (lf 12416393367) (lf 864790094165737488) (lf 12416393367) (lf 12416393367)) (node (lf 1466539) (lf 7896107283534492270646) (lf 1466539) (lf 1466539)) (node (lf 123709958095056) (lf 8560081961807954444302) (lf 123709958095056) (lf 123709958095056)) (lf 3195205))) (node (node (node (lf 13356032135) (lf 139648916652048) (lf 13356032135) (lf 13356032135)) (node (lf 15637815463) (lf 918839887301017624) (lf 15637815463) (lf 15637815463)) (node (lf 57729796874311) (lf 91269867290656) (lf 57729796874311) (lf 57729796874311)) (node (lf 892973) (lf 9076590800270807924758) (lf 892973) (lf 892973))) (node (node (lf 10671497359) (lf 123156845396003) (lf 10671497359) (lf 10671497359)) (node (lf 97318524477583) (lf 1008922875233206300) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071978771065159822) (lf 1062950677531951160) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16577880247) (lf 8781397866791225835556) (lf 16577880247) (lf 16577880247))) (node (node (lf 6641530511650192507012) (lf 864774701002719248) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135802505339063) (lf 7896125292435443646508) (lf 135802505339063) (lf 135802505339063)) (node (lf 1549285556453179416) (lf 8707655913298387664908) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 3408159) (lf 8560226095687728234544) (lf 3408159) (lf 3408159))) (node (node (lf 121508719730837) (lf 963875883037933584) (lf 121508719730837) (lf 121508719730837)) (node (lf 12953559197) (lf 139651668508748) (lf 12953559197) (lf 12953559197)) (node (lf 1990887) (lf 9076861011850404134926) (lf 1990887) (lf 1990887)) (lf 3359063)))) (node (node (node (node (lf 1597573) (lf 3457393) (lf 1597573) (lf 1597573)) (node (lf 18144022470681) (lf 6641530511643681980440) (lf 18144022470681) (lf 18144022470681)) (node (lf 869299194305118384) (lf 738675560435449868) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16443580645) (lf 7674584206371291693076) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624254603) (lf 774708756574732316) (lf 13624254603) (lf 13624254603)) (node (lf 11745452171) (lf 7379409283991684235292) (lf 11745452171) (lf 11745452171)) (node (lf 1663115) (lf 882795697320525860) (lf 1663115) (lf 1663115)) (node (lf 17114718383) (lf 1071946878649925664) (lf 17114718383) (lf 17114718383))) (node (node (lf 44533509529617) (lf 123157517459510) (lf 44533509529617) (lf 44533509529617)) (node (lf 106114751783057) (lf 7896017198347805163550) (lf 106114751783057) (lf 106114751783057)) (node (lf 16309199059) (lf 1130531063778312272) (lf 16309199059) (lf 16309199059)) (node (lf 2056435) (lf 8781532974780047196196) (lf 2056435) (lf 2056435))) (node (node (lf 87421443301511) (lf 6641539514444890226704) (lf 87421443301511) (lf 87421443301511)) (node (lf 12953526455) (lf 1008916279371300910) (lf 12953526455) (lf 12953526455)) (node (lf 2056395) (lf 6051198666989325418510) (lf 2056395) (lf 2056395)) (node (lf 3457325) (lf 9076689904751377694788) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630683653) (lf 3506557) (lf 4630683653) (lf 4630683653)) (node (lf 10773348923200854310916) (lf 7895918115857467949080) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 97926681115943860034904130) (lf 882790748645785614) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7986798663) (lf 8560181044298291658772) (lf 7986798663) (lf 7986798663))) (node (node (lf 95117487743115) (lf 123156242333724) (lf 95117487743115) (lf 95117487743115)) (node (lf 103915728511141) (lf 7527055294175667142684) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306960662733) (lf 1130517866820010022) (lf 130306960662733) (lf 130306960662733)) (node (lf 892977) (lf 891813885987192864) (lf 892977) (lf 892977))) (node (node (lf 82814444134824463330082835) (lf 15033958563) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 64324987412501) (lf 1144024267118673950) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704470204565) (lf 8559928838321111941132) (lf 134704470204565) (lf 134704470204565)) (node (lf 3293443) (lf 7305703377987562766374) (lf 3293443) (lf 3293443))) (node (node (lf 31337759301653) (lf 1008900884195016720) (lf 31337759301653) (lf 31337759301653)) (node (lf 516139) (lf 1144024268595068980) (lf 516139) (lf 516139)) (node (lf 1826911) (lf 7231862345302922264590) (lf 1826911) (lf 1826911)) (node (lf 3178809) (lf 9076897092324469669996) (lf 3178809) (lf 3178809)))) (node (node (node (lf 2617434119) (lf 878297594512916496) (lf 2617434119) (lf 2617434119)) (node (lf 10847144907794593103878) (lf 864790094702608408) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217821732469624815622) (lf 1130531059751780372) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241481) (lf 7231862349700968775702) (lf 15638241481) (lf 15638241481))) (node (node (lf 7527046286980976582788) (lf 139648916766750) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 61026184060967) (lf 954868684588482588) (lf 61026184060967) (lf 61026184060967)) (node (lf 14027382927) (lf 1062946279485440048) (lf 14027382927) (lf 14027382927)) (node (lf 7852433461) (lf 1062977062656868384) (lf 7852433461) (lf 7852433461))) (node (node (lf 86321931657363) (lf 123159530987604) (lf 86321931657363) (lf 86321931657363)) (node (lf 1499191) (lf 1008905284120641580) (lf 1499191) (lf 1499191)) (node (lf 135804653068439) (lf 6789140486433576091660) (lf 135804653068439) (lf 135804653068439)) (node (lf 3277077) (lf 7674728336952530599984) (lf 3277077) (lf 3277077))) (node (node (lf 253979) (lf 7896017190651223769104) (lf 253979) (lf 253979)) (node (lf 2056363) (lf 7896125297933001785398) (lf 2056363) (lf 2056363)) (node (lf 15101313232) (lf 7231952417295469838350) (lf 15101313232) (lf 15101313232)) (lf 3162439))) (node (node (node (lf 1646727) (lf 774708756306296856) (lf 1646727) (lf 1646727)) (node (lf 15637815461) (lf 139650862874648) (lf 15637815461) (lf 15637815461)) (node (lf 7047028805) (lf 101158828113947) (lf 7047028805) (lf 7047028805)) (node (lf 130307497500845) (lf 8707745990788493377558) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11745222795) (lf 139649520787500) (lf 11745222795) (lf 11745222795)) (node (lf 7010555477762724118670) (lf 139653010391068) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436448841) (lf 1044942876092203076) (lf 5436448841) (lf 5436448841)) (node (lf 16577781975) (lf 7674638258362913259556) (lf 16577781975) (lf 16577781975))) (node (node (lf 7822230220957683957892) (lf 7895891089861657165840) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135801968320663) (lf 139653010522156) (lf 135801968320663) (lf 135801968320663)) (node (lf 761883) (lf 8560117989505461846028) (lf 761883) (lf 761883)) (node (lf 3178785) (lf 8707908134668730171440) (lf 3178785) (lf 3178785))) (node (node (lf 990895282651873428) (lf 7822320286348798918672) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 864795044384964764) (lf 139652339597398) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1925315) (lf 9002686729286012026900) (lf 1925315) (lf 1925315)) (lf 3293529)))) (node (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (node (lf 1297054836638023696) (lf 7526974227183351070744) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 106115624272048) (lf 891797947766325260) (lf 106115624272048) (lf 106115624272048)) (node (lf 15906676901) (lf 7231916391796985692180) (lf 15906676901) (lf 15906676901))) (node (node (lf 1155085) (lf 105564056289308) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 1008893188418813980) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 1130517866685792292) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976913) (lf 882796790993436704) (lf 7449976913) (lf 7449976913))) (node (node (lf 10035389090458612408332) (lf 109964048269379) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 12953460881) (lf 7822239229252087496734) (lf 12953460881) (lf 12953460881)) (node (lf 16309182611) (lf 1062977065811017832) (lf 16309182611) (lf 16309182611)) (node (lf 1711431637323710524) (lf 8707755005684329529380) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 118209782161559) (lf 7822131135164449013776) (lf 118209782161559) (lf 118209782161559)) (node (lf 1515703) (lf 1144030865262280750) (lf 1515703) (lf 1515703)) (node (lf 6241820749) (lf 738668406630514702) (lf 6241820749) (lf 6241820749)) (node (lf 3440943) (lf 8781713136357328388164) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1351813) (lf 684626310546522128) (lf 1351813) (lf 1351813)) (node (lf 11611185285) (lf 864785696656031768) (lf 11611185285) (lf 11611185285)) (node (lf 117111747322053) (lf 1130531059349127182) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577798375) (lf 738672804677025814) (lf 16577798375) (lf 16577798375))) (node (node (lf 112709673787525) (lf 774708756708950046) (lf 112709673787525) (lf 112709673787525)) (node (lf 103915460010125) (lf 1144009973333082140) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793800333) (lf 1071947981182058534) (lf 121509793800333) (lf 121509793800333)) (node (lf 7047094321) (lf 891820483057057824) (lf 7047094321) (lf 7047094321))) (node (node (lf 12013723795) (lf 17047224387) (lf 12013723795) (lf 12013723795)) (node (lf 64324987297813) (lf 1008922875367424030) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098995421161226388) (lf 7674512144379207122956) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3514795) (lf 7305793449980110340134) (lf 3514795) (lf 3514795))) (node (node (lf 3825410071) (lf 864786795630805008) (lf 3825410071) (lf 3825410071)) (node (lf 1548467) (lf 139653010587700) (lf 1548467) (lf 1548467)) (node (lf 17114603743) (lf 8781388847497343172622) (lf 17114603743) (lf 17114603743)) (lf 3359035))) (node (node (node (lf 1237127) (lf 107215269789712) (lf 1237127) (lf 1237127)) (node (lf 11745419399) (lf 1144013271599579160) (lf 11745419399) (lf 11745419399)) (node (lf 15503909063) (lf 792718756635082774) (lf 15503909063) (lf 15503909063)) (node (lf 16040960235) (lf 8781388851895389683734) (lf 16040960235) (lf 16040960235))) (node (node (lf 81604190059559036492267526) (lf 105564660326444) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 61026049777679) (lf 7527172387765978988572) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040681615) (lf 1130537658700693552) (lf 16040681615) (lf 16040681615)) (node (lf 16443547829) (lf 1108016358136594464) (lf 16443547829) (lf 16443547829))) (node (node (lf 117108525670547) (lf 139652338729027) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424767508519) (lf 918839888643194924) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108007568553951382) (lf 8560027917512914272268) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3408153) (lf 9002893910262034235440) (lf 3408153) (lf 3408153))) (node (node (lf 1269907) (lf 7527091316375616405520) (lf 1269907) (lf 1269907)) (node (lf 4094074925) (lf 139653010604086) (lf 4094074925) (lf 4094074925)) (node (lf 827459) (lf 7674728318260832927758) (lf 827459) (lf 827459)) (lf 3293511))) (node (node (node (lf 1253509) (lf 105564056256536) (lf 1253509) (lf 1253509)) (node (lf 1515697) (lf 1144024266716020760) (lf 1515697) (lf 1515697)) (node (lf 128107132035271) (lf 114359611818016) (lf 128107132035271) (lf 128107132035271)) (node (lf 130307833036972) (lf 8707800033984021921814) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 11745353871) (lf 918841538044854318) (lf 11745353871) (lf 11745353871)) (node (lf 8781505959783715618958) (lf 7822194193255813709854) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15101206733) (lf 1071964473856475204) (lf 15101206733) (lf 15101206733)) (node (lf 9372058511608756486326) (lf 9076590807967389319204) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 30238650343447) (lf 6346382602065745772560) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076626847213796245654) (lf 7379517380278345973806) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827037) (lf 7674728317161321299980) (lf 1827037) (lf 1827037)) (node (lf 3227941) (lf 8781713125362212110384) (lf 3227941) (lf 3227941))) (node (node (lf 18144022421519) (lf 7822338300747308433424) (lf 18144022421519) (lf 18144022421519)) (node (lf 4228243487) (lf 7896161336625625464904) (lf 4228243487) (lf 4228243487)) (node (lf 8929278100447367282850) (lf 882786895388737556) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473755))))) (node (node (node (node (node (lf 90119) (lf 3178857) (lf 90119) (lf 90119)) (node (lf 105014031999119) (lf 1144030863249014800) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819292335) (lf 1144030867275546700) (lf 12819292335) (lf 12819292335)) (node (lf 7047258149) (lf 1098959680723746836) (lf 7047258149) (lf 7047258149))) (node (node (lf 1646745) (lf 918841536568459288) (lf 1646745) (lf 1646745)) (node (lf 1400875) (lf 1144030863785885720) (lf 1400875) (lf 1400875)) (node (lf 15638012101) (lf 130852286480416) (lf 15638012101) (lf 15638012101)) (node (lf 1648378493627318318) (lf 747687700647411744) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 44531361898509) (lf 900818886352986164) (lf 44531361898509) (lf 44531361898509)) (node (lf 3288719377) (lf 7379481342685233922078) (lf 3288719377) (lf 3288719377)) (node (lf 123709085556937) (lf 1130531063107223622) (lf 123709085556937) (lf 123709085556937)) (node (lf 16510779624) (lf 8707691955289546227748) (lf 16510779624) (lf 16510779624))) (node (node (lf 84022336846697872777953286) (lf 7526974222785304559632) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1405154423445291032) (lf 900825490267897902) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1827027) (lf 8560181039900245147660) (lf 1827027) (lf 1827027)) (node (lf 3211559) (lf 8560226100085774745656) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 1368227) (lf 6346391613663047041048) (lf 1368227) (lf 1368227)) (node (lf 680003) (lf 1062934733606715404) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 9002803822876323872788) (lf 1892455) (lf 1892455))) (node (node (lf 42333143965709) (lf 900827138327379996) (lf 42333143965709) (lf 42333143965709)) (node (lf 90673421238059478307651620) (lf 7527046286976412385308) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344827939109294114947084) (lf 792724804284579878) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 909393) (lf 891809487940616224) (lf 909393) (lf 909393))) (node (node (lf 11879456909) (lf 116561118781524) (lf 11879456909) (lf 11879456909)) (node (lf 12148170899) (lf 963875883977457694) (lf 12148170899) (lf 12148170899)) (node (lf 7852433429) (lf 1130538761970434152) (lf 7852433429) (lf 7852433429)) (node (lf 1148555359906676926) (lf 9002947946860493013028) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 6715326495144419672198) (lf 6641602564839673528336) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12416622745) (lf 7822239241346715402292) (lf 12416622745) (lf 12416622745)) (node (lf 761885) (lf 891790796242812942) (lf 761885) (lf 761885)) (node (lf 3244337) (lf 8781713137456840015942) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074183301) (lf 878287698908119056) (lf 11074183301) (lf 11074183301)) (node (lf 125906229502117) (lf 1144008873553002520) (lf 125906229502117) (lf 125906229502117)) (node (lf 7822338331541218279556) (lf 792714901499109396) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577781959) (lf 1062931982679539734) (lf 16577781959) (lf 16577781959))) (node (node (lf 112711552835717) (lf 107215269904414) (lf 112711552835717) (lf 112711552835717)) (node (lf 8707709976289488486540) (lf 1008905283046899740) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898132620) (lf 891809493645049904) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577896691) (lf 1107993268392067104) (lf 16577896691) (lf 16577896691))) (node (node (lf 29139004465171) (lf 139651399090243) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702322458773) (lf 864786797509853228) (lf 134702322458773) (lf 134702322458773)) (node (lf 7986667543) (lf 738667307118886924) (lf 7986667543) (lf 7986667543)) (node (lf 3162383) (lf 9076861025044543668262) (lf 3162383) (lf 3162383))) (node (node (lf 10330428900450345598996) (lf 1008901983706660880) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1564843) (lf 123158188703798) (lf 1564843) (lf 1564843)) (node (lf 2089183) (lf 6789194530728616263694) (lf 2089183) (lf 2089183)) (lf 3350935))) (node (node (node (lf 13355835527) (lf 963877532305375248) (lf 13355835527) (lf 13355835527)) (node (lf 15637733541) (lf 1008906382290108440) (lf 15637733541) (lf 15637733541)) (node (lf 4899528773) (lf 1130531059885998102) (lf 4899528773) (lf 4899528773)) (node (lf 1941613) (lf 8560081966206000955414) (lf 1941613) (lf 1941613))) (node (node (lf 87420906365067) (lf 918841537910636588) (lf 87420906365067) (lf 87420906365067)) (node (lf 91277957943850287122137102) (lf 7896125283639350624284) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1071978771065159878) (lf 936849887965347896) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 13798700558169410289718) (lf 7305658340891777351716) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 117110136316053) (lf 6420151563962208682000) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104730989123407855638) (lf 7896107278036934131756) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5839069209) (lf 7305703363693911605260) (lf 5839069209) (lf 5839069209)) (node (lf 3490077) (lf 8781541988576371720240) (lf 3490077) (lf 3490077))) (node (node (lf 85837127663781805736280084) (lf 900825488254631952) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 499741) (lf 954875284074168396) (lf 499741) (lf 499741)) (node (lf 1876163) (lf 8707800029585975410702) (lf 1876163) (lf 1876163)) (lf 3490125)))) (node (node (node (node (lf 1138821) (lf 3342697) (lf 1138821) (lf 1138821)) (node (lf 999903581552459926) (lf 5829873772398985314328) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114325167) (lf 139653010866262) (lf 17114325167) (lf 17114325167)) (node (lf 7852564517) (lf 6789140490831622602772) (lf 7852564517) (lf 7852564517))) (node (node (lf 5033517067) (lf 963853888912908312) (lf 5033517067) (lf 5033517067)) (node (lf 11745468587) (lf 6346391615862070296604) (lf 11745468587) (lf 11745468587)) (node (lf 1679563) (lf 747687708499165220) (lf 1679563) (lf 1679563)) (node (lf 17114718439) (lf 891802890870751264) (lf 17114718439) (lf 17114718439))) (node (node (lf 26940249612301) (lf 107215270101046) (lf 26940249612301) (lf 26940249612301)) (node (lf 106114751783085) (lf 1144009973467299870) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839167571) (lf 1130534361642156102) (lf 5839167571) (lf 5839167571)) (node (lf 16510681272) (lf 7674728330355460833316) (lf 16510681272) (lf 16510681272))) (node (node (lf 87421443301523) (lf 1144000076922978320) (lf 87421443301523) (lf 87421443301523)) (node (lf 106115288719541) (lf 123158188638254) (lf 106115288719541) (lf 106115288719541)) (node (lf 1728715) (lf 8707908114877520871436) (lf 1728715) (lf 1728715)) (node (lf 3326247) (lf 8560181070686570725444) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483134469) (lf 3416479) (lf 2483134469) (lf 2483134469)) (node (lf 29140078338053) (lf 7379409281792660979736) (lf 29140078338053) (lf 29140078338053)) (node (lf 1728707) (lf 738675560569667598) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 8707691946493453205524) (lf 7047274535) (lf 7047274535))) (node (node (lf 81000833945388945089052676) (lf 963856087936163868) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292645) (lf 1144008873821437980) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510062301381) (lf 891803996086911014) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315726417) (lf 1071953475719790624) (lf 7315726417) (lf 7315726417))) (node (node (lf 936845489248256140) (lf 117660629778499) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1482805) (lf 7822320294045380313118) (lf 1482805) (lf 1482805)) (node (lf 117112149942421) (lf 1130538762238869612) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227907) (lf 9076843009546522525732) (lf 3227907) (lf 3227907))) (node (node (lf 7896026205551489900678) (lf 7527046280379342618640) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12953526425) (lf 7527172400960118521908) (lf 12953526425) (lf 12953526425)) (node (lf 14832804045) (lf 6125057700878335901710) (lf 14832804045) (lf 14832804045)) (node (lf 3408183) (lf 8781713156148537688168) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1543626759) (lf 774698305241579536) (lf 1543626759) (lf 1543626759)) (node (lf 56628540203047) (lf 7895990173451506008088) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630279) (lf 891797948303196180) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 6125057705276382412822) (lf 1908841) (lf 1908841))) (node (node (lf 7527046280383705464964) (lf 954849988058832926) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941189349415) (lf 1008906382558543900) (lf 26941189349415) (lf 26941189349415)) (node (lf 14027415695) (lf 1044931880975925296) (lf 14027415695) (lf 14027415695)) (node (lf 2007157) (lf 1107994367903711264) (lf 2007157) (lf 2007157))) (node (node (lf 29139004465157) (lf 139651667558467) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002839869819446395028) (lf 1144009974406823980) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 118211661586583) (lf 1062926485121400844) (lf 118211661586583) (lf 118211661586583)) (node (lf 3457297) (lf 8560118009296671146032) (lf 3457297) (lf 3457297))) (node (node (lf 12416393365) (lf 7379508356586416799760) (lf 12416393365) (lf 12416393365)) (node (lf 1466523) (lf 1008916279908171830) (lf 1466523) (lf 1466523)) (node (lf 123709958095056) (lf 8707655914397899292686) (lf 123709958095056) (lf 123709958095056)) (lf 3227973))) (node (node (node (lf 1187975) (lf 139647640952848) (lf 1187975) (lf 1187975)) (node (lf 1515687) (lf 954868684320047128) (lf 1515687) (lf 1515687)) (node (lf 7047028807) (lf 137999849668640) (lf 7047028807) (lf 7047028807)) (node (lf 7315497005) (lf 8781478923887937257494) (lf 7315497005) (lf 7315497005))) (node (node (lf 11745239183) (lf 123156846370860) (lf 11745239183) (lf 11745239183)) (node (lf 131403519221903) (lf 1144030864054321180) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071978771065127054) (lf 891820488761327684) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 17114783975) (lf 6789194542823244169252) (lf 17114783975) (lf 17114783975))) (node (node (lf 7822122132367603810436) (lf 7379382255796850196496) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101717107859607) (lf 1008918478260371500) (lf 101717107859607) (lf 101717107859607)) (node (lf 189121771929624) (lf 9002803818478277361676) (lf 189121771929624) (lf 189121771929624)) (node (lf 3440927) (lf 8707800048277673082928) (lf 3440927) (lf 3440927))) (node (node (lf 121508719730829) (lf 123158188392464) (lf 121508719730829) (lf 121508719730829)) (node (lf 12685058221) (lf 123159530963028) (lf 12685058221) (lf 12685058221)) (node (lf 1892547) (lf 675621310113693716) (lf 1892547) (lf 1892547)) (lf 3178841)))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 1138823) (lf 1138823)) (node (lf 18144022470673) (lf 6715317487938654404632) (lf 18144022470673) (lf 18144022470673)) (node (lf 869299194305118384) (lf 747682759690207244) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15638241477) (lf 8560027921910960783380) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476787339) (lf 878296495806578716) (lf 11476787339) (lf 11476787339)) (node (lf 15772016811) (lf 7526983236581629083676) (lf 15772016811) (lf 15772016811)) (node (lf 15772246155) (lf 891802896575283236) (lf 15772246155) (lf 15772246155)) (node (lf 1144045712696983726) (lf 1107975676205760544) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10035244966473436872716) (lf 123158390030390) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 12953460909) (lf 1008905283181117470) (lf 12953460909) (lf 12953460909)) (node (lf 14295916691) (lf 1062963871671484496) (lf 14295916691) (lf 14295916691)) (node (lf 2056427) (lf 9076680879959936892964) (lf 2056427) (lf 2056427))) (node (node (lf 100615985504407) (lf 864777999537651728) (lf 100615985504407) (lf 100615985504407)) (node (lf 106115288719513) (lf 1144024268192415790) (lf 106115288719513) (lf 106115288719513)) (node (lf 1663131) (lf 675618011578810382) (lf 1663131) (lf 1663131)) (node (lf 3506477) (lf 8560226106682844512324) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4630814725) (lf 3539325) (lf 4630814725) (lf 4630814725)) (node (lf 10773348927598900822020) (lf 1008893188150378520) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 97926681079912863791333380) (lf 891797947900542990) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986798631) (lf 8560226080294565445652) (lf 7986798631) (lf 7986798631))) (node (node (lf 112709673787531) (lf 123155771842588) (lf 112709673787531) (lf 112709673787531)) (node (lf 103915728511117) (lf 7822203199355556839452) (lf 103915728511117) (lf 103915728511117)) (node (lf 121510062301325) (lf 1044926383417786406) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315529777) (lf 1044936275599491104) (lf 7315529777) (lf 7315529777))) (node (node (lf 10134659219) (lf 15033958467) (lf 10134659219) (lf 10134659219)) (node (lf 31339638464533) (lf 7896125284738862252062) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098999269653364932) (lf 8707502790911056789516) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3326211) (lf 7674638259462424887334) (lf 3326211) (lf 3326211))) (node (node (lf 1677910037) (lf 1144008873016131600) (lf 1677910037) (lf 1677910037)) (node (lf 417835) (lf 7896125296833490157620) (lf 417835) (lf 417835)) (node (lf 6376054815) (lf 7305649321597894688782) (lf 6376054815) (lf 6376054815)) (lf 3211577))) (node (node (node (lf 4764917767) (lf 105562780229648) (lf 4764917767) (lf 4764917767)) (node (lf 10847144912192639614982) (lf 7379508360984463310872) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12027736550504384708614) (lf 1062934734143586324) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1908965) (lf 7305649325995941199894) (lf 1908965) (lf 1908965))) (node (node (lf 1171471) (lf 139648580476958) (lf 1171471) (lf 1171471)) (node (lf 61026184060943) (lf 963875883843239964) (lf 61026184060943) (lf 61026184060943)) (node (lf 16040730767) (lf 1130533260654116912) (lf 16040730767) (lf 16040730767)) (node (lf 16443662549) (lf 1071984262045827104) (lf 16443662549) (lf 16443662549))) (node (node (lf 99516071190675) (lf 139652205142100) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339772796967) (lf 864791195556429868) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116066455) (lf 7231862344203410636812) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162391) (lf 8560172052492199690288) (lf 3162391) (lf 3162391))) (node (node (lf 221203) (lf 1008905282241593360) (lf 221203) (lf 221203)) (node (lf 2056347) (lf 1144026467752575030) (lf 2056347) (lf 2056347)) (node (lf 15101296848) (lf 7674674275065304383502) (lf 15101296848) (lf 15101296848)) (lf 3211591))) (node (node (node (lf 10268844165) (lf 878296495538143256) (lf 10268844165) (lf 10268844165)) (node (lf 1515685) (lf 7822320290746845429784) (lf 1515685) (lf 1515685)) (node (lf 7047094345) (lf 138001057775648) (lf 7047094345) (lf 7047094345)) (node (lf 130307833233612) (lf 9076680872263355498518) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 96217938911367) (lf 105564794544174) (lf 96217938911367) (lf 96217938911367)) (node (lf 8781505959783715651750) (lf 6420241643651337650206) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436448785) (lf 1130531062973005892) (lf 5436448785) (lf 5436448785)) (node (lf 16577781943) (lf 8560081973902582349860) (lf 16577781943) (lf 16577781943))) (node (node (lf 7822230220957885309060) (lf 1008889889078575120) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7010591510958326464662) (lf 1008905284254859310) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778315) (lf 8707691942095406694412) (lf 778315) (lf 778315)) (node (lf 3211553) (lf 8781695110963702595632) (lf 3211553) (lf 3211553))) (node (node (lf 990895282651873420) (lf 7896107262643771342864) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564735) (lf 17047486656) (lf 1564735) (lf 1564735)) (node (lf 1925283) (lf 738671705165398036) (lf 1925283) (lf 1925283)) (lf 3342681)))) (node (node (node (node (lf 1204363) (lf 3277175) (lf 1204363) (lf 1204363)) (node (lf 1297054836503805968) (lf 7822122132363240767512) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 106115490054320) (lf 1130512367516958732) (lf 106115490054320) (lf 106115490054320)) (node (lf 16443547845) (lf 7305703368091958116372) (lf 16443547845) (lf 16443547845))) (node (node (lf 24740152582155) (lf 105563585798172) (lf 24740152582155) (lf 24740152582155)) (node (lf 26941055082509) (lf 6420241642551826022428) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928820162573) (lf 1044925283906158628) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449976881) (lf 1071947978161569824) (lf 7449976881) (lf 7449976881))) (node (node (lf 9731956877) (lf 109964250579016) (lf 9731956877) (lf 9731956877)) (node (lf 864788446912544912) (lf 1008906382692761630) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8929188018558074372242) (lf 1130533264412213352) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140204310388927) (lf 9076689887159191650340) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 118208171532435) (lf 7895918111459421437968) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416639129) (lf 1008923975952810030) (lf 12416639129) (lf 12416639129)) (node (lf 761941) (lf 747675606019473422) (lf 761941) (lf 761941)) (node (lf 3457327) (lf 9076861041537218084932) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1613957) (lf 734170311808974864) (lf 1613957) (lf 1613957)) (node (lf 15369347237) (lf 7379472332187444281368) (lf 15369347237) (lf 15369347237)) (node (lf 125908377215173) (lf 1062934733740933134) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257863) (lf 792716001010778134) (lf 15638257863) (lf 15638257863))) (node (node (lf 95118293082253) (lf 878296495940796446) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739076749) (lf 864790094971043868) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 828759098861748272) (lf 130305886822541) (lf 130305886822541)) (node (lf 663601) (lf 1044942872669356064) (lf 663601) (lf 663601))) (node (node (lf 14161207443) (lf 17047249088) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593337364) (lf 1144030864188538910) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269653250196) (lf 8707529812508821061644) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3178765) (lf 8560172046994641551398) (lf 3178765) (lf 3178765))) (node (node (lf 31338296188949) (lf 7379481334988652527632) (lf 31338296188949) (lf 31338296188949)) (node (lf 1548459) (lf 900825490804768822) (lf 1548459) (lf 1548459)) (node (lf 15101321375) (lf 9076536752677232869390) (lf 15101321375) (lf 15101321375)) (lf 3391803))) (node (node (node (lf 1368199) (lf 900809545336029200) (lf 1368199) (lf 1368199)) (node (lf 12282290311) (lf 864791194214252568) (lf 12282290311) (lf 12282290311)) (node (lf 14430036103) (lf 1130500273559961622) (lf 14430036103) (lf 14430036103)) (node (lf 15906726091) (lf 9076536757075279380502) (lf 15906726091) (lf 15906726091))) (node (node (lf 9961376916589078724614) (lf 107215270019116) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 91276186993368266130636814) (lf 7822320292945868685340) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16040845511) (lf 1107982275759226928) (lf 16040845511) (lf 16040845511)) (node (lf 16443416757) (lf 1108019656671526944) (lf 16443416757) (lf 16443416757))) (node (node (lf 86321931657349) (lf 17047486531) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424767508503) (lf 954868685662224428) (lf 65424767508503) (lf 65424767508503)) (node (lf 1108003719927611542) (lf 8707601870102859120652) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3375389) (lf 9076680886557006659632) (lf 3375389) (lf 3375389))) (node (node (lf 1269899) (lf 7822239221555506102288) (lf 1269899) (lf 1269899)) (node (lf 4094074909) (lf 918844288031883336) (lf 4094074909) (lf 4094074909)) (node (lf 106994141370981130044981282) (lf 8560172033800502018062) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3342663))) (node (node (node (lf 1646725) (lf 105563317362712) (lf 1646725) (lf 1646725)) (node (lf 15637881009) (lf 7896125281440327368728) (lf 15637881009) (lf 15637881009)) (node (lf 14027399367) (lf 138002668584992) (lf 14027399367) (lf 14027399367)) (node (lf 1067481769849749676) (lf 8707908120375079010326) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 6420178585566483398790) (lf 123156980588590) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781505959233624260750) (lf 7895981169550786134046) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027432081) (lf 1130534361507938372) (lf 14027432081) (lf 14027432081)) (node (lf 16577896681) (lf 7231952429390097743908) (lf 16577896681) (lf 16577896681))) (node (node (lf 47830836387863) (lf 6420169578360718196752) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651826838) (lf 7527091332868290822190) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810643) (lf 8560172032700990390284) (lf 1810643) (lf 1810643)) (node (lf 3260709) (lf 9076861030542101807152) (lf 3260709) (lf 3260709))) (node (node (lf 86440483642843358226989070) (lf 7896125277042280857616) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 12953575607) (lf 1144030867007111240) (lf 12953575607) (lf 12953575607)) (node (lf 1876069) (lf 891794094777696276) (lf 1876069) (lf 1876069)) (lf 3318163))))) (node (node (node (node (node (lf 548871) (lf 3211625) (lf 548871) (lf 548871)) (node (lf 122606218043535) (lf 1008923973939544080) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819292319) (lf 1144031966787190860) (lf 12819292319) (lf 12819292319)) (node (lf 7852630117) (lf 1107966880112705556) (lf 7852630117) (lf 7852630117))) (node (node (lf 900803498022584452) (lf 954852741401444376) (lf 900803498022584452) (lf 900803498022584452)) (node (lf 3154485291) (lf 1008923974476415000) (lf 3154485291) (lf 3154485291)) (node (lf 15638077641) (lf 138004682096672) (lf 15638077641) (lf 15638077641)) (node (lf 17114718443) (lf 792723697592205344) (lf 17114718443) (lf 17114718443))) (node (node (lf 26940249612303) (lf 954870335466537012) (lf 26940249612303) (lf 26940249612303)) (node (lf 3288702993) (lf 7822203200455068467230) (lf 3288702993) (lf 3288702993)) (node (lf 123709085556881) (lf 1062958374113345606) (lf 123709085556881) (lf 123709085556881)) (node (lf 135256306679992) (lf 8781478931584518651940) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 84023517438318590189256710) (lf 7822122127965194256400) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1405154423445291032) (lf 918839888777412654) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1827019) (lf 8707754992490189996044) (lf 1827019) (lf 1827019)) (node (lf 3227943) (lf 8707800052675719594040) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400995) (lf 6641539518842936737816) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 1071941932861472780) (lf 1614019) (lf 1614019)) (node (lf 7449944167) (lf 7305739396888977145876) (lf 7449944167) (lf 7449944167))) (node (node (lf 42334217707533) (lf 918820090991370268) (lf 42334217707533) (lf 42334217707533)) (node (lf 90673421184014633310388236) (lf 7822194192156302082076) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114912724082885) (lf 1130500274633703462) (lf 114912724082885) (lf 114912724082885)) (node (lf 909361) (lf 936845484885409824) (lf 909361) (lf 909361))) (node (node (lf 14026940557) (lf 116561118134339) (lf 14026940557) (lf 14026940557)) (node (lf 16308936883) (lf 123158188507166) (lf 16308936883) (lf 16308936883)) (node (lf 64327135043605) (lf 1071986464089030764) (lf 64327135043605) (lf 64327135043605)) (node (lf 9408965512754617893054) (lf 9076734923155465437220) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 7895918115861830975622) (lf 6715389541134645952528) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515701) (lf 1008906384169156660) (lf 1515701) (lf 1515701)) (node (lf 15101305045) (lf 1044913185855111182) (lf 15101305045) (lf 15101305045)) (node (lf 3391797) (lf 9076861042636729712710) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221666949) (lf 734173610343907344) (lf 13221666949) (lf 13221666949)) (node (lf 8412526040113556504708) (lf 6715398552731947221016) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412634141899923931268) (lf 792718756500865044) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781927) (lf 1071939182068498454) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552966797) (lf 900809546275553310) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709974640019669132) (lf 7379517370382741323804) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854107422429315212) (lf 1130512369932877872) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577880275) (lf 1044943972181000224) (lf 16577880275) (lf 16577880275))) (node (node (lf 29139004497941) (lf 139651400097864) (lf 29139004497941) (lf 29139004497941)) (node (lf 6936804533563976614036) (lf 7527055302971760164908) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426780905495) (lf 792710503452639244) (lf 65426780905495) (lf 65426780905495)) (node (lf 3244303) (lf 7231952435987167510576) (lf 3244303) (lf 3244303))) (node (node (lf 10268893333) (lf 1144009972527775760) (lf 10268893333) (lf 10268893333)) (node (lf 1564827) (lf 7527172402059630149686) (lf 1564827) (lf 1564827)) (node (lf 1826975) (lf 7231916388498450808846) (lf 1826975) (lf 1826975)) (lf 3547567))) (node (node (node (lf 11208417415) (lf 123156242235408) (lf 11208417415) (lf 11208417415)) (node (lf 12416589991) (lf 1144014371111223320) (lf 12416589991) (lf 12416589991)) (node (lf 57729259987013) (lf 1062934734277804054) (lf 57729259987013) (lf 57729259987013)) (node (lf 893029) (lf 8707655918795945803798) (lf 893029) (lf 893029))) (node (node (lf 9731956875) (lf 963864884029186092) (lf 9731956875) (lf 9731956875)) (node (lf 97318524510351) (lf 1144026466007744540) (lf 97318524510351) (lf 97318524510351)) (node (lf 999913480043151502) (lf 1130517868027969592) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 17114783987) (lf 7674593222366639472676) (lf 17114783987) (lf 17114783987))) (node (node (lf 99516339626117) (lf 6641512492847125954576) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730988573316399126) (lf 1008916279237083180) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 5704851481) (lf 7674638245168773726220) (lf 5704851481) (lf 5704851481)) (node (lf 3522845) (lf 9002902917461288992816) (lf 3522845) (lf 3522845))) (node (node (lf 85837127663781805736280076) (lf 918839886764146704) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12953559221) (lf 963882483328925772) (lf 12953559221) (lf 12953559221)) (node (lf 1876131) (lf 9076734911060837531662) (lf 1876131) (lf 1876131)) (lf 3244369)))) (node (node (node (node (lf 1204357) (lf 3244399) (lf 1204357) (lf 1204357)) (node (lf 999903581552459918) (lf 6346382606463792283672) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 17114325151) (lf 698136016963354636) (lf 17114325151) (lf 17114325151)) (node (lf 6778560549) (lf 7231862348601457147924) (lf 6778560549) (lf 6778560549))) (node (node (lf 9597722763) (lf 123158389784600) (lf 9597722763) (lf 9597722763)) (node (lf 11611234443) (lf 6420178592157042720796) (lf 11611234443) (lf 11611234443)) (node (lf 13758980235) (lf 792723704772952100) (lf 13758980235) (lf 13758980235)) (node (lf 140203773452463) (lf 936838887815544864) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 44532435656717) (lf 900819991971561526) (lf 44532435656717) (lf 44532435656717)) (node (lf 12953460911) (lf 7379508364282998194206) (lf 12953460911) (lf 12953460911)) (node (lf 7718232147) (lf 1130538759688732742) (lf 7718232147) (lf 7718232147)) (node (lf 16376463544) (lf 8560172045895129923620) (lf 16376463544) (lf 16376463544))) (node (node (lf 100615582834835) (lf 6346391609265000529936) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416639157) (lf 139650863054894) (lf 12416639157) (lf 12416639157)) (node (lf 2056403) (lf 9003074034455920082956) (lf 2056403) (lf 2056403)) (node (lf 3375405) (lf 8707755023276515573828) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4630618117) (lf 3441021) (lf 4630618117) (lf 4630618117)) (node (lf 55528894341157) (lf 7526983234382605828120) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 747682759824424974) (lf 1613893) (lf 1613893)) (node (lf 7449927751) (lf 7305793440084505690132) (lf 7449927751) (lf 7449927751))) (node (node (lf 81000834017446539126980612) (lf 963877533110681628) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292621) (lf 864786796436111388) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323589) (lf 1130512369261789222) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315726385) (lf 1107982273275625504) (lf 7315726385) (lf 7315726385))) (node (node (lf 1204243) (lf 117660831973462) (lf 1204243) (lf 1204243)) (node (lf 31339638579221) (lf 7896107270340352737310) (lf 31339638579221) (lf 31339638579221)) (node (lf 134705007206597) (lf 6051171644292049518604) (lf 134705007206597) (lf 134705007206597)) (node (lf 3260675) (lf 9076861023945032040484) (lf 3260675) (lf 3260675))) (node (node (lf 7896026205551422750854) (lf 7822194185559232315408) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1515673) (lf 7822320306140008218676) (lf 1515673) (lf 1515673)) (node (lf 14832803997) (lf 6493992582353198022670) (lf 14832803997) (lf 14832803997)) (node (lf 3424567) (lf 9076861061328427384936) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2617368583) (lf 878296495001272336) (lf 2617368583) (lf 2617368583)) (node (lf 10846928735012479320070) (lf 1008901984243531800) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12027736550504451858498) (lf 1130512368053829652) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1621353597059760200) (lf 6493992586751244533782) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7527046286980976582794) (lf 123156242350110) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941189349391) (lf 900825489059938332) (lf 26941189349391) (lf 26941189349391)) (node (lf 14966988999) (lf 1130531061630828592) (lf 14966988999) (lf 14966988999)) (node (lf 7852679221) (lf 1062963868517138464) (lf 7852679221) (lf 7852679221))) (node (node (lf 46732801187861) (lf 963886874261880899) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857884217955877012) (lf 7527082324569524437036) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116164759) (lf 1107962482066194444) (lf 135804116164759) (lf 135804116164759)) (node (lf 3490065) (lf 8707691961886615994416) (lf 3490065) (lf 3490065))) (node (node (lf 101165338640532) (lf 7527082309176361648144) (lf 101165338640532) (lf 101165338640532)) (node (lf 2056371) (lf 1144024268729286710) (lf 2056371) (lf 2056371)) (node (lf 15101313244) (lf 8781442890692871716878) (lf 15101313244) (lf 15101313244)) (lf 3293509))) (node (node (node (lf 1253511) (lf 734172511369134104) (lf 1253511) (lf 1253511)) (node (lf 1908903) (lf 963875883574804504) (lf 1908903) (lf 1908903)) (node (lf 5436416069) (lf 96767425511456) (lf 5436416069) (lf 5436416069)) (node (lf 7315497005) (lf 7305793441184017317910) (lf 7315497005) (lf 7315497005))) (node (node (lf 96217938911371) (lf 123156845584428) (lf 96217938911371) (lf 96217938911371)) (node (lf 131403384971407) (lf 1008923974744850460) (lf 131403384971407) (lf 131403384971407)) (node (lf 1071978770662473870) (lf 1130512371275055172) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 17114783959) (lf 7231916400593078714404) (lf 17114783959) (lf 17114783959))) (node (node (lf 7822230220957885309074) (lf 7526956208386795044880) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 135802102669463) (lf 1144026467081486380) (lf 135802102669463) (lf 135802102669463)) (node (lf 189121637711896) (lf 7231952416195958210572) (lf 189121637711896) (lf 189121637711896)) (node (lf 3473695) (lf 9002947953457562779696) (lf 3473695) (lf 3473695))) (node (node (lf 846763051944411276) (lf 139650862809104) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12685058205) (lf 139652205379668) (lf 12685058205) (lf 12685058205)) (node (lf 1892515) (lf 6051207677487115059220) (lf 1892515) (lf 1892515)) (lf 3211609)))) (node (node (node (node (lf 1204359) (lf 3506547) (lf 1204359) (lf 1204359)) (node (lf 18144022437905) (lf 864776900562878488) (lf 18144022437905) (lf 18144022437905)) (node (lf 106115624304824) (lf 792718755963994124) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443613413) (lf 8781388850795878055956) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624270987) (lf 783715955829489692) (lf 13624270987) (lf 13624270987)) (node (lf 15771984011) (lf 7822131141761518780444) (lf 15771984011) (lf 15771984011)) (node (lf 1679437) (lf 1130512369127571492) (lf 1679437) (lf 1679437)) (node (lf 7449976937) (lf 792724797103849504) (lf 7449976937) (lf 7449976937))) (node (node (lf 82209907429036952849072140) (lf 139650191876150) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 11879686289) (lf 7379517371482252951582) (lf 11879686289) (lf 11879686289)) (node (lf 16309215443) (lf 1071971070926241872) (lf 16309215443) (lf 16309215443)) (node (lf 958573) (lf 7674737337554715590692) (lf 958573) (lf 958573))) (node (node (lf 118208171548823) (lf 7379409277394614468624) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953526455) (lf 7896125293534955274286) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956932425629850) (lf 6051207674188580175886) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3359023) (lf 8707908145663846449220) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1155205) (lf 3383707) (lf 1155205) (lf 1155205)) (node (lf 88255274414894044026257412) (lf 1144001176971493400) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681115941660810297348) (lf 936833944174329870) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6912794663) (lf 8781695095570539806740) (lf 6912794663) (lf 6912794663))) (node (node (lf 95118293049483) (lf 123158389817372) (lf 95118293049483) (lf 95118293049483)) (node (lf 130304812916909) (lf 7895990175650529263644) (lf 130304812916909) (lf 130304812916909)) (node (lf 130306155323533) (lf 1130531060959739942) (lf 130306155323533) (lf 130306155323533)) (node (lf 860241) (lf 1071957873766367264) (lf 860241) (lf 860241))) (node (node (lf 12013707411) (lf 15033983168) (lf 12013707411) (lf 12013707411)) (node (lf 64325255864357) (lf 1144026466141962270) (lf 64325255864357) (lf 64325255864357)) (node (lf 990909030104334484) (lf 666609712812425228) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3350935) (lf 8560081975002093977638) (lf 3350935) (lf 3350935))) (node (node (lf 31338296188951) (lf 6641611572038928285712) (lf 31338296188951) (lf 31338296188951)) (node (lf 11584834534455200006170) (lf 1144026467618357300) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 15101321431) (lf 7674584203072756809742) (lf 15101321431) (lf 15101321431)) (lf 3277113))) (node (node (node (lf 4765048839) (lf 105564056190992) (lf 4765048839) (lf 4765048839)) (node (lf 88859811120685952352403462) (lf 7896017195049270280216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14430052551) (lf 137998775877654) (lf 14430052551) (lf 14430052551)) (node (lf 1908937) (lf 7674584207470803320854) (lf 1908937) (lf 1908937))) (node (node (lf 25840603766799) (lf 783720904101576748) (lf 25840603766799) (lf 25840603766799)) (node (lf 25841409253391) (lf 123158188490780) (lf 25841409253391) (lf 25841409253391)) (node (lf 16040681671) (lf 1071953478740197424) (lf 16040681671) (lf 16040681671)) (node (lf 16443662517) (lf 1108013059601661984) (lf 16443662517) (lf 16443662517))) (node (node (lf 117108257235091) (lf 139652204494915) (lf 117108257235091) (lf 117108257235091)) (node (lf 65424767508531) (lf 7379517379178834346028) (lf 65424767508531) (lf 65424767508531)) (node (lf 1108007568553951430) (lf 7305649320498383061004) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3277079) (lf 8707746005082144538672) (lf 3277079) (lf 3277079))) (node (node (lf 1286299) (lf 1144013271062708240) (lf 1286299) (lf 1286299)) (node (lf 9224227824150015983770) (lf 1008923976489680950) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 843877) (lf 8707691943194918322190) (lf 843877) (lf 843877)) (lf 3227975))) (node (node (node (lf 1187973) (lf 783715955561054232) (lf 1187973) (lf 1187973)) (node (lf 15637880997) (lf 7896107267041817853976) (lf 15637880997) (lf 15637880997)) (node (lf 12101532530700077023300) (lf 107762541953056) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 130307833233580) (lf 8560181045397803286550) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10671480967) (lf 900815593925050414) (lf 10671480967) (lf 10671480967)) (node (lf 8781442908838841073806) (lf 7379472335485979164702) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5436416017) (lf 1062957274601717828) (lf 5436416017) (lf 5436416017)) (node (lf 16577650871) (lf 8781442902787499622436) (lf 16577650871) (lf 16577650871))) (node (node (lf 1237015) (lf 1143997877899690000) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 1144013273075974190) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 614427) (lf 9002839847275296391180) (lf 614427) (lf 614427)) (node (lf 3178789) (lf 9003056039848619868208) (lf 3178789) (lf 3178789))) (node (node (lf 8117414155484147122316) (lf 1008916277358034960) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228309039) (lf 1008918480139419720) (lf 4228309039) (lf 4228309039)) (node (lf 1990851) (lf 792714901499150356) (lf 1990851) (lf 1990851)) (lf 3359067)))) (node (node (node (node (lf 1335435) (lf 3309943) (lf 1335435) (lf 1335435)) (node (lf 303139) (lf 7895909108658213191704) (lf 303139) (lf 303139)) (node (lf 565315) (lf 936833944040112140) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 7674638249566820237332) (lf 16443547813) (lf 16443547813))) (node (node (lf 24740957888523) (lf 107215269888028) (lf 24740957888523) (lf 24740957888523)) (node (lf 59926672416805) (lf 6641602571436743295004) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928551661581) (lf 1130531060825522212) (lf 59928551661581) (lf 59928551661581)) (node (lf 909417) (lf 1107976775717404704) (lf 909417) (lf 909417))) (node (node (lf 97316511015053) (lf 112163072270412) (lf 97316511015053) (lf 97316511015053)) (node (lf 1466419) (lf 900825489194156062) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 1071984265065775208) (lf 1744981) (lf 1744981)) (node (lf 1148555360443678942) (lf 8560226089090658467876) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 118209782145171) (lf 1008893187613507600) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953526453) (lf 1144031964773924910) (lf 12953526453) (lf 12953526453)) (node (lf 6241820701) (lf 792711602964267022) (lf 6241820701) (lf 6241820701)) (node (lf 3506479) (lf 8560226107782356140102) (lf 3506479) (lf 3506479)))) (node (node (node (lf 10000375941) (lf 684626312694005776) (lf 10000375941) (lf 10000375941)) (node (lf 12148056197) (lf 7527046284777389129752) (lf 12148056197) (lf 12148056197)) (node (lf 117111747289221) (lf 1071941932995690510) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577847527) (lf 828744798566613014) (lf 16577847527) (lf 16577847527))) (node (node (lf 112710479126669) (lf 783715955963707422) (lf 112710479126669) (lf 112710479126669)) (node (lf 6936768500368374268044) (lf 7379508363183486566428) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854109071898132676) (lf 1130504673351368752) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13577299093589848621104) (lf 1062957271447273504) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 7748434236364146507923) (lf 918844286085726280) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025196665124454420) (lf 1008923974879068190) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1761367) (lf 6051207673089068548108) (lf 1761367) (lf 1761367)) (node (lf 3195149) (lf 7674737338654227218470) (lf 3195149) (lf 3195149))) (node (node (lf 2214797333) (lf 7527055287578597376016) (lf 2214797333) (lf 2214797333)) (node (lf 1548443) (lf 918839889314283574) (lf 1548443) (lf 1548443)) (node (lf 1827031) (lf 6494001589552452780046) (lf 1827031) (lf 1827031)) (lf 3440955))) (node (node (node (lf 1630343) (lf 900827137522073616) (lf 1630343) (lf 1630343)) (node (lf 15503646887) (lf 7379517368183718068248) (lf 15503646887) (lf 15503646887)) (node (lf 8486466154191170060422) (lf 1130511268676403222) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943819) (lf 6789194535126662774806) (lf 16040943819) (lf 16040943819))) (node (node (lf 9961448974183116652550) (lf 900814494413422636) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 91277957943850287122169894) (lf 7896107269240841109532) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14966907023) (lf 1130538758212337712) (lf 14966907023) (lf 14966907023)) (node (lf 1103514964915290292) (lf 6494001601647080685604) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 99516339658901) (lf 5756068777307456864272) (lf 99516339658901) (lf 99516339658901)) (node (lf 30239992635415) (lf 123158188621868) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108007568553853078) (lf 7674593209172499939340) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3391773) (lf 7674737344151785357360) (lf 3391773) (lf 3391773))) (node (node (lf 1286173) (lf 7896026197850478526480) (lf 1286173) (lf 1286173)) (node (lf 499765) (lf 963880284305670216) (lf 499765) (lf 499765)) (node (lf 1892581) (lf 8781532962685419290638) (lf 1892581) (lf 1892581)) (lf 3408201))) (node (node (node (lf 1253521) (lf 107215269855256) (lf 1253521) (lf 1253521)) (node (lf 1908913) (lf 1008918476918194200) (lf 1908913) (lf 1908913)) (node (lf 15638012103) (lf 127553751547936) (lf 15638012103) (lf 15638012103)) (node (lf 130307430383788) (lf 8781695096670051434518) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1187857) (lf 123158389964846) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 1008900885134540830) (lf 1450033) (lf 1450033)) (node (lf 15101206729) (lf 936857584546742342) (lf 15101206729) (lf 15101206729)) (node (lf 16577896633) (lf 7305739405685070168100) (lf 16577896633) (lf 16577896633))) (node (node (lf 47832447000599) (lf 6641530507245635469328) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653868811560468630) (lf 7896026214343152943150) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810635) (lf 8707745985290935238668) (lf 1810635) (lf 1810635)) (node (lf 3309861) (lf 7305793459875714990136) (lf 3309861) (lf 3309861))) (node (node (lf 86441664369572614550798358) (lf 1144026465202438160) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953575599) (lf 1008923977697640520) (lf 12953575599) (lf 12953575599)) (node (lf 7315726437) (lf 1044916484389994516) (lf 7315726437) (lf 7315726437)) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p28647 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x41561f4831520aa0eac385841305060ff485cc2252167191c130501382b60c54241807d0106404c858c5a920d542ae1ff8fe304da0bd2809c3e9202641aa82ac3ff20a9404e21385ab0b4e429425c86212171146e2bd851a82b7120c0ad8e2508f216e428d85cc82b701f404280730906121423c815b0af6389428dc57f09c9056e20e83f11f82430c0eb89332176109c0fa8fb5016e009c28d815b026a04e422585df217a08342ac8407081e1bec3824e258906109c039807d010a38942fa85e1216242ac20e81d71f820fc422585af03ea3ed405b9012a157109c85285cd2156162c7e083f11f7e02dc7da90130895429621390a4a163389432d86610bc2120c213807300fa021418a83e905820b1413a841308023fc4860906b214b169c2d4844a9fe302dc85f4e2588f2120c039807d010602147f88e25062a403e1d5841a9c4b174c213841d217624cc0eb8fc107e2430c80783cb078a0a3c851828d218a42fc2bd90b1041e083425c90b3026a0abc1a78a7117562e345f690b51c49403e1f88fc103ae18fc21390a50af6160485884b90896188416382c1016e0c2c01386950e3a403c10650a587e23f0486181d70c7e109c0fa8fb5214a02dc203871d004e04d409c851b0b8e156437d50c5878a0ef41e890a3218a107485d8fb5026a431e2e3820c9fe3120c2e9848500fa02147f8841d1f820fc48618704a14b075c1f881f5016e3ed401390a5026a0f5c2c4820ca18b0ef41e285d5862a10622e9c5d50af6174a3d7c8230f5d3896182814b1c49146e21385e30a36112c2d7815b0a71430e213861d089616bc2998fb4a183430451082151469430610b8219153542fe31084271f82112c85f85af1f6942fe2138621206a056c22550bd8b8e42ee5388217164d42e616082c9051e032a85bc40b2015423e8478804a16b2fb43698baaa167160c2bd82c7078a428c831820d026a07ba858c5af0b4e1072857c1d703e942b61d58412a1572a4420e85bd0b992a465488a17042a28aa548c21704322a42854c08f0195429e0ee81d70195429605b8fb5026e009a851c227051e009a850c35b04a9427e1ff84128e571cac84ec7d308a1426e00c85faa13318dc228c42108a1425e2c584e6a12b108402b8452a127089432185faa1230164831508f8e561f4c22847a590361e92846cfcf1009422e14682f2a11300f422450878bf61c4c3638596a10b011c2244435883e10d2841c421089d420641287d2a0ff160c2ca84c0a0fb087c119507b821a044c6c4507980b6021a83bc05900be139a83ac97312d2060c4b05073883e180c2388434a0e31d043bd506f837e148c541506d891a1302835c5b90b9941a619a8605006208d2833c60308e6193a832c3870f0620943d95063851a025407e40d3826a05b2067c5c9081e1c92006c0cf001a034a0cac407032941862d6843b09811be638885c10df21c8a82fc1d307f205ec0ff505d8806416e38886e70e4541660ec820ca0af16ec8295055851a0c3417c50538e22100c3925051880610045a1441d94e2086456b417589221c542e286870e4a0f14331416f82de003c0ba441b883a0ee420d504f808e1112826c51909a61562254c09309520332825c7110dce1c8c2c286ca9fc70c347f15049881a1c9a823c60504651cc639887b70711409e81383888e43102439050458a5e165a813c7b30f6e1cac398881910121b942ec864e800f001c0009026a0871b74385447b885211ec31e845ea0830c8c1bb503f808e05c281ed02d0f6940ee4128804a047075c8115039826a06aa393c7110e4d40de40887b6a06b109c1118049004d40ce28885968973186425c844aa06316b42cb4c41a062193a267c4cb099e15342cb4c3f988230fc2cb5031a05a201a817c6210092111a3e7c7fd0f9d40b64138778a05701141a281708f03203411987378e6e1e02814c1dd0131409e301864f1fde10da812c8110fe1408e2cb83c103ed40862d4848d09f6130280fc4d309a20be280ec71104c2190c3238726a03708941305019826a069280bc5050b993efe2d58fbea02b0fc40f9501382b6009a0f9c5af03e540462d68536a01f04ec1eb500d8752400a805c5c703b203ec107500983ae3fea803c7110b8a1a4c3925005844a1924130500387d2105a800c7cd0e83206c3a04ff983ae3fe23a9c8110ea53ffe2d484c09ffb209c3e547eb906e1faa3c8c82d0f213fee2d88ff987d607d27fbc30f08293fd63e787fd0efd3f062d88fc09fe71ea441187609fe30eac32b870c8e431c443904fef8f96209c4034fed8cb619da7f5c30f1fc13fa63d48823105d3f9e14682f490273ef441947398e72204a7f2c9f9042a2cca7f1c3e908253f861d484128ebf089c11483d68e9f20b43af473b8e761d3a7efc23907da0afa42ec13d04191e9e41687a6885710ac21685968487217c42e8026818b031412182c69fbb19ac1544fdb83a216940f24fd987de057c7da4fd783ea07c41f781709fab0c841b2419583b206541064fd38c3a11227e8c7771f9f20943c1479d902a1e723cbc8370f2d3f3609a80269f9707641074fc98a2214e2415c82d10551da641b87688ee31ffc3b84fc7873e3f161f384129f870fb41604fc183ae031c7dfc3f103e93ef639d87649f77074405181e71f73045c7dbc75f105a1d2a0f9c1d702c207ca7dac1d703e5) (q (ReplayFast.packedGroup 6 0x43ee01f80caa1f31b9c2fd50f78ffa207a842c51f2109428631a90a0a1eb196c33c41c9839240e2879c2d31de543c62aa8e56a10b14842928f0d210a384a877c74f0ed543b60fd8e8ea1d7088431b8254a1d30b4412950e78fb6437412950e58f8a1f7484c4633884218cc2a08452a1c7103c2e49058a1c31b0437242af856a0abc1eb50df9ffa1f526bbc34302e1061611081b706b206146bb8254a1bb1ff43c550db8be21a5286cc5ff0c9d435e8408804a1ab0b4c12950d3883e182c2908436a1131a8c779455f885211e4844455d8aba16142af481980d619242148479007a117c2df8819038e07342ad851108921854385481980d6192423c842908be3c947098819039609bc38548198b7e14fc01e81b11e4e395c1368f0110323c7c30a844921a314442ad48198c521b0419c835d0dca206441287b3070d433e362861d0bf5433620f860308e6419c40388270f96071c70980332197148c21b50b5a15642d40c450c381ce04b285fcf01217b06dc7474fd3884e3f4a85acd3b0fb142c62a18a76a15718cc2a3845286fb191402f845e86f70dec1e1837ca14b00dc08e90be830f01340fd8186a0d3087c83450558442363a803c1ab0352003c075808681b70884168825301b63ea63c38e3590361d1a6f6c00f001606926c7c62d00a609520d9c221026206cc1ac8255031235de3c48d3b90221d5a5a8c50320d50d4637786f103510d361a883bb069929fe2df84570aad28e62d387938b6e17320d6c40d200d06a60d6801703511e0637887208ef31234273467f8cfe37e40dd8dec8cff07040da8e3e8cf704d40b545e18cfe178433d46ad906207b640a879282b707c409a8fd6813313b4272809701f9024e039807d01060214241848508f2056c0498b5104f609c413485d307820efc1dc809907d60f9c86081ed0d5a07ac39180cf0c7e109c387905d0dde1bc430e86df035614bc011885d0cbe17ea356c5c7218107b686390c083d72a2c10c8af281330efc1dc90bb218e10741f7893321760efc1de83b9084e11840f686ad026a009c0f580990b0e083a0f5c20703d51ab620e842703e216bc2d884b9089617f430e86ad021e42d46bb8a7f1b1d1ab63568d3b0ef228e43c0864e94733c7c7c28fa91c6a0cd41518a389acf18ac32741ed883a24cc85d83c1077e0ee421381ed217a359c1074f6f850e0b8a5a8c09302b61214241807300fa020c0429055201e42ec2e38b509e7f18841234d6d86e60dbc1414b51883a0fbc49990bb07820efc1dc842720b2083c0f58b5103da359e0478027019a12ac42e4b51883a109c0f885af0b6212e4225861d0c423cfc5a8810f216a35b25a8cd671c3e3dbc7b68ef30a4a0cec1518b5083d7109c09a81eb012e009a0f5c3ef07820efc0f5817120f714b42cb50558906174a828d0a520d53fc607880269f0f023c85880cc9e7f044c7f84261880e102c13040938906174c0494d8d90f6085c4604d83880a0dd26b8c5f9004d12ee09a81a685cf177c2f0869483eb186425e867e8127056c23c8485090601cc03e8083010a024c13d827104d207d417380c9083a43040ee808f1b050b9e0fa842703ae35c479f830f081624cc82a8d8d03ae109c04782e7019a009c1eb84bb026e3ed279fcd41063938a60e18a709b1b083c82a857b2155360e20085c7041d35c66b890bb08062a2c10b90509ae7035c5144d71882e42ea0fac4611ae243040eb81f49ae311840ec81f5083a350620084169a77070c0df8e288d5b35646c48d711a76087c3028781188241a2106c6191fd907d621381ef03ea16bc2d884b9089617f4106810f1a82043c3568d611b0e35a631680571abf193c395c72b100935066b98d8d14ff070c521866f14fd08366a08d89041a3e126a0c7810c9e201441287830fa61de46ac8d831ae2357c10f842100ae0954229835306b214fc81c8d408ef31de41068f868f0318ac3168f3e8ef3201c4138779046608347804233843e00b41518232841b070c52180a714fd024e23c84850906109c03e808508c2024c6b481d9041a41ec0fa85af0b6212e422585fd0c421e02106c20d20f7404c20e420d83b207d42d8810f022607640f781f5218615ec2d78d6d041a42d41d3870e841b07642008fc7041a3fee09a81709ad3109c85d90c103ae3fec0fa85af0972112c2fe86210f02043c0898d6b0d5a35a23c0cff11ace3db47b58f5f1de618ac327821f054600b43c04ff1821a41ec3578d8a8127056c23c848300e601f404180851fe2403c049857b0afe12ec066808f09cd024e85d841d07920f1c1e18fb5219a007405c80932186433c29690caa19f109c22581710c420e9c1a450cda17624cc1e483c7084e033401384ab0272432e2e38596a193023c07e50c58b7e165a7f8c15b090a01cc03e8083010a42b420e8933217607647f8857b0976083c85fc08f01993fc621390552156023c066802709563fc2855c1d90412083c2e1875f084e3ed409a8027035602e4048839b21860f5c1b8870aa0ab075c2c085891f6a083410781351c4b023c013415b82b60c541f48e25202710048564ff18b8e21760ec885d0b2d3896809815b07d20c5403e8085218238947e081d7084e07bc0fa85310972112c31082c89c4b01f40ad83e9010a404c8608fc12186389424280731fe202dc82a831500e6020c83190ab01f9) (ReplayFast.packedGroup 6 0x18ac64c8083012643f486c8d591e42078425c815b12bd451e850908da11a193a8a2c6030c56357a3f9c4210fe5450e1128261041145063518f228eab3a3c0bb8c991b6e041c0fd89e50eaa265a863c22504be0964863513f8b7e156a89ec0df0116356289dc48d09c91fa641687e8a197107c30190caa273180479386ff1e4944a6210912883eb0ae40fa50c7a1920984863507b8272165a298c53120f544ce025864f21b218047908f25219e196c899513784420b6c1295135883e10da133d08504ce3bca899c69f1e4544461108254a1ff08843169110a1fb010c87f50e7844243f416d90e6a263019c1128373216543fe213804b0c56359c86c85fd21fe3c82897c62b08a144ae025906722563c32896c0f3004d44ae02586a30c9e3c8c300868b219e3c92894c54308a5435611090d4a21f18b487250f38c02359a842c6b9009541267f78d669e3f196c33a48038d264122025cf1f0502012a2a9c131036a0622276c78d0bba1f144014081885201a42aa845e80973c7c32a85531dce421479386351e02012c78f863d01021184214805f08be43c411084ed1c2600e4891910f04aa0944029804f1cae36dc0e384e1010e3c8c09090f2a247446c78044ed8aa63b9c8428f270c6a012c04084611e3e18f4214805f08be3c0487882210382443c12a8251009e36dc2708f2305a613b2887cf010aa63b9c0258f1f0c7a0204230842900be117c87890eca1eb014c0d95085809610a404084611e3e1bf479290851e0218f402f845f0aaa395c0dd85531dce014c878853f044243d43188f2309c236dc13f8ef305a243b41274ba59e4a3c04709834d0a760ce45d250f58376014c11082550f1a1f143fa85688aa709bc78f404b9e3e3c5c21085530096016c02e8e571dce18dc87a8f010e021c0c7938f250a860d8436086e5221e2072890c1fb01c143d62a9805d1dce016c72b90f51e2d154e78f82811e2e3c7c13f808108ca3c342138f1f0c2a118401e84491e0209bc77380570c6e154c793854106b642843c687830f8a209441087b30dca1b0479285331c2607041c445539e023c7c04084651e1a18542308427007a111c224826f1dce43d472b85ad0dfa448429681c7026a326c64c912306a606ac2a99125891a165a891c05721d61e0c41287b322360e22890cf011e4a384c29c834d067216142e5841b175513b613f8ef289d313a42c384eca22b0d6c83290a0a21f20443ec8454a1ef20943a2480f9036203a87ac05706b206ec2ec90ed8f0620943d98388a1d303fc0818087006e3562487c5bb0ba11eee41b87bb076d0206040805f0102012c78f8f17121e016c02e8e571dce18dc38087031e4e3c942a186330d820d8487b4d83945a360c52542e985d20f5a872c22121d142d60bf84529b07102c104490f9e2e10840258f0100b6017402c8e571dce36dc1ac86370376150c22987d910221d5c876818a903f184487a47f38a8e0d7485a4755880208222ecc35921d5020678f80810fe60a0431e842908fe117c29f80ff1e021d542aa8f27103e021c137803d00723b9c7868e1321e218d420f81c10bb1207e78087550c7a10a423f845f03360644747863d085211fc22f826f04fe01ec7738ef321e20434083890f103d1d56780863d085211fc22f853f01fe395c0dd826f1b063b9c043888321e2014c01e80391e1a384c3aa85d70365360e7808e57037618f4214847f08be14fc137827f00f63b9c77990f11d1e395c7738053044210a407f810d020e35646db808f09c23c8c169863104a61e2440887570312062c09781f9004e43241148d83121d389601c80868fe7020478f82810fe603fc13f8ef31c4a430e32b8086a08b100c7e34e25806e35640868e8e8fe73c5c04287f2903f35647128db68fe7448c72b81c71e0209bc773910d22563c9a0cfc05721ca43aa040cf1f01020a04780863d085211fc22f865504de09fc77390f10fe6155479386352252067c09a8039010e3a3c0e18881222a430c013419f8aaa3c9c2a68f010b7e14fc2148c9b1932384c0e0896d1102220c8908a5f00ee17640cf8f0d004e157c24990448fe709bc7808e570a7a276403f90bd14bd14f637b837a81033c7c1408657010114ee29d857d0a79176629180330ad61fbc3f988270ffa1f2c40f84370bb21b92040cf17224a3c04040827f2236106c534510d80ae443a872d0e50f19020678081b1038e384c1378ee7221a3c9c37e912b0ba63c941a6808106722752886c057221944ae7098f010dfa174c792834d06722ec2894c27f00fe449e20d89e4a24b395c78b912384de3b9c780910186b218dc02a84210a86440422951219c263c04792834d0672295288fce13037e3a3a88ec427089106f601c8e13037a3a3a88dc1c31d1d437686e8452a23316bc0f851178b1a161c2ab51159de63b9c4b68a69023a36dc1688a4b07fe104c889c3bd05e51d560198523026210dc0c487c9104a1d52888c35904a943fe25e844aa157109c02190fe8bb7176c2ec85d70a8e42ac1ae90f78fb643dc372510f8c664374850510d8c661504885c7d3104a1fb42b65109891a13aa850c221214143c61ad835921e23c9a1b5c7cb0a46209c3f7856e86d30da41b582aea18f431c86451078a2a165a882c5ed0bde009a881c42106c242ac880d0eb21bb43743ed50ff897a111a87ec62f08a1))) (q (q (ReplayFast.packedGroup 6 0x13c0d981cb009618b4107805b04ab09541a984b91e1a11cc8338fef100a09ec70988251de640643a282d121d207e407044b984f635da12ac4b9009618b41108c991936395c3c682548a9706cc2aa8f270aa214fc0258ee70c5a016c326838121e220840278db70a96356401e80391e1a384c6c7c4731fdd356604381210505152e0d985510aaa32640258c9b1ab214bc78684730a9535661c0804b0c9a1c2a410c04b097218b464c8c9b228e42843c6c4730f1a3c343e2852f1042363a5d2c1b300b610a422f86411e46012c3a3c27b2111038e02581b300b6013c16d90a10f0e206c3a386a31de63c84043800f006e069c6ac81f90116038a3dcc20f0366016c214845f0c823c8c34f804a897332640258c9b0c02180c792852f1e19083e21481b300b6326425c8ee7044a19243dc8039026a071c0138457097609842e380f1041d1fbe33d85af02e11ee625c8ee70c921ee402584791e1a1184709852304ce1f2c41387ef0ad614fc7f78f0d1c26148c0d9804b0c52189c7938f2304da44c41b98693174a1b1437d4f2181fe049489e4437836604d401c804b0c06107c21b44b988c211e4786854b009618b43dc8603085206cc02d8c991936115c25c8039026a12ec0d584071cae013c0038db70a3e03c40698171004e0fbc3af4e578c5a088484682548973118423c8f0d009618b425c47b98f063b9c0d98353010a016c8028649044a115c0d4826120151e0e23c8f0d08c2115c025862d06a606cc02d854b035604d425c454b809618b40d981c709733fbc70941b39cae1e0c78090bd0366395c02584b900aa013478b8db704d24152164c08701ce009a161c2c3077a0b2225cc54b1e4236dc64d8c9902b61e0c25c84610366192402e842908be16fc02584731e1a14bc3dc8e570c9a3a3c8a181fb14521bdc38550278afe13aa790c1b3009609a4779902702b51ee60ad81b30c9201743c184b908c210a422f853f1e02395c2a58f211b6e3a3c3acc1fb03161d643fe87b9071114be01e84290c3a157c223852f0a564492790c7830972012c2398f0d02b606cc324805d0852118422f85bf1932326c26c84e11e4642ac70985310abe186434b8f208a971e0c25c804b08e63c340ad81b30c920174214846108be16fc7808e5706ba3c9c134854b1aef35dc77950ab8f0640c60a081ce9aef00f42148c990096326c35786a31e423c8c30c84d70abe40c4223478384da06ce0d98782886f10dc869851f1aee3c92849c12101f94156779902789c245026c7d0e11e4920360dd83888f07395c7738f0106b2012c82a8783104a1ecc85f83888973395c0ad842900963c040dd84b91dce088431683591b1e1e343e287f5101a419c3278f0d0bfa11e42af851f0ad614fc2a2837d1e4d12e613484b88eab1bdc2ad44b982b6192472b8f010376012c02f84291de612e4849845f0a7e1d54793862906ba409a3aac64900be10a422f804b0dee401403f914105e21d52849c08509733c0472b81bb0ba6106c53842678066432a0adc15b223e424c72b804b02b606c464c8039026a099c2fe86010bfe180c7928f211e1a14cc213816d089612e425e8fd684cf424c72b813500b6012c78b846d04ce056c0d88756a13b15ec81dc57f09cd1d5e31587572076359a849c04b1e2e11b4133815b03761f4c88191391e01423e30c90aa8fa7088431584211ace201441287830fa642d412a47658eca0edc3ff87c284cf3b9c133912302b54216196817083eb1f143c6415b82b607d478b81c71cae150c025846d0c561084885845283eb06cc0fa45db8afa155a0fac5db00963c5c236862b08423c040fa8e570a86437487f41f59e2e012c23685db02b600e43158c9900b604d48428ef30eae2094402906721e643647868f251e42109c0fa853309723f5c0694757844210843c187d30eae0952842c04b0bb6092432687f385fe0a0a3abc4530c670d4c29f81aa8bb73b9c1368f1702b63c043198e570eae012c315842108da150c22987db0ffa202c11287f30d46419c6b380251e463c342ed864322663c9a319cf17026a18cc3ed87fd10161d5c3f9c04b08da18ac8338d6721e643643518f0d0bfa3c947908f23084e14cc32d903f0dae424a319c05d009611b4315842108a618cc29f8f2706e606aa247c03900b6021c09a80d3004e02fc2d8848f09891d5e1348ef28e571234262415b82b606ce13d90851de5056e78b815b00963c042368e13010a06cc79290f3067220242a9c8110f6e0e2a0d9c04b0c56384c2368fef1e1a00f4213861d0892154c8558f21036643622a9ce8f1c2632646ac911903c2174c57041b3809611b4315872a82b73c04709804b0c56154c773815b1cae150c0d9415b809618ac709846d1fde3c343ab88250fda201432785fd02b6147c2b7415b807a109c0ad84488eaf012c315909c8aa7012c780846d1c2618ac210822500ba1fcc7938647211e395c2a184530fb61f4c3ec87fd104a204440587ed0eae15ac2a9852306a63c34859842704d244ac779508f9c263c043f98f270c8e0894025846d0c56108489882691de63fbc7868427211e44aa87ec4270d8a433c34486fa9fdf00cc8338fef21951fce025846d0a8218cc3ed87d30ffa209440587ed0ad6147c29285231e4a3c3430e8427007a112487e8e5702621fca87ec51f02b73a3c01e84270096) (ReplayFast.packedGroup 6 0x3ba46ad8f2b03c20b6c50840b180b601fc058804b0fce0e040ad82830fc21fe405c846913ed056e02587e7070218f43fc841b13d902c612a807f038e06c402d827f04d2012c05887f9017206cc23487f713ee04246d68d931b72083c6d940b18852117c2f78641004e124c27585c7016206ba05cc04b0ff23c646da84750ff902c61a9804b070210a422f80810c4a17bc2ef86410162009c249902909d616142bd85b9017214dc0ad8e151b723c3c29181091405056e23a815b13ee363c0848d928173423c22380b90fe211d4795869b1e511fc64fb8b3109d30854570425580fe071c02d8023027a063c12a804b0fce13a413787e10ff227dc3f7c47508d23c623f0c64908bd13a602587e707020a0c31e84e90ff2281c4fb856108de11a45018f0b0fc2195429c85ad088d1f9e08481131b5d1f866da8ef11dca042416889e1138a0d6c3f38f1c8c7b18f422f4255831e063403f81c7009609fc13487f104aa38247078d931c2a013c3018471021227dc3f087f90102386212ac05b0096095422684690ff227dc0848dad1b7236cc31b8d8e84ab012c12a87fb1e1e11bc3f74255809611d412a87ef08be02043128d8f1e2a0d6c77147f184d209fc0c7818d00fe06c402587f1089a06cc3fc87f68ffb04244fb47f788d227dc3ec81091b711f6631584510fb2420481288050ade359c28f85fd22391fc602d87f10ff6012c23a87f68ff73ba478c835b01023cb23fbc04b0fee36d408489f70ff341ac2dc903a8fef016c22f85df0c82111c2af848d0b5a13ac83585c518051fc602587ef08ea36e478c810908be27842ef90508fdf2f3458b89d920d608542d58ac68eb301343ac448f838e123a3f3c63f21f90616316818481b7013c06d47e583ae3f5a3f1c3e11f751f8631691468fb718bc87347cb844a40723e3c3e31fb9038e21380e28f8b11b487947c3884e433a2ecc0570bb11f0610f904683cb07440f241fd83a607f2100c1d3040108de10f82368463087c1184235843e08d20f3c1d103cd07a60e881e883c707440f14433883e10ca21cc41f0871080e0e9820283ff074c0ff42578442095a127c221049d114e210845284a7088412942518442094222ac42108a9099e23982668ecf1f1c3b347bf8ffe1f92392c7c50e491cce3fe87328f7b1ff43ed47438ffa1d0a3dcc8150fc51d3640a874c8f53208c3d44747905a1d1a397c82d0e5d1ede41687e08ea320dc3a84133906e04ca3d5c8370f551e36408881c8f07206c3f3473f904e1cfa394c8250e511b0e40b86c28bbb20042ee45798ff615e23a8c7f70af11d1e3fc8578876f1f0c1db47458f7e0eda39ac7c1076d1cbe3de83b682671d4409940098e5e0022396c72d00111ca639480088e671ccc00447258e6a0022391c1d722311c7e02b90ea86fb10a41be4261844a098237cc2231e7d08ce30482328d97015c84c4663884e413a2b5c3ff1fc5152e0eb8fbe827f076c09f452f8e261b2a14cc227053114ae388871e8a3b1c4439144e38e221c920f7c1d703dd07c60eb81f083ef075c0fb42478446091a222c4270889112e213844a89731c54331445f8852117a195c2290655113e216851c84170764105421183b20842104c1d90411111e21384468887109c22144498b8a200a040c645010110de20486f8819f1c44067436d80d64012164c427205d09567728f0b041f18b46c741b380a2015c6d6415b9b663b8c789804f05b60884876825281c712c422340b187960f141bb404b836602c478b815b00ae3b9c1368f0104d2020c025864d0912038c74781c30126106c4b541b3841e16fc29f81b301623c5c0ad80511b6e015c77382691de6012c315842108da113c3ed87fd1016359c83386a30bfa3c347918427007a0bc422491310a22155a107c0e301623c5c0ad80511b6e06cc02d9007036602c478b815b00ae3b9c1b98f2706da3c04071804b08da150488d8a76837b063401340e3810a012c0588f1702b6015c77381b303963c040e38e130c5611b47f78f0d007a109c0d88c99193609a477981bd10221edc1c583391e4a18742238449091a16b429580e30b2d06f60588f1702b6015c77381b3009611b40288db70c5610843ec844f0d4615047918f2705e244c2071c0b11e2e056c02580511b6e138c8a040b1816209b40de8f008163012c07184791e1a180c2308ee70c5a02c40d88fef20ce384c40388270f9606f4780843700021e0c72b41bda23602c2071cee701c63c0402581bd09c21d1c79141bd809618b405881b10366016c6db804f174a14fc2a685550aa2095479340e39dce02c40d884290366016c025864d0702152c1be845f1e4e190479180e31b6e06f46ac40b1841e10a40d9805b009612e4112864901023c9c31480b10e8a14bc78684731fde384c01c8135059102c6025820f036612e432480811e4e18a402d842908be14fc11287450a5e3c3423990671fde20241348e13102200e409a87f1010e009c2b5851f01a602c4096452f841e06cc324808100b610a422f855104da012c3268c99193614bc3854745809606cc32480811e4e18a402d842908be154464c8c9b219a3c34297881881cb039401344b980963b9c316820f0366326464d87b90a7e15342aa85511e4e152c78081cb0e8a36dc26c859709723c342398fef074e384c01c81350fdd12e610784b88e8b)) (q (ReplayFast.packedGroup 6 0x35dc0704d538212042c7434823836e07ec514481b8b0e174240ac62d0c6e3c623f7c96902fa277a3b9c2d1102912ae72c86a11cb502e602584ab0172364a255c05d0fc209bc3f740b9815a12ac02580b101720a043f740b9817200f402f863d08be021c7838e190c4a03fc13d8db71c2607ec40d44ab809602c405684ab1e363c5c4118f151aa611a40fd8109036e0134772821b06b20b443b98fcf049d3c56025827f0fdd28a64b08209080225aa255c05f06fa18f41bd8f071c3212ac1ac881b1e0a06dc0fd8a289dfb09bc6dc82690d7636ba779d1011b61397672a8e8d1dfe3b9408481fb06b237be4cb8def13b1393608481fb1f51384674491011d091fee1f58fb4815b1fec7088db50162365c2a180ad1e2938a60288e291c99394e72c86bb1c9d38463fd80ad016201fc7084e3b9c9a013c72a8e299006393a708c04b0ff227dc0848db317fd36ee7798f0106b236ea6f7c407041136ee7848f010c5a013c888878b0f7a1b2c72a81fb1d1936ce79f8e8c97971a846dd482d9dfa38346c78f028ff702c40568bcb00be06cc3f0863d06fa012c3fd8f05075e20b2410cf0903f62082056c04b0172012c0568d939e4a017c31e8e289aa711a477844ab88ea3c0a056c0b1009602b44118f17021207ec2554d2f844a009a255c0b11e0a1fe403f899e815b02b401b80b10096017c1be863d0366117c78285df088e12ac27585b910363c1c0fd84751e5a151459f47cd9aa62072056ce110162012c05c80ad1a5e36cc6cb8bcb1b6a01542a187cd1b72012c05c8fd28f9b00bc315881d21be114a056c04b015a384405c8fba815b012c08780ad1c2202e43fc8fbe8f07126c27cc02f103a13e43c187cc815b012c70880b90162017c1be87e1036602b269fc35900fe2762056c04b021e1fec78280ad039a20b61bd8d931a7e056c4164d3f9cba39341ad8bcc815b02b4026815b1d2237d47458d451d0a099c098802b083e022c1108d5282b707ec59840ad9a7e39646f78e3b1ca6022c133802b0936400405640b98172017c31e815a9fa702c46cb8f231b6a150c78ac7f917fd2f2e6cb805f06fa1f846de8dad06c215145e5839d06f5384678a8e111f77012c0878f230ff209fc09689f69c7734fc7dd8e3a9e2b3c543fc8fd29faf16f41054fd38096043c7088fbf80fe27da7ddc1e11bdd3ea678289969e7f150c71d4f278c321caa78ec5331fa53c56058805f06fa117c2ef803d223a0ebc78a4e118096384478e8f231e4b11a46da4f2380be18f278ec06f1c2200f430a8447016201fc78e4f218b92084278ec04b0c7a3c5c087882303f61de43fc85c7133d3c6e2348efe9e2f11a472a4e118096384402f87ee992f325464b85969e2b073c786c5330e153c2672c81fb1d213c162e3820a9c23012c782810f0fde117c3f086251c213c1601e804b0fde117c0d985df088e123471484eb0b8e012c087803d0162117c1be81b30bbe111c24684eb0b8a16e4134827b00fe3c144d04f0788ea3962728ce5106c23c22782c37b1de63c0477389e09e0339340fd8e849de739440fd8e889dcf0d641ad8e5c9dc74444747c7330f15354608581051aa1354e39487c8821f043c6cd81051a8902c602d80b1001e01ec12a46b5809e037471a878722221c7c3168f1882b711d42378f0e8163016c0ad863d0162012c13f826f05023b846d88eed1dfe18dc168804f0216094c401878708c638d477e80df0116354c84786b51e0938466db8e291c32013c16882530f0e38d406f808b08ea356a3fec04f221d06ce320845e82b702c47478ee30ff2012c3f7805b0ffa095409a815b1d1209b464d415b9c2206cc136815b1c1938460ad8e108367012c3f781b302b706fc0ad47fd839601fc6d887fd1d113b8e74780b10ff2012c3f7805b04f609a46d88e891dc23bfc084819f13ee0d4c03f81ab02b604d40df8e0c9d1f02c402d804b08be19043fd8d930396095413d81351d1e1fdc7438e0b037e29e2747c7f71b6d38a623a8db89c3311d47744e13809e0b441298fa901c11fde35d87f69b6f11d477a4d939e0e1a847814d779f52093a6acc27f04de326a40ec49b20e51f6638786c50e1902c6058805b103a1f6413f826f0c7a326e6cd8e8d1d0a3a1c64cc05110052e963ff86ca9407186422348379d221aec74347d9903a02c402d804b106e1f643fc8255026a37d40e08a788fb320dc0d881c71b363a447468df500a218ac6c787d91d1520de02d845f0c8220b64108e90904f04d412a48258b0a163427348218d423a4a40ec0b10702016c025881d104218f4411c4691d19208614187e10fdd207613f881b88ea3a420d9c1b31c16364c4018e08903304d425d81ab080e205e2de8fca83e316ac0f8410f8212043c697481581be3ea412948118b0a14e2401c6cb0c6e200616887ff8fba07d412947fba0d616e481347f78d523caa05cc46f08d23c2a058c05b016202e404347f19de21aec78c47e78b721de234dc5c7081e3f2a05cc38100b6070c05c812d0d360a0c3f0815a8d37012c31e87f914f211bc2348f0b1de2423c35a8f1a8173070c02d825504fe09a41888125063602e40ad4255834e06ac203820f8b8e3f2a0adc04b0ff21fbc53c40b983860e04025845f0102190405c81a90b8e13ac2bf906b1c5102e609a813b06ee0ee40f780b908ea29a205cce151b72) (ReplayFast.packedGroup 6 0xc41340e183f63b6206ec47908fa0382001c27b1f1203740018e3904fe09c47d78f2f107f18b4412d0690c0a3102411c0e31b21037606e8fab104637ac02780031c7209fc7d7846d0c5a3e9c13d82711f123cbc83487771f9e094c16d818589a23ec206ec4751795000e01c88231bd6000c741805b038e04d40c28fa700a20374043846104fe09a41388faf1e8a3cbc302875681bb00e40018e83038e06147d3812b1f5611a47d388231bd604ac7d581251b2209a47a280dd104a1e0e2df8556830b016c76c818501fe04ac0928fab1b221e0c13f827b06363ebc7c48475038629a23c1cfab08c211e423f8f9d0f063eba0c2c823010e118423c847f08fa09a47d780e11e89000e0018ed8821305dc226855d0a863d147c4837b03760d6453140039796000c7d3854302ee15744118deb03f606e423681091e0a021451941099e0a2cba001c1091f56208c6f581fb009a00e423e827f04d209ec1388faf1e8a3e2479790ff06b2061430287850006395c8168473046a3e7419b8f1d1f6504265e581b908ea04240bb826904f601fc0418f4506f63e241ac8a5e821311d44118deb021207ec0dc8177145207347c48269010a20fc7a24731821213c40fd8177089a1cc264ac5c720b120b62378465105a3eaa411c823179709fc7d7483f86f634fa411c82310323eaa41dc15f07de20de2d88fb4905b134c7d3482784d23d12411c4d50d3e3ec2410cd8f1c71206635d8f7d0d423ec41348f4509c23e9c23586cb0f7a202c31682711e5e181432740b98c5a02e2321c47d1f561a84264c4e11f61038603e8fab1f3a37ac35d8f7d009e180c316827b1f1203846c7864f06b238e44038e83038e3ff4816813504e23cbc261c035226a08d428f90848977130c2bf84c885e30bc4321901a81cb04d407284ba8163015489440ad815a02c477e804a872b0e54209481587fa1052401c6bb0d423bda3fcc58b0b2a139a3edc6111e3d12ae299844a821f0c2406f829b01120332056c4ab089a02c4056810f009609bc1368269010602147488f031aa6070c3fc89748bd317a433a44ab81621f6c255880304de3c62401c04b021602c4056847f1d2209b404180851e06070c2e989748fb7012c35d84aa8faf013489044ab816202b4025805d08c209bc1368269010602147768d531d0e3bc40e1847912ea12ac40c88231c9d1f3620184188ef3100410744ab9dde3a1c77a84ab1c15061e09881868e633c143fc899e8cbf014c87f45ff868614d2255c1bf06d502c60568657009602c408784aa89bb169c29b44ab8d7a3bd2058c0ad08c2012c13d80b1021e3ba478191011e323ba413d8f0306b236e40268177010a020c0dd84ab0c4a18c431a8f2b1e5a13743988789049e0b2c2ff871d0de208446b989688bff1ac434a865b1e5112ae78181bb1dd20d646dc804d21da4442058c04b01621adc6dc4255a1021b2a058c04b016212aa0cfc5c91f9502e6301864e816302e4058827b015a01cc042808300fa11840878c9f193a3c647748f0300a2443436587db102a067c79687dd1e560d4c31f81f5035606a4129801d027604f4165909d0b8e1de42cb80cd0cbe0abc2078694821f1adc02540b9816209ec0568073010a020c03e846108f202e477088271e0618b441640b98096095405c81c31d2102e605c81c31d0902e602781c1021e03841a981ab026a02e2087c10f1c1e0d4c81c425580961adc12a81091d21095612a8f0f003a04d409e8e150a4625c429b85ad0b5e032a1b5c36b04cd043e72b85fd0bfe3c4415c86a11fda3c4a058c0ad009602c40874547a10220146b3410f88c2021435b8f191dd2356c06ec04f01160414365819f0fae0d4c71a81a903f20372058c27b015a01cc0428083009611e405840e18c06395a058c0b1104e02e605c8df50386383205cc1c1037e3a22058c10f04aa20ec41f812f026a04f405880b91c1234e470a804f011600bc3e640b98162148c4b885370b4e25d2058ce8b1aaa383c0f0895f03e225d2056c0ad00963bf407040ad81c209bc02580b1015a02e4070854704da09a4401481d8c02193a401c04b1006207441b81b70d763c0a40ecd5103f620da401ce871dda07ec5e546b5805e20722a3c2691ca5038605886b501c23c8c05c80ad1b36365c40181b91b6a29dc2a387011b79200e6da8d971b6206dc858460b8c1644d235ac0e10d6a02c405680b91e460a044108e2910060a047708d591e022f2e0db8d509007014440191011dd920861408f231dca3bc477f82d1192a395474681fb036e360a35ac27f01c3038435a8db91b5e1fc635d804a8d6b03846dc80b10172012c6cb8dad179636d413d8ef281c3038405c80ad01621ad40258e3b193607ec3f88d511e0a2cbc0bf819f1dd21aec76f46b581c202e405680b1009609ec2558dbb104203fc09286b49aa329e47eb8a2c8d6b3c145168b2f02fe1ad477081b71d091ad60cf86b50116355a410ce5d1c9a3842255c6b71cb1038602580b1015a02e402f81b308be1894255882104f6354407f837d01c23ba43508eea81c303847098f0903f61a8c74940e1809a3bec77b8e8706c20b6c0fd80e09043017c0d984ab06fa208258bc9f502fe2762410c37b1e0a20845168b2f02fe2c5a6a8c05f010e00dc6a8896d13ea05fc0be8dee9797017c0d98bca9aef00f430a844681c3)))) (q (q (ReplayFast.packedGroup 6 0x3e7401a818b0fa21cdc11a818704de3d1402b86370e3e18cc2294187838e072c0c344c980063df424286150312273476c8113021a208c7d5420980b63ff4816818b1f3a12140c48087046a071c0188e38831700d489a851f0a4638e40e381708313016c24280870502071c0c3cf89066a38e20a8cf2f0c5611b4302818702a23e243278807100a3ff4816908120d238e40e3813509863e740c4832d066e05c42998fb2831308d40008450830f000c7be8029007a00e401b8f9d1c723644291829d030905460e5860500b6021c1368f4500ae11b4315805b02a21d5c7ce81351041043e06d8fa7009a09e47d7810f04ea3e22087c10f04c63d12087c03b08da016c02b810f1c72071c09a80870eae05443018f9c821f00ec315838108da000c7be81411b1e3e743108151223a3b640878fab01c6364439181e1021a260a0a8c0031efa120c43040db809a016c0018f7d01b600a401e803b007200dc7ce8f2f1c7236441618523053a05440c28faf0c7a15342a8829d0c1e34b46958a2920fa11bc416877f1f5637ac3e784cb020610e42cb89af092e169c285418588e628a20a8c4611451036e06d8deb00063df42698fab09c204c63548fb0821f11d4089912682131aec7d740db809a000c7be80db08fe11f44308fae81b7000c7be80db01bb03747d740e1866a41a406fd03d0715037635d86a3030a3eaa06dc0031efa016c04381cb1f123b6408381c71c7206c46968d2b04de18f413c8f450a9a1544797804f05a20cd401880db21ca175c31882351f621ddc3bd84d721ee1e942cb80df01ba022c6c840dd86120a6c06f8089021e16c406440db8aa61e22026c0031efa3a0c06d8d91006e04246f5804d02623e9c02f80dd1f5e11fc137863d010e3d1429f81b105020b447c48359049e1e2469d80e1031503760988fa700063df406e86271f62134443040dd82623e9c08480031efa061c06e8f4512d2062206ec53f00be000c7be80dd036605420c3c1311f4e017c74181091bd6013406d8d91006e000c7be82091e8a0b4412987891a76037404381b1030e06c40e68f891db20d643ac40dd88c20372104c1311f4e3a0c0848deb00063df40c4847d1f56042c042826d1f1206ec22b8972831304c47d3805f021237ac06d8d911d06000c7be87e104da16fc7c4855b0a220624402880921ee40dc406835306da3b6416581070fad06261318f2f0c0a00dc833864f1f3a11d422284b11f5504c674181091bd6013406d8d910a8604c40c48f4504de3ebc131862b08da3cbc22986050a8d06262a1804d006e000c7be82d10c6e06247d788010411061e76c81871c7108262a18453041211947d58f9d0c2a038a0c4c63708da1ffc229413188c23a0c2a18deb009a06247d7862b08a61ef440581311f56120c8338f9c82633a0c0988dea83133a0c6f584871f5604c63988ed88213036c6c88e8302623cbc0c4846102123d141378faf0c0a190c7d380550a8618ac2a38452821302140848fa708fe190c7d741098492000c7be810905023ebc3518fb1103213547d541899d06036c6c88059006e000c7be808703123e2414083a91f5e13247d3855d08da150c5ef44c98d461322104c54308d2114a0c4ce830262000c7be82090f663f3c26f81891f5e09bc7a28053049e1c7c16984c91f4d06261c0805900063df4695864d0506431c0c444df80b2000c7be835306b23d1413782f102a23eba104c80d06a608241ac8faf09b309bc7a24209870201640018f7d0c9a0a0c0c4c2f102a31a8c7d84131811e01646968d2b04ea098c13c8f891e8a3ebc0dd80530c5a43fc1ac87891f9e34ec40290671f3a188481a812f0312150c7d384790abe136426f82c90b5a441a06dce8301b637ac104813104ea098c13c8f891e8a3ebc02990ff06b21e2481b880c82631cb402c809b00063df479782c3005a0a744d5882d1f3a00f40438131075e3e22098c1b1007a3cbc0988f1d1f660cdc1c5903d046104c61c08f2f1c7204c419a89a504620d343be861d0ea6447428f8150962f00ec1614a298c1e41f47fa91348e5b000c3968f7c8413000c7be82090e5b043476c4209810a118474180031efa08247a2872d1f1209d41408f2f1f5e00b414e87c10eee09547d3896988fa218635d8faa8e5b0e040dd835906f625a2104c09b000621847be40db81363a0c0018f7d0116040c104872d03f2021406d8f4510c309b41318f891e5e0b0c0dd829d12c5036e0018f7d01b618dc3168fa708fe3eba396c209010a08240018f7d0206022c741804d0e5a3e9c2ae854312e61fbe0dc8ed88e5b026c23c847f08fa3e747d78fab0976107c017849b0d6a21844cc896f0f9205e4394420980063df408180d501363a0c39682090fde157402f8087007600e479782c31c720a740da89628fdf3a0c41387ef12e641d42a18fa700be1f841cd837a8fdf06ec2b28f89133a0e6c0bd87ee904f27d44b6817d132d08267418827041225b40dd8b1707363e22104ca2904112f2e1408f88945310044b5856513d5209e741855d0b86017c2ad80870a2200f401c8f9d1c72148c0da89708e5b000c7be810301aa3a0c3968e39039a3b640fd882708362652426c3c50589209e1048fd7080227b2396c0031efa040c0458e83009a026c098802b20623b640f082751e5e0b0c10f829d109a02ac3a0872c8007) (q (ReplayFast.packedGroup 6 0x105c4cb8219075a28b209bc341163e0d045988137166536461c984129ae708e4192834686830d046b98be09b0719a438d4d739a562b3c10a8d5f93ca31045f04d5b84720d1a073c0e72051356641487690405054e30c911c816f16ac2a58fb5007e02dc0a980269aab1ebc3b643419aaa0d041d68319083535561a083e91aaa100c6a9413787d21f340eb87590b5604dc7da4d55868235546abcfe51a562b8a6aacc03080640326a9c3ad082d13a627489f69aa3057c1a54d3f84720d22411c3e9061a208a69cc5110ab134b61d6841a9883140c2e94bcb875a1f5e18a841a86d3178c3eb434187d22f2c807831912da085450c8a7903ae1d642d58fb514f604de1f48711080616ec157851d082e1b2409b834106d20caa5e5c1b1042631046968d391795326e1d1841a97972f2c64d85ab17c134e618c8d390f9a300a69dc069203134e618c87cd15c602f43ac4d2d8426085c4c189f71a5716ac64fc5b90b9d326e6208bcb100229a458f821713c931061f483f117972b3c5348213163d1cd62de819485bf1cd43ce82de96cb0ff41cb84169497051c0f24a299fd20cf2512c3cb058125a62098861878a0b02416c575094905a60b48fb490470ffc20c47fb8b561fea405c17f06c912862db85ce870b0e1425044a39016128a410c3db0b3602a440cc14f03d120362d385ce8eb70c6c20d41c58eb60712405c7b90ec5200605e90ae8eb71d3c3ad47ef852219d23ebc5f10ce91e961fe838d1f891dd612c82f28eb316ac7fc47538b5642ba398c74d0edd1cb630781508cc311fc791418983160cdc0c4464380c23f3231ec63704a50bc603182f08c67170c82c460d87ee182e171879d0e6915e62dd851c8a4f149c30545538c5a419a2a8c7bb0f1e0aa22a6c4d10989137e19a82308903188424044c38c1e130a26cc5c50a39132630281508533198414c448f88121472240c0492239115630a848101c50e1e0238f1c81c7010c07143858f7215e210ec63121a9062e19b818a843720d438d418b8c1a08d20c4d03d070d061e02780e482a300b414e907c826300cc19a8234821f14fc22a40e58116040c3b940dd80ae18b430184671abd034e01a8467031208d2026c57b0ab5000e02680d31e5e000c7be827901b901360698f2f009a000c7be8fa701ca0a6c0878faf0c56098c7a281311bd6048c430413180ae03fc0018f7d21ca0b443c387a50611043e06982791e5d03960728fa701a63cbc01d804d00063df476c807f04ea09e47c48faf038611b451e8a690e160c0c30f8a4b048e04261ff8fc681cb020c02640d3809a000c7be80d3021e048c7d58109009a043c0918fab01a60474001822b05863df46c8829d02623e9c2348ed900b200f4213818711be2d9c741807f02a206fc71c80e51472123c2224131800613847be81311f55043e069804d00063df40878fab03163e9c06e848309fa35da0c5cdeb009a043c7d581271b22022c0018f7d053a00b4069848301fe01440c58faf1aee125c057873d0e863f3c3bf907d0bae439426c418b8c0a1f042368189a05a201c6b3410f821e3a0c6f580d30312016c10d818b1f5d086e00186bb1ef9062e01e80031efa34b469586151aee44742d6848d02b618f47d38469193213620adc5112189043e6f580d3007a01340bb810f1f563b640c4818b1f5e18546bb911d0b5a056c2348fa71e46144489f415b82ee3c145a8815a831701340698deb021e3eac76c818903f606e40bb847500fe35420c4c0031efa04262428108830f05dc7d3855d0a8611a45b241519f5628f423a84691f5e3e9c30a8d770abe16b4395410f82ee37ac115804d00063df40938d9105863b6414e81b903f601fc5128fd71485034e026807f01a5036e2c285cc81a7034c741810f1f561fbc06d410f81a63a0c7ce80350c1e08ac02680031efa049c6c882c31db20a740dc907d0ef6020c3d2810f1479036e7ce846f01a63a0c026800301b604746f58ed903f6020c6a840db89e23e741158f7d1b220b0c25d829d093628fa069cf9d009a03fc02d80db01a636440938ed91f5611bc0c48f890386061c3ba87b502a2086c0ef81f9041238e40e3818a841300d43078547066a1f4439b8234831719ec80c832d06a60e120c3c0350c1e3ff48168547226a08d471c851f065a061c7fd41899f56000c7be86bb05023eba0a8c1c30439034e0018f7d01b600d4307804d01fe0a7483e877b0efe1d043d287cf021e151c89a84351c72147c24d81c701a63eac0ef81230156022c6f5410f809a03fc0018f7d08ca11bc4168fa71f5637ac2688fb105aa0c2206dc077009b000c7be80db1f4e043c797804d005200f401c80371f3a38e46c884650227148c14e8a28809b013406d8fa7021e05447d78f2f00b6000c7be811308c211a423280871f563e740e38615223a38e476c80e31b220b0c391829d021a07844bd4113809a036c7d3810f02a23ebc79780031efa062c2fe860f0c1a3e747d9848503123c741378e391e8a00c408982090461044e76c829b053a36440718fab1932044c6f58f8713ed062e0a88faf1e5e137c264818b1f3a04d401a8e390a8e1f4439b8235066a2f2a26fc1511f5e3cbc19684df0362071c0e58e391f1200c406f82348a8f148c89a44df80b6021c13784851e8a3e7401a8235041309543bb418b80b608243c287d50992) (ReplayFast.packedGroup 6 0x1acc1df83d1058a099401e8cf7007630fc2c18595098e30942a684e1187a040c47284d11a2a126c2378b6091cb01e423e89ad093634522a6c6b31a4e23943598265007632841df83d1058a00f467b8c250e5a1dec3a08029187e00e462a8d271a5e0f1c2c185910a9a3454269901f187a0b5447d853708622d222a6c5830b2a131c24d854c9a5f07643518d1b08fe304e09b8c8291f7022c08180ae913331e42338c7e90c7075c55281e100ee26b40888c7a8a9b075c552803900760efc1e6807b050228fc1a38147169d140681687a2893b07740ec8efc84cb076c0ee854d093a088c81a8863004e140413282a11db109962c18595098e0f440eb83c7184a349c13282f519720b4c47d80a91131099613288e58d46346a280c3bf07a20b1424e81dd03b6088c01385e5048e0f1c7e388dc893b15341df83d1058a076c1e381dd11ca304c61f8eff093a0bd411280270a023b6424f8f088a0330fc0eb88951de6309224ecc3f03b607740ec8ee11dca127469382d305aa32e461e822501fa009c07f8ee8893b3b8477f859503b6162c0ee849d093e3c0c2808d1709ca0b4c2148d2f19613c0e2ca81db0b1607746178225004e10a4277450183b607740ec80fd0a023c2401385e7088e3c0a784c4271e071a7467d4ee5984a3b6634e8c26987f30fc76c8c24982723942a683bf07a20b142ca81db078e160c0ee84c5098e109c013822505ea3b946178ee1187e304c6124c3f853a0a846504c2f985e0b541688cba985f16542c585830b2230bc1698c3e9dcb07740ec8ee491cb15341df83d1058a16540ed83c70b0607740ec8cd3182e335c64788e5054613142638427004e089417a8ca51dc20b6c6188ee589fa03f22a6c3bf07a20b142ca81db0b0607747728cd3182e218c64782a311ca13142638427004e08942f38ca50a9a08cc66287770c6e015c7e7825303b222ec26a84fd1862035c42548e5991e0a8c0ed81dd1dfe127424f8cc91982109c01385e70906111a431cc1719a60efc1e882c50b2a076c0eb858303ba088c81a8027098e3304214849f198a239445480a310c63c0c04189409e07119c13c8ccc9e0332a41688c32982730546078c1305a20a7c7704ee58d663b9277fc1db03ba238c47280269dcb0efc1e882c51dca076c0ee8eff004e3c0467b8c250446328414e81d71126179c78188e3088e0294783c08310953c0e612822319420a742ca8583098a13f426a884b020630f22a6c5950b0611e42a684469e030efc1e882c51972088c6508c25053a16542c1842f0e5a131c3bb88e31f9e126c68a8f0109a2341a780c63700ae3c0277fc3bf07a20b147728cb9184a16542c184270852131c67b8d07005e18dc02b8eff19420a7430788e520fa126c3bb8d151f9e3c0687284d518793bfe77f82791a353bfe65c84291a0e015c31b842719ee119c77f87bd08a13bfe02b863703ba07643c587fd04a61aec61e82cb1a2a3bf609180fc9dcb16540ed858303ba08940138427098e3b946128efd04c6328277ec1d7053a239444a8ef3814a3ba67748eeb84de346a774c84f0852341c2138cf708ce020c4704ee58b06165421384c71dca160c2ca8427098e0a7c33488e49dcb109c77282a111ca127c64982650d5e33ca772cc1304ca1abc6104ee183b6077446c88d7004d3b6614f8c129d2702a40f34e8b885a10a42ac4e89844e08941794e85833a06840134e83868a38421d8c4070b86068c82c420b8b86065c10542ab8b86065c82c42a785560ec41534a9387c2028c0f34137826e2a4c5f04e5d8de2102426c4e5389fa41b2714c5f10dbd384630f824685f71bbc2e0851c85ef0bec1e282f68e4705843914d3587de38a2224c6ef08912a4e09b8a931c22310469a4e11826e2b3c2d58d9717c537be2d58fd89a6b08544f24bf7880638ea274c6d3067904de6f78a93026e1d6c69a84e88f1f0ffc7f544e993ee0eb427483eb16ce2fdc3c78b931aaf0ffc7fb478f860e0f8c33583fb050e035c6d6878f0f2e0b8c3408e1097ef026c053900917ed34d63ad8def152604dc7298d570806415c7268e3b0cd616ec4068d970ba616a400685e1035a135472e898315b62ac405380d71a69397610a89f3139a20844f84d578eb6355a72dcdad05c61e5c3c74e5987fe36c61d68db09cab0bfc6964e53935608545518b691c9b16ac6cb4e3b87ce0e8420b4e3986060a1c33680a9055138d624990289c53057c0f7482187c220843698767106a366a2f5c5eb21b5386614385509c2b0f9c20b4e0d8f761e3c1524def9bde0fac5498e0d042e1d6c1d58417080627e2709c3a3082d38466018e0f8b8a414a706ce0d1bdd1d6e1d5875a9c1b0fac1d58417080629ea6f7ca93201e0c6c6f74e098de214726f7cdef042e084c4c14def943208544b64deb8e5e1eb41b14dbd8ee21e7a6ddc3eb16c936e66cd81e9902607a26dbc5a709412a4e58f83ab163e2a4c20d4db187d6105a549cb1f061e0c6c58289971b622c3c599813715ee19ac1f18b1f0806105c59883eb0b762a4c40685a501462cb46d6814f1b6b1e547de81e89b632c7c1f38b1f082e100c5994419861e10626d6c28706060aa26cdc66f0b421c6a6cbc5bb0b9d039e24980e686831ccc2ee4137868204dc599439587fa0e526c9c5a716a10c6607682f2826f0d0409b8a93163e0fa420187cd0632))) (q (q (ReplayFast.packedGroup 6 0xa7464e487384de04b235acc1f053a012a106c8bb183104b601483d1077e0f1c0ee81d911520afc09686b5041a0bd40da80fd085203fc0ed81d703ba07642a68077004e22fc44b807f10ee084c39bca7f1821153665e8ee0841b04b401488950e6e1534106481f8b2a162c2c1859118360a7464b46b5825a1cdc44a8029111615340968029112a22a41df83d1057e07640ee82cb01fa1ad443985950b06328c1698c8d053a207c2608cbb1951328e2ca858319460a7440f84c119f632ee24d80771dfd222e106888b196a1a8c65d488b85a61aec68f4873982a0b4c613481f988e01fc43946b598d60b4c642420d89c21aec681412d877e0f4445482bf112a00a403a812d103e30bc4458885169213243bf87cf041a1ad47804b4998720b4465a4885991a0b44616481f87a20efc45482bf00ea207c2f385f50ced207e44a8029025a04441e383d105e61cdc1df88a9057e01d42ca81db0b06077462384c116922214013881f197a0a746498471193932f603b89a2903f16542c5881e988f076c0ee8427007a009a5a4c895005204b408883d10e6e0efc45482bf0b2a076c0eb858303ba13044428cbd004d207e40f84ea825b0f4439b83bf11520afc44a802900ea16540ed858b0b06077460d842909d604b4013803d0982207c465c6bb184104b644a83c707a20bcc0148c15181e042c168812d10a11cde39b844d077e0f4445482bf112a00a403a85950b06232c0da854d188e13045a4846b08c633ca5a4c11103ae2d2465ec07d194b01dc626c9f1130602a44d54b498222076c0ee8b49004d311e08881db03ba00f4013846916932d24623829d1e0d311e35d8c9c9693076409b88df14ff0a74634454d80ea196c1df83d111520afc2a648cb889a16542c586bb1842222c27248bb853a324a454c1dd03b640d42ca8583098201d40ee81db044600ec01385f30c3619d2442c429077e075c1e381d9183633b424d88a9119631e40f08213189a221449181cd082522560ed81dd117633fc2148895118f088c01d8026912b231c44a8c7a918f22ec67f8c1f005222f461b8103118d22f61e883c703ba076407e84e105e922ee60f80291176043463d48bb94fe076c0ee8c7b112a40d467881d91691225660f802907a2076c1df81d703ba076415f804b053a224e03b807f10e6009c45e8895042621d2439c1d703b222ec449821310e530fe15f8678969309e40418d1108ce04da53fccb103b607740ec88c701fa0b2c53f903519e218dc02b82530f1609e43de8d1108ce1b2a53fc63700ae307c01483d103b60efc0ee82bf00960a74425884f04a6009c3c2803d205a1cb467848c79962307c01483d103b60efc1e381dd05e630dc168885310a2009c01d82bf00960a744d1488b8c223fb2443c2bf0bc1220609b8c1090df1aa467848398b2a162c27747d393760c0c4d44773809e1dca314d071015d17fe7e88252808b011474142678152268a132c6a31a1506d62ca858b09c9027e0ed81d7008a05b203cc62b20cd00a60148079013e061611182250505027e03c8185197a0efc1e38c6f0826027a0c2c029199a01d41328473030a34ba04fc1c303b60774042887f00fa009a03cc3af0052333403a81db03b2027c0d381a506de337403c8cd71692099c31440798b2207646978a7f00f1027e0ed81dd18b630fc0da8427013e009c1128ca4836b076c2c1859103ba33040bc8c470a6e148c0da888b110e009a0bcc1db03ae160c2c8816d0bfe05aa04fcc5b00a600a4666862d00ea30fc6978c1707a2076c1df81d703ba109c81a8027057e323c0168605013e05e423c87d3198905e6439886f0146020c41e409f80a608840eb81d9110220e445088df118e027c0bc817b1dc534be230847308ea330466486190e7930fe0148ccd04da329461f8cd788e6061261fc62d1692193c133c8071ffa00f401c8cc104ce311a5a4c6030c0a33040248c8e8c5318a432747d183b607742fb8d708e7b12bc223473780ea16542c184270bca17cc2608674805301d42ca81db0b0607740148737004e109c39e84c10be6184433a473d83ba076c0148737004e109c6608429198a11940ec848700f11cde03a8223077e0f4415f85f50a9b184433b442f83b607748824029807a330401480750c220f441df842f0cb600ec01c82bf191e311c33c860f0a46125c21c87d10e6e0a040988cbc885f00f46608c1707a20efc2c18591007600e415f8c470a6e148c217826f19ae0f440eb83c7194a0bd424e8c3105b62d2455a807701462702217c03d198200e401d8c17199241fc24d8c8f188e0f441df83c7079a07740ec807704de0a0417a8cbd068e03f419a8c31020a273a132c1d900f304dc637407584ca01d403c8185807a330203cc075182e334c1328079054600ec64740798b06165421784c700ea305c669849f04ca0efc1e882c503ae2a9401c8c4703c231ba03ac26500520efc1e882c50b2a160c3598c25007a131c67b803b007230fc6508c550a9a01d403c81431a2a121c68d85230309050e088849b135901d66838075187a050c68a849b08c62d820a1c3d103ae0f1c091849d09aa0bd40a1823793562a8c0528b608287119c77540759a0e00ec650860f043e00e462a841f0052075c045810300a2320c0f0897b015601d439e8743141e1ca43bf8143046d23960ec8c128a9b) (ReplayFast.packedGroup 6 0x33dc082c0370962429a021c0411a2a0f441df81d703ba09e413f80290582049c01b80c8808316542c584f1023e139c0828c25024a010c213811f187a010427883d103b60efc0eb83c703ba0764106805f08f232e4013842f08be179c88e82650582334c179811305a2225c45f8c83147201fc1098a4e84cb099413f84751a350996092847911c908360ed81dd044a01ac0134125808213c42c18595097e0414612820d07a20efc0eb81dd006e049416080d0841b13c42c18595097e04146128037214d047e106811e830f17fc83e411f89e2061c6698105184a047c02c85950b1607740ec80fd05da1392106c105184a13c40c38cd3023e044c0ee81d900ca0c2c07e41878082041461284f107a20efc17f82c1023a044e2ca81d70b06077400680c9008612fa020c105184a13c42ca81db0b0607740208113206a12fc853811d020a30940ee804109e216540ed81130446009c214909682f3016c633411380be13c42ca858b00b2139a082c105187a026c02c811300ea0bb469386a10419050e0ed81dd118d041606a84f10b2a160c04d84c507a2076c1df858b03ba139c214805f00ea050c67b849b020a05e40c3802700760b1a082c4f10b2a160c04d84c50b160354273814319ee126c082846108fe13e468d418789e216542c1809b098a162c06a84e7028633dc24d805f00ea10a408281db03ae07740bc8027030e083613f8d1a830f11c46524179927e09fc2388d1a8287017c01e8c4708f2179c223411383ba076402c909300e9044643d821311810396377855680fb01f401480e5182e040402c8c3081cb04340838059181d01f60148c6f1822040c02c8c2a80530efc0eb83c703b200a408880e5090e02140a1807d04ea044a03ec14302220394042848700520efc0eb83c703b201f4089c41315223044132810309aa30aa03ec1430222039403a86b5010a01f4230802903ae07640bc83ab1522304463b8c69188600bc089414381ca0214041807d00520f440ed83bf03ae07740ec8143004e088c4238843107a0afc10987371095050e08880e500ea1ad4042808308c200a41e883bf03ae076442088451092084c6088143057e21bc054884e82870efc1e382750826216a072c07502220f441df83c701ca061c15f823d047619c41118275085e1f442fd814308260be20a1c07502221ad41df83d1030e0afc11d842f047a088c3e880e50ce217ec214827504f200a41e384130285061e072807502221ad401481db078e077410682230c3600ec13c8247004e10a424e8fc7028724740c3810d028512761e38fc705f313f442d420d81ca044401482f90ef6043410684c909fa076409b8029053a12742a68110893b044401483d1078e127426a84d305ea207c13786788a9b04340ec81370b2a0f442c583c70b0616442398465193a325c137901f110a1cf2264c1db03ae07740ec889303b6075c0ee81d91096263c4bd884f004e084c03d8962841b00a4086849700ea044435a8c93041a132409184fb1365132601683d1078e30cc47d87430efe1324679826f05e632a4168854c8ef701d408886b518ee00a408880750d6a039417c8873092e0f441e3802f18d20a74396877b0e8223ec4314873892e21be6348c77006a183c445872c90c730ac24e84d509a60bd4137889885f33044088802903b204dc17c849d181e21bc083886290df044427e80e485f301d408886b507a20f1c43982f905ea134c437487380ea044435a83d1078e135426882f310df09bc0c34863822200a41df83c7093a303c39e82d1182a09b420987d28e7b076c0eb81dd03b2214c4be899110a2084c013807b12c919e62338c9c84cb31fc3518c84830f306461084671835039603a83bf07a2039401d8886825b061c239812c830f33b42368cf2825b119468140e583b6077407285e50bce009a072c07507a2076c1df81dd0e7a009c2f980e504f230fa072c1dd03b61cf401385f300ea19e443181dd03b61cf4013842900ea044435a80290b2a0f441df858b078e0afc131827504ca061c6768ca90c56015c09686b5195213540728c3284cb10a465a8d030c6e015c13284d501ca30e2132c4290b2a0f442c583c70259061e21483d1078e061c17a849d185e23e42338264830f10a426a886f08ce32b461a862d030d21be1df83c708262472431c1dd03b61cf401385f3085201d408886b507a20efc0ec8c19183619e415f82791842119c440473d80ea0f441df82230bea30fa35ac619007a120c39e44638a8625420a1c89918ed04b617a849d09dd04460968225188e044460f807510de196c2ca8583098200a41e881db077e07741368263057e1ad40a180270bca19e20a1c04b19ca0efc0eb83cd007201dc628834710c60cd454f80a5134904462ca8583025a089462384c100520f440ed83bf03ae0f340ee8873022209bc1368263057e118c2148027007201dc03e807b068e31340a18471041a312c4bd8963028e26920a1ccf3193a0a740a144638d7633cc64e8d03093600bc14e860f20fa118c445cff5086921de013842909cd21ce096802904de232a437c02910e621bc61086a3184d21be014812d044a311c439826311160efc1e882bf0b2a160c260858b09ca04441318225188e076c0eb81dd0852009c03b807d189a21bc0a1847110ed222e68b86a31a2121be4378cfa90ef)) (q (ReplayFast.packedGroup 6 0x16940f344c98d1a1bb429544bf897e100c6cb8be0898713d408b44bf88062f842dd840d170a103c58f89e501ae04dc1fa857d0b3216ac2d48acf17ba02941f281e70eba1da410081fd0b6a05dc5ef86ef0ab512f62dd84ab8dde14aa24ec063217111c62dd84638b5213ec2e8406580ca13aa217c0470a62054a1e8c5b1215d0f3634385fa877f02940f34065a192019427242fd8dda43e217cc40f1e410af61aa82dc84c3098482c420d9ffa40b426141b5808e12aa0c3c6610b7e11fc30a855f1aee16b4288912482f316b4089c48d02b5041602d8135038e06aa04fc3591cad01ce03081ae80872b6c0518b608053010c0148059013d00a6020804300e601b4230854707a2076c2c583c70b0607740148113211e17340828429041a009c179817908de33046198ca905a223f20bcc3c707a20bcc0bc88fc820b041467f846f19d90416232846919e101ce0218547008216540ed858b03ba01b40148113010621dc0ec813718de30ac1e382251d1223dc1688c6a8087151c02081db03ba01cc0148113214e12f40218225004e10a413781b48087151c0ee81d700e600a4064829b0082429c25e8497057a010c23081d9020a432445e82cb093a050c25f410580e600a42a38041057a010c23090a7097a0bf40ee81d701920a6c24b811307a2076c1e382f3030e0414442885110a6009a082c04308c201042a380730052044c15e90a7092e12f40ee81d701920a6c17e8105028611fc2648cf2830f11c40a1846280e701cc021c04107a2162c1e38591008600a403e805f00ba016402d82f30ab2061c17c83cd199a331462d83bf0a8627d21e6c043005201f41e3805d07a2016417982f9030e017c2c5859100b6156402081d916920efc1e6806f104d0f3662c82d118510efe09686b508ea05e217cc05f0b16164402d8559137a270c037856512c9061e021802900be01040c3805f0799010e2a380410b16164408982bd211e010c217805f00ba016402d8559015a04140968639107104160ee81d701920a6c853849700820af417e814309f1010e0208547211e0af408981050086021c0da8429041a0ebc14141b5a14e01040ee81d701920a6c24b82bd025a0bf42738c9d19e6050e30782f88087151c0208113008504162a390a7008207740eb80c90ce2044c2ff8105030e06d2082c0410a8e044c85381dd03ae032433885ff0502076c0828027077e0f1c20a814318f231ec234891c8287050c42d41058b16160c2e58105077e0f1c20a8c7918f611a448c45ff84de16541e8858b078e017c22f88bd05e613ac34a86ef0a39153606086748a8f002c01b8028857b075c0ee82bd019113e66768ca9193230ca273c1d703ba032c24b80c90536132430182f90fe1132635d8cf0897f33b41328ca8893b16542c585830b22325c646826580ae099217cc03505f10bf66478cc1006a0bf20bcc179199111c6678810b1865118e025810b1859044e0938112886b00d4307907c879b16542c5805909dd0bae00d909a830f006400d861107a20f1c32d86390bf60f3434a82eb09aa061a1e6c58b078e416a175c5950b160bac34a42fd8082075c0ee80cb0192125c14d82bd191e183c17cc4351fea41f20fac1f50e3d0bae07c84e684cb18dc5d241318c1e04c212dc25b12ce05244bf425b829e052c4af42438c0610d20c3c25b05e505e665882d1186d050e0eb81d9118a047e10a889e822712dc853410583ae076443388b3042a233a04fc11d024200a2038ca9112d5010e2ca858b20ed010602180411a2a11f468384871a36041467b80711942183c23090490086010468a847d1a0e121c68d810519ee01c4650860f006a11840ed81d7226a151c28f8c55007205cc19680d280e300ec02180411a2a01c42438d1a80e3088c0828cf70086010468a81db0b16160c2c881dd08fa341c0898d290a6a148408f809f00e2071c0138c671d16118a08fc0411a2a010c0828cf708fa341c315811e8227010c0208d1508fa341c315810519ee044c08fcd8f18a9044e0ed81d7068a02140b54105808601042418d148087010c0828059187904160218179022633dc0208d15020a010c08f8c8303f601bc0ec81b912c1047e0368042820b03fc0828c250202320a089c1d91826010c02f84651a0d01d613f82c080870efc0eb83cd0086346c0898c2500ea047c1218cf70286061c61e8039007609ec62a8ca1190633ac1a381e102020cd44bf4187808234540ee81d9030d050e1218cf7023e044c03a80431a36010468a81dd03b2050c0c3c4d301fa341c175862b08ce32e402b81868287090c67b811f022630940218d1b008234541e881db077e077447284671a0e10a4268802702860b1c17c4243823e044c61280431a36010468a83d103b60efc0eb81dd084e40d4163803d004e099417c84d11a0e11b412188a10146237a17ccc3d044a32e41e881d7078e349c17e82db10a2225c05188d684cb044c03a811f007a010c68d81dd03b6109c0138225197218b40208d1509a6341c02b846d030f07740ec80fd05960bac22887ff197104964d280a9139d047e0898075008204ac68a41138082345409380370086346c0208d150226341c2688d270c4e10a40828cf70c06076c0eb81dd0192083401384d3053632e41118c3d1942013c16d8035030d044e0218d1b03b2304c0208d1508ce) (ReplayFast.packedGroup 6 0x3aac2f085b1091a21cc85784f109ee1adc0328be11d52194c7f646ad87c60aa4356871a90a301845fa483d98b22e3240fc81f1811018662183ef16da01822bbc5a11b05018662183ef1a822d0c41e811518860fbc5b98ba1082e350461883fd0aee035c143830103a606c407f83e317b605ec15e8da11c7e0184864901903dd20f620d8a8b18860fbc0af8e3b078609c41a347bf813640223cac83d078638ea2b8c5710e350176141805d203515de4288bda894b0aa42a887950aee1efc2524c5986022d7a62ac00d1a99311e46382a89887310c6238ad698a309241bb4c43822a311c6214341849a092c1a04c4b80c20692623c115188e0f9c5b68c36988f0f9c5b68ba098872e3461fcc3516bd30ce1808287014630ca61ac0a3050e0c1461a481f87c6207c3568842987b171c0ca420f81aa083a61cc3550f7530de5b9830515e60a1c0518c35908e30ce3b181ed0f8d0af63b5876f0e5e1e7415e48cf95722d2c46785a507ca19ac10dc767043530c61fd8b42985f2bcc0518b72985b0fdc0e88764854f1d8c0f682a698570a3418582c0984f3edc08d4c21a192002c854419383263c1212ec3c3082d045612e811507fe10345fa482787ca0efa08ac3a704ba30842018933126e0f0c1f68239104e0d1c366811514e2246426486d70dba17142fd8bed0d0e158c29581658dde2fc208ac25d1842100c5c6840f164e035c1e283ed02ca057c6138bed15ae1d9c2ce83e5106a1c6c33282c1058e0bfc04d8114984330845fa4c2981ee3c12613c14102be2b5c612c3e51fb530861d187d68a5f145c37486d70a5d306e1ad8e9684bb09740d68bf5074615ac12e4c0f86460dd212ec3a704b92f5e27a84a4950f41640308fca94970fb40b380c303dd221674b8d9f05b63ab2440c57b0afe13ba362c48d09dd151e02d81a486db30541b2425f87960afa12ecc0f07da0db42a3825d08262e34499893701fe1b14593888501ae30ac12f46c587da104c499893703b2097a1b6c3ed08262f1411c8547171a24cc49b80ff00ba0db453886c5164e221406b817b1b2a292c0d246c5992a220411c83ed14962f5c2e186c51f95220611c83ed007200dc54346c59d0a428c440436d8a8e0174137836d07da104c5c680ff00f602145f08c1b164e221406b8da508da369a2a3c3ed082624cc49b82390506151c5e2832306ee0dd441383470c76292c02d86c50c2600e401385fb03ba24fa2a3c3ed0826151c5c64c1f806e021a60dc933126e27d22a3c239050603fc32b8be1060a13dc7508e971d4e0d6c2858eaf0dfa151c45e84b71fbd303e1d38c0e98331a04707411589ce3edc08a43cd8b8a13241e684e2838b0f940e28fda982f13dc08c4c158f561d72609c291114127d62e3905913ea3f2a608cbf50b221bc40314c0f862a24cc49b8bf50b8a138c28e868705fa1b6c32a870e97af016c0d54ba5806e0afa5b6c403082d091612284f884bf0c8c41383ed12321b5c12f4b498506017485c46eb80720d3212fc93f0bf61bac12f8376953f1bc42c84a9382f60d92543cfdf07960d1a51ac15914691cae2d8872a94ff035c08c40638b92103c0314a4b864a04d41a3419f819e067c34080d505c528d607b8fca944b065c0e749f5831a03da120c6db04820d32449cb710b6a224a14ac295114126f6639872e92f7028c6a3468385161a0c171496181ae0d7a4a8c3c3068d24fe38a829107ad24661f682450db60d221afc1d30ed21e5c1af87ba837b064c0de42a58cd60a1c1524895818e225247bca9b01ae2ae2472c40f11bf03540cf473b822e1cec3ca48d78cca1c6a467cb4b108e2ae23e5c7cb16b103de07b8ff0919715c42d2820115351afe1fd820081f303e489643b585ba0ed41b340f58c9a1afa077c0f501dd218e06b83fb10c5231e0f687628f97211c56640638f96018c0cf489396b22dc44498afe917f2a1c0c18a34917b0f2c1de834881df03bc013485da0b221740d548bb94ca2f5c0be8b1c9167167438d452f864e14ba454c66b16d9228624884b891330c9401348978db61c1a1afc2dd06be07f244ac5b103ed224e0c181fe91173ed4857803f0199221e8688bf0910b418c8648fde9103023c7ef48778b8a14aa439c5b1215e12dc753486f82ee0d92393c5c9081e1c9a347c68f0bf5210e337884290c716d4100485181ae05ec0fe416987de05a2424c1830b6a07fa423c5a51525211632b870e8dd71bac37a85fa9087029c15440d38c1e034a1b5c47306d52106233914489831234260483d87de354241cc3dd1495209e1f68d3e89bf00c426f41d5809e4392099c1d5026518f61f087f089d716e427544638b72118a273c3e509cd13262e284c88a4f015c31e40338066149a40fc3e31b3520061f8880082d316bc0b447e18802205a0f9c3eb03e51d0e2e38742836b18740da46f9890a35da035c06b0fc1012602486f88fff100415547f18b463a4a3e8c5bd0b9d1dee2ce814907ca0792247c5bb091d13ae24684fb09d51dd62cf8a92877f168c1df4743881603ec10844c19e4e130205bc3f1016d1cf619183ed1ab51cde1e283b9062e0b022c5c137081e162a33cc2010e620462313c5b502fa07fa2ffc5c70b9b03ac7e54595880a1dd22c8c5c9081e14722c5cfcb026d160e1e583bb04720b0227cc3ed09f1151e1f683a7047213e65128d3e89cf))))) (q (q (q (ReplayFast.packedGroup 6 0x93659380d70b4a0bfc050822d075e092e13f870c845b2c9c5e283f9188629c40fe90ef1071028606b8bc507f20c8449a89310b4a0f940e886e10dde2fc443181830ed61dbc3b687710e9e20ac397879d0f5e139c7ed828905160ed411680a1028a0ce4126824b0e66143a347ce5d00f9067e3d88ad70f6201845d5807d0f621f2c0cf44c3850a0f5c3479124833f0f740e8840f05fe01845c68bc507ee0c8426182850e5e1e640cf44c38b221b9c207871103b217241eb84c306550db619086e314e2416441c817706d91f2e54f807c8bab0fa42ea47c787060d923d8c07d013a1e5e1f483150f991d961fb83210ec901f603e8bf489d30f740f28ff309d11b8e1748a708ccf11f40434513803a003c06544c38276416203ec07d10460272089c305098501f6333809d17ea2bcc5d08b4307560c5461886e317b61e5c18a84e7013601f40308bbb07ba0efc60481e5181616b42d28fdb02820eac1f48ba1168610541e283c9058a1994089876b10561c6c366848d02b614e438485130e1d044e2d68863022630323cbc06117760c1406b875d0ec61d843b387690f2e1d343d4883510c607f460687b11812029426147b187d20c842d283dd082a0f1c1e4817918161b4c274871b06b21a6417047258e3631dc19f432f90560f742d28fdb065e0ce446b46e387360fa418a88148da3052c575420f880e018456b8bab17d20f7405283bf09ea1d8c3a6820f022d0cbe0e883df0e9e139c7ed809b065e31fa367c6f70e191b0e1828b8c8ccf199c5fa4683806e032a333c421013917762008fe088430c5420083e9215903d621080f48adf0ebc75045138ca2144c37d45278ade0a0a176c0cf05da1a6a20cc1471bed0d061ff8418854f0ff46c8422f988a1cba116cfd5178906066d688c70fe103d602b8e8f0a4d027607a82a7013a06b4579409d95560c1c3358061158a0f7c54d81d3116a22c455c88f7050e0fec61b8e5d159a0c844b083b70e5e38342a888290ee21e64117822d013a232c0fe868305ba1c6c0c08340854f0a9c5af87b101ea0a9c3928b4b16e62d7c182840315fe035c0308b5316b20c841fc88ef11d60f942d281d118320bec4498b710ed61dbc3b8874f10561cbc3ce84e71fb60a2414582e101420514126824b0e66143c36886cf0bb9143e38d86670bba1b8c28786c28e4b0a9c72e8b72854f03d439287c700c21f2c5d581ad054d1f2e0d68403108e1d743b482fb0f9630d45ce884916151f1e61b8bf517421ec6187900e8e4b397461b8ba117ea0e4c39246b18d9a1c3a174c38317890a9e5e28c69171903d607a8ad700c20fcc35882a7075e1ec2153c2a705d11a3e28a851306550ba60308baa854f1ac43e3806107e6076407f8bf5081e033c2c886e705d21a3c51a8b5f18b20a9c635468f8e221d7c51a8c3f171a2f145af832107ca03fc05188471ac61d8460887a90d1e19542748bed0db21c3a174c2e906391f1e03083f30f632fd439cc1d90e22103c2e4869b019e0bec82c8a87035604ec1eb809585de0252358ca9f17e90b961c9841a81eb03d454f83ab0e4a0b94579456f80763842172c0f505ca211c3b181ed01462a7c5d08301050e1f1a172ca9f16e503d61d590b710de2d645a583f700c22d4c55583dd0b4a1004182880b08362dcc2e48063019e164460c869b20b21b8406a817705ca03d41ee8fdb066a02145b384e104e209fc746846d1d2103d634d80d50ec61d9c3a68739106a03d438d86b1023103d63668717108a2d9c27b80f50e1d0b960d883f700c22d4c19083dd03a223bc4758e9906ca092c3d687b10e9e1cbc3a68fdb03ca0a2417287f5182e15ba405c06116a60c845558a4318f20e0c3ae87ab16e6164417d86e110162dc2437d0b700c221bc5ba8c35158921be1f190b7075610043e5832108360bfc4378ab915e60a1c1fb866b019e1a6c34080d505c61e643c8882b0e5e26f41528573066e1c6a437c3210146211c616875d0ec6233c5d087ab03da17242c887c7054e416437083b310dd1f2e5c08acd18661f2a1a0c6cf06811c96187841a85cb05140a68724854f0cdc15341c5828e0712170c2e507660b8263fc2c5050a1cba274c14f09d11b6636c86d50d1d31e62d28c7898f71b6438741e587ba167c0a781e498f320e44238a4298ef08ac33282c090930fe442442e988160ba4067859105da1b2417c818d065531ce31d86fa854f028c4238717054d31be0c185b506ca35540ff4c6b8cd6086a634c321185b0a1c1f18c2d108d319e36c85fa843716941f2821b09cd316e00f8011019531665af80a315ad310e5938a7102f62f12347c6890d1d05b6005816c9823008400980c880c30e9c60881ad00c130465fa806107ce355a174c1d90e220ba40674b3f8aca2fc251ac30716bd21ce0bf817b167d1cc639881fc898f19ac356443b88764042245c48b098d214630b867685270a4c71a483d8922056a329c68b0d2217ea1aac5e109710a662d6903280c30e9c0304095812a0a6208ac4091c110186428811500c220f462180ff16be0c74335865310e6033c20785c9063a2d7c499893707de16c41aa8fed0c2e186c1a6816714690d56207866b07c62e341438cd11e9e304479c8a9f05f62f141fb835906aa399c2a8809b020a07da439c5e11d55194e030811516be19ac07f831d10a220f462183ef0b8a) (q (ReplayFast.packedGroup 6 0xa1c3054195971a0fdc5af8bab0cd60a1c19083650f5a1e4441582bb045e0a942b9833b051505760e48a70818706540cf840f0b92018c0eb871101fe0dbc28b869b20b20fc4157875f126e03dc061815d03dd0dbe0cf840f0b92018c388836f150e41641578725881e2a7c17d81aa855f0fc40eb813b026a0abc0f744e394e22fc449b82e90c46158c2b28bed087a2f821b8c56317d90dbe0ca819f01fe145a175c37109c50ba637382fd05d6008c0d541c985d22eaa0cac19f00c60fac6a083a3012b16441f58d41081e172482c836f150e1a6c06781d70e22138c1eb8095055e07bc17d81c880c7018c0ca8933126e1b4420e819f0a1f103c2874195832a1e5c0cf46ad803a005c07e468f85d6008407e45b3978a06a453888731c7d149e1d785270e1d145e176831c89c704ec2d6420f9cba067a0cac20f09c6067c03186d10b9206542d9851716bd16ce03186d1081e172482c818d0d3601ec49b893301dd145e33583e3033e1b44067869b01aa1a0451a8ad701462f1428b8b8c8b5b1b24195420f89c6067c20180631c76083c5a985b3158a0c1c33583e3019e172434d80a30d02065406a83a9174e106c1878b750a2f0a1c1fb8e5a87b70bb4696437986420f740e882870c19083e0cf8063041e1c94271840311da23c4287420f80c6138c28b83a908360c3c2d682870e66067c201841707760bfc1ef82fb07b623dc5778a9b0b6a0fec107868f0642060c15d876b0405083e1fd86f1041e0de40bb820287b70ea420d830f0b5a0a1c399866b05fe067c2d280a318321ab41ed86cd0d1e1bc4384451789c6018c33583a908360c3c17f819f0806164406785c90d361b84340819520b203540bb85170cd60f7c55c8acd050e0fdc19083db05c615cc3cc879b0f2220ac3d782a50e360cdc1b2451783a2145a0f4cd5d066e0cd40f4828a8a2f1a0428b83db11fe23f428743db87ee0f6a28bc9151226143e03d89f489db0fe463744e389c6107403144e389c6430403144e380c6143c0cf84030b9241640bb869b01aa15c428b84e309da0bb480744e3860e0f8c06786810b221b841438a9f09c60c841fb860b05c607443cd8a210f5e1f1a0cfcbf50ee22f2c0cf47718ee22dcc183866b033e07cc605859d0f2a1e7c1438e5917411e561d687948f3f207c3df86ac8f2b07cc60586cd0da61e545dd419f833e2a2c10b8b4302ca1dc60cf8af3042a08645a18a8b080240340cf8af304322a2c10a8b4316e630bc18390b716e619ac2d28ba1050e1ab43668767875a106c13f870e8aa30f742a8459fa16e0c722a8c59f10310f6e143832107b6182c08085508e6707440e98a9a8e4b2aac10a8afe8dc7185c36f46d195ae0854593468f959a085458e45b3962a085456245ad9616085455c4571873e385228bca5904322b12287ca4304322aaa276cab90432293a271cacd04322992261c3f1112912ee0528c27077d129606b86788883051c3684419844213b4128436d94520a2a1a0c6e90a2e155a198c5af02b50b361668362832703dc0c98026865f191484342dd8eda1ebc15942bb850e0f6c39742b587d6404a159c32107062a4a145c3df0e350a262ef861b00b908061c1833c833f018c0cf8bf507561f5c03183eb06822dcc1838b4300c22e845dd83e3050e30c406b828900fa08046dd881f18121a945ed8719014e0c84252428980c60fac1a08ba118622dcc14383e300c22eec1838b4303a619ac6dd8bdb06421efc2a842018cd60a1c1f181d30c160b8c3cc879f0f2220ac3b882a504020cc42b8420f8ed61dbc397879d063e314416e419f97ea05961f5840101430eac20b407d8cd222a2031c063035a01f2031c7b115ae1ec403080631755027626a84e280c71ec40318165077201f43478b27171a0c142e280a10a39018e3d880611756083c0b2807d013a1ec454f819f00c60a245f4419f971a0c140cf428987b20efc3b1874d014a2e3418284f50235018e03183b90b921474499893707721b9c144828b0ce60f32145c6e7126624dc161823d07990a261d783b905760a0c32a83cc841f1ec40308bab02ca027415b82b3056a0bfc1dc87b100fa2e34145820f0b4a0a245e283f7065d0a2e0b2809d056e0ad41dc807d0f622e343e585a5178a0fdc145832f8b921474370836c851724cc49b85c90a3a1b9c34d84e309aa0f344fa844109750a265f480a50cd2086c6ae83af066e35d20b2c7b102ca2b5a116c69f1d51067e2e4840f150e416417d81ab026a106453841658f6201845d583dd02ca0a2c3d8816500fa01845d5840f07ba2fa41df87630e9a02945c688df0225059603087b117562e340cf807d013a130c59380d70a1e169411685b300c22eac1fd8bc5064216b45f6832f0ed6218c0b28288865f1d3c19745b38ade2e32287c5a5171a2c9c1fd8061175610dc5f888630ed61d3c41c832f14e20e6428744c38f62067c03e809d11ca01845d58a9f178a0c845c683f70b5a130c5f6456f860a15ba2d6c5a507ba074436981e5029e1d743b087670f761ea441a82850e49130e54f85ad019e1a045c68bc507ee01845d583210b92103c0ec83dd03a21c4418284c30c15143e1828ea085172e345938be901ae02941df8fb70225093600f801901f9067e3d88ad70f6201845d5868f0f62067c03e824d17190a2606b81fd0402218c0bb85b3110d) (ReplayFast.packedGroup 6 0x149e38b8f5a8a2f103c82c450f8b521282276c41716ca100c37d44e387ce0d7420a44b98256106a0b6c01702d912762d38fc887b3309487781fe87a320e48778626872b0c541f4839483f70fe40fd43b58b4e1f42149c0f305250a56345829486e3015c3ab42458c2609120f3c3e103cd0dbe30e844a86cb035c35f43618b7e1562157c585055d01a6034845e852f0a5c25c435d87860ee41a4432584460c9219cc3e7213d0c9611382c086330b2422186630c3a0d32178cad917d602944f742618c8e44c413042ef814a2a3205dc0bb004d0ba601e844685c70b2429b83450a690b8605380a31529027e029809e85bb071c82c40f982aa058c07c42d9864a055409f42d7814a2a8216ac3ef03ae1d7c44c83d6856b0b541688e9c856302fc1e842af8b1a13ba152c5af100109660f28203a1de21220cfc3fb03a6067a0fdc5b50306080a0c0c6d518cd03ae075869a82ef02a4336818082870fec31340958eb6050c2e28403035a018c4ea89c5022a278419083f7012a267c0e98177070625d46d8898b0baa26cc143830307ba169433587bb1c1a20a419b828a82ef04544f089d508061474829868102ee267c370898b0baa26cc181828707ba074c1fb83210b4a19ac3dd87450c1638343ae88290f5e0a2c1b2833b03f63f6a04ac5c5022a27844ea82a504b2025415a42a590d2219c1c182a484b327544c585c5022a27841d581ad138a21a443385c50806147437082fb140e0964152c50f12e909660e883f7064205fc1b287ad0576400c4d941438756050a107c5c7080217320a1c1430835067e3b487ab0f7607f416b836282bb096418c41438636018c505413b8c2e38a433a40678c22185c383406380ce0bfc031819f035a050c36140c3827622ea04cc3f905b9025e201857080e7093434785fa80cf067c0d6819f00e6171429581150992030c03180990286057485d83af05de2f1404b8dc51ba20d6c1ae8dbf00ce366204bc3af05e213541208657026e13dc7b88f3506b63d2a039c0c3033e018c04c815d0dda1bbc37386f1028642ec1d78937171a0bbc5e28bf107ee01cc4998b27030616d46cc82030ede1e7404b86570caa02042fd85c50d0e124427740979b960a9434f8f6f16bd01ce37786e70de2050c85d83af0e2203fc24e80730b8a03fc35681d700de021486480fd026e1c8c04b84f7089e165c2d8850b1e6a398c1ac8f4a80cf019c80d415d833e018c04c814301860bbc6cf819f01860264031814305de05741078bc5055e2e342e2852b05e23abc60d856e855f03fc7578d9f0b8a0ba42958e3d05e20d8474b415d8186067c031809902860bbc07f86f10dde2f140ae83af1b3e3a8424e80731d2e0d6471e42a58dda1bc40c28dcb00ba1a7c355823d1b9e373432d82fc82bb06a409d8e3c82870fac3e64099833e06b410782a50186050c1778099018642ec1d780ff063a018c7e0819f126e2f14158865704d6194432a81370a1613dc157824d02ba171429584e10d0e0d042fd42af9bce0abc6ea415d97e22f14061819f01fe01cc2e2852b0d0e0572158c099018642ec120c3af0e19057633a8b2717d2060c3348e7a8133030c177827f01fe0c740318937033e030c85d90151f82021409b850b09ee02640ae8de30d562fb45f48de50862196c33a86191bb5057638883f103ae1c743af86e7075e0ac41e6815f0481026607f86ef0b8a02620a1c27f02ba0ebc38680c3054a0bbc0cf86ef054a03fc18e806302ba0ebc03083f1041e030c0eb871102862f145c682d90d021c7415883f70ede36843ce82e105c60d641428d9505d60f5a16ccb8d17e2218c59342b18e221c7435685ad21220f5a04cc06f010a0df4285809880e71ab403942af86b637020a1c19f0dde083c15280c3178a2fc40a18183164d050e152820f178a2e340cf86ef17e2057403080ff063a0a6c0618063055e05040b08b2717562fb4431832107be1674369850d0ed61e9c3f4882b0ac20cfc294857702850abe03182a501fe0c741f88895033e1bbc370815d075e018410780c3178a2e345f883f7164e2eac5f481d310c60c841ef86690b421dac3b7876d09da1cbc415879d0f5e1c6c1da86b1066e0ce416c82731c2d0576152820f056209ec06182af01fe01840ae8bc51d720bbc6d082f105d23a641b08e3e85df2e3406b8b2685d31ab462542b1833e1714158852b04fa030c0cf86ef06a22f1409d8e470d3e390a158c19f10ee0abe0618061033e1bbc0ae85b2854b018c0cf817787d6100c050413b90e622fa061c19f081e172482c869b00c6030c15a80cf0b22075c38881770d8628d434482ef07e23f043af83d705d604ec525858301ee06562f2867482ef067c38880630b92030c15a89370d36103c82c81d702ee065469a83ef00f6023c3af81bc832b05dc03180c3056a067c15780cf126e1a6c17881d7032a0fc42938655033e018c2c886e701860ad449b840f12660f320cac40f0e221d7c2874177833e103c17d871100c6172406780c3056a24dc34d82af05e2416454385910c7e075c0d58023027604f409a817707e224fc1eb81ef05fa0ac432a82830dfe0a920bbc19f055e06b403180c3056a067c39c83ef02ba0f6420785c920b20bec54381ab026a05dc2c886e1032a2f12157ca9f033d0a9649b82e914e22fc427183710c3208be2d785368393))) (q (q (ReplayFast.packedGroup 6 0x10b426e4593884e164c232846d1f01164e21484271f0611cc7bf458f8852109c2c78f8d08ea3e2a2c7c46d08d23e522a9c1610dbd14e61ea850a8a03140418444eb883624da24cc93d0dde24ba22cc5c50b5910ce4ac856112a51076214842d0f0503962e080e4883312dc0ca43d58026008464f85ab01950f3e27d81958be606521bac66b109d0cbe6db892e858b440475c425184a2209a072c429085a0392128c0a50945088632b848882a30cd40188235026218247c686b51f4102ae25b8fa0800b0a7401687a30f421cfc8168fcf02a2175c1298251000a014c1a980ab1ce2078480c8e30837706ec72085451d9906ee2a185411c9506de0db8dfb0a4238120dbc5250a463b0a07ac6090b650146028912e81630d4c29f8104809310744f64033844203d2017c81d100a420405840018e2a164c1ea85890b02088c131827104ea00040178033009206dc2148645065e06ec30d847319861abc67c41b7879e0f241ba87130b121c442c785590df618fc236860b198d0126019802f000209d41318279036e198c230804908da12046718caf18c2343c2a290f51e1a313a0dbc26304ea00cc017800108c209c401d85890b1e017c2ad81b308be177c1e48461078216242099059036e134c21982c508e61062162c3c10b02111c07184eb09fa42bc162443387a60f2417a85890b1e156c1e7837518e231d46458c5718da321c1ad854505a62dfa0dbc1b708ea31f20dbc47518c632cc0db8ce68833317c6558ce1036f197c1ac81b721d90b1636889ec84ab29c4593821315ad00ce12a800108c200cc0408429005e09d413882790e2a1c4c111870b0c3e17ec32084730d16330a12ac3d304e200cc0dd86410002118401d86210abe09d4040802f04f20f0423a84190d6a038c16282548833332c3518d1884ab410c123403384e2098c13a8001005e00cc02481bb0b12163c087c6f30aad00ce01983cf07920ddc23083d307820124310846d19c6331c6578d0f06b611d468086b501c6104c68482c5183a0a845aa4033809200cc0dd404988da11cc677403388c200ec1e983c10b02163c2ef846d08e611d437a8cef1a02041424086b501c614e416286dd048d00be000827504e2098c13c8ce9196e333c0178d0500ae18dc019825506a60d6c69284190bbe18fc690821d0f161ef4087810508c20f4c1e085810b1e11942348cf51a26120435a80e30a720b1436e804884ab095467444198376119467a4255996e341438f8789206e32040e18388806709e41318cb7005e341413a8ce918ca17641ac8789206e33a464081b7071100be1388279199e098c65b8275006600bc65b8ce918ca0d641e783c906ea0f4c20c8cb719d231941ac83cf07920dd41e98254806709e41318cb704ea33a4000846104e20f4c1e483cf010234941bb835b006610cc12ac2f307820f2412a4433806609e41318cb704ea33a40008461010234941ad83cf07920ddc13883d308330f0427082f504ab104c5bc403384e209e46678263196e00be1698418800309e4000802f00663412017c00104f200bc1318255196d00ce0008279005e3f3c13a8ce904c632dc1388ccf08663194389871108b230ec168804f03aa093c850862506a600cc692445984f2098c13882750002333c214802f1f9e33a465b87150b260f542c4858104461384690863105a6094422c835b065e349222ccd21199e186c34e8d1c8867014c2ec8359043a341412784198d5a3482019c5550df5001e182896a8003098c1388275005e1ae47e783c9079e329c65f862d0cbe317420c88071ffa00cc1bb8cdf06b6428438f8cc70e2200046618479179d0006000803b1b1e001c8698c490a3e336c1a281c71ff500ce7e78cbf0832201c7fe865f18ba420438a859307aa16242c082230d96331c214864501020cbc0dd847d0c36187c6618ccb19aa00cc66d441984461062017c27504e2098c13c8223100a00bc6678ca7197e106620c8cdf0c5a207466d87150aa6330c86c87c319aa18fc35a8cd90d42332a20cc62d0c9e43643018cd5198606ec35a8ccb221a1a84663864119b100be3e4827504c609e435c8ce9196e00bc682910d04f2098c35c87c9005e341420c8265196d106613c8d2504c632dc38a871105960b4c3238d2083771c543898223084e18842fd40338c0e148424c8432805f09e41318cb704ea09c438a83d30b260f542c483c90b02163c11184290d1e33d40198d25065e17f430d861f047a14d468e8d230a42434c219802f092e12646118d13214a11f41798c3b05a22e42019c27904c609c413a868f19ea107c2148cb719d21c5438983c9079e088c370863506b60ddc22c85fb0bfa186c30f8d1d1a4600cc3608c53083234840dd86ad85a2138461d41bb996e0d6c31a805f07a60f2412887890f1a1b9429f81b3020a13840428c6505e606ec523441985a6196420c4459996e0d6c1e983c90c820bd469082d316f611640428b7f148e15140e08c65020a314a347c429196e33a438a83d30b261c4c1ea8589079216041e782230c4211e419785fb1a4a0ddc320835b05ea34841698b7a8d171a8c67e46638c5618b465746478c7e1a52305c6a31a19173631b81d51fa210d22d9c29f20f9127630e849c8b5b100c28e45858b7a100482c458383aa23ec3a087868ae7419438f456f80b2021a294c6372129) (ReplayFast.packedGroup 6 0x111a213c3912081107653489e504322b3a20cc03d0889083609a81c70072083220ac66b0cd22d3a1eac127183d0f3e01c805b038e021a1c6c5110a690e2e262842f20d90dd61f280a91b7102ee1e583bd068d02d600280b501750ad606a82b486b30fa418a85dc86730e3482042b5856a2212055c30f01550cbe0a0809b03c505de1f0817681570fac2094005800a02aa184c17b01ae3652155c4031b61093e3928516848f103c17d42358ed22122117c3fb07a107ce1fd84a4832b254420a41618da63812055c06310d21d6c49b40218636326a00dc40f0555004e2008e12800b006c00285f30bca004c0108c4102a2217c2318941015604dc85b88f90cea0c1433481610b56229406580a504fe35aa0b0c00502a2365c4a340ab800a054423189410b72175c0a88005114a310442f80130042125c05280cb032a02aa0a8c4ff0ba504b682b80fd89aa174a00dc00501fa006c48e40fd8852109c27f848880370eac2f285f7003616f420085cf082e169c1f380528037174c27f801a80a71b7c387401b80a60eac20d85d3003604b2029c0530ba5006e06a80ff05fe13c4002801b004203f409b84fb061a0f5464f88e10eb216643f188a4825b001407f87e1026e13ec4a083d5032a1d6445280a5015719a46a64053800a13fc281885e804b16dc2ac40058036004c213846109d6014c232846d02a20094055808701fe04ac09181270fc204b475e8f551bba35f420d827504da3c3c79e829d05a20014184412d89d6004c230801b0156021c09581510502106a055c1510156039613f8d2c815701fc0128427085204b4275805308ca11b467a81511d7a006c01083a91796106c18780e50b6e1ffc21580fd0b5602ac6ee8c111f2e35f4080837481cb014c232842708da00940a883a9083609c47878593179617b42fb80e50ac215042a18f991ce2071c2d98e31066a13b41f3890681cb109c029846508da05442f685f710ca23a438684ed07d6304445780a31af90096012843301ca05441d6805308da11942758461084e10b40f9816111a2100410785c720b2071c808850a83e7109c75e818b84fe106a0b0c0250866054407281f3116e085403f886881cb223c2b28958804b10a4216836109d6004c23080e502a217cc2f684290036008420e85bf0dee0094043850b0ffe0584187869501fa1b120b0c23502a10096012801b041e01fc0d24151926e0544029846509d6109c0b0892f0aca15842a1887f125216cc27d81c7124619a473941618b7210b421485570a7e12620a8c937079e13aa055c5f30bca12cc33a405389d602ac0c5819500a602ae05584eb050212e4230827f0036004c1174053815609fc029815104f210a446e8161060e216c03f887f0aca159c49b832f125105867b18ef1054635920a8c4eb01560a0413f80130042049c066841b0315014e055828104fe058402983e912d1014e00980ab08c213ac13f81610586049c00d808700a605440c5c4fb126d058613c80aa80a7014c27580ab050210a42138f7f04fe3d4409181271d7637646bc81c304f209bc03f8f0b1e7621fc14e82d110ea15ac43c405389d602ac1408429084e3dfc13f8f5108c2006c009808704de09e40d88f0b00a639bc0e38e2f066a0e2c3da902d09be0a7c14e8f8f083235e2029c429084e3cec1ac805307121ecc7e7821d049e3e4416884d51bb102ae27584610852006c009842701563e340c580870362058413d827104d2164c7858f3b01c238bc0e38e6f0cbe0d648764161884e10a40558f51084e10a40558160846b004c230801b045f34b4043418b8852109c0958f5102c31ae47c640ab89d611842f284290036004c23980ab010e03fc0958123024e3b1c7b08de11b0a05847a082d103163c6413a8f83038621fc43c856b0672091a0c5c29d0a021cb20b0c4291b0a3d84763826d04c63e0c78c81c3053a21fc43a83e90826047e1e282be815710a423980ab1e3201fc23985e50852004c1318271023e091c0b0885b11ba062c41d8c11113e028c6c2418b91ba216c21480130042248c06680a71b0905862148f611e820f9c2ee878f0852006c01080fd1bc20b4446c830710a5047e21484731ec23d04275811f07d217740b08de105a2062c42981071d8d062e1ff908a82c3006c01080fd09aa0ffc7f3411f885211cc42d811f0316361208fc85b085211cc1d78f83084e10b40a880c7023e38cc80885231251047e21481c71d8e39dc08f8359118a24dc39a890c82a3004c213842d0042248c06584311252058411740ab885211cc1d78f831a0a109c09684eb002600840a88f4100fe09a47b0843910b608d46c280ab1d8e127c49180cb08624054494449f818e12d408f842b118a16f449b40ab8852004c01080ab11b910e62148473075e3e0c0a884391e8102ae14f80ab019910e6134841a846b10a41348f61031704347634151849200d4307822b08520e040a8877d0efe40dc3e7818b08720a0c24b842908e613ac230812b032a3e8424f85391b09062e0d884730a460e247198359038e39da0a8c381049200d4307842908e613ac2f9843502a2062c11a829b1c663e8c196858f1ec204ac2a98d85046621447d045538bca004c2fb80210aa603222c7c22b0fe513ae21484eb0b1e1194239846f1f3d13ae140827f0ba613aa2ecc5bd0baf16ac2e745b3884e)) (q (ReplayFast.packedGroup 6 0xbc72542098412098c74f420981ea00ac09a81c704123b74300805b08c2048c1b88ecc841314cc81541239912322c0c3847901ea3b5a081c6bb1d5d03d607a83810c9a00ac1c3870a81eb3ae407a82751d2903d675c80f504da3a7a07aceb9016209ec75740e384d23a7a015c0e31d2a03d40158eaf019a3b5c703826904f63a7c41f8eb881eb033476b846d08ea3b3476886b509a2000c34b8eda81c700ac1388eae805700ac6d580cd1dae02be35d8ed10d46048a015c0cd1dae00ac24181d4805700ac74a80cd1dae00f407180af1a9d038e302810301160a7424486af092e280c00140afa11e1abc001402b819a3b5c7038621015e00ac6a782631d3e1ff43c587bd01ea3b340288ed10906038a057c2630c42033476b8e9f0ffa1e143c5873f0f7a03d476680511da2120c35a82c901c6000c24b8d4f0206022c05740f5819a3b5c3108c89191610a432080f4819b033413c8e94819b0334090c26f1d3d0336058827f1d5d027e316860501623abc02c8121013e3b3423580cd010a09ec75c9101104a392c703813506e1033601e80b11d5e021c13d8eb90c5a440441280cc813f00f40588eaf02420164316860508f2021c13d8eb908ea209404f80cd9c0e071c72540b19912322c0588ecd019a3b140c3822b1dad075635d8ed082173b5c26880f58d463b6a066c0cd01ea3b42066c0cd1b5602c476686a909c23b6a07ac0cd1b5602c42698ecc819b02c4766804f019a042c76884d11db608743c2902d060e10d2066c035041207546a78037009e02c476684d1024e3b6c318821d0f0a40b407a843500060a6c25b80cd01121dca0eac04f0c1e02c4766829d0e5a040c045877709123f3c24d821d03a908ae0588ecd041b1a8c35d81d59db6134476840b1816207542328ec484131af476841d5816207542348ed083ab075437c84970c6e015c17f822b0d6a11540018d4f053e08cc01685830eee36ac7e7821d0247135476d40b183aa18dc02b82ff04561af47688123090e02c476286b508aa000c1618d4f053e08cc4d587771f9e0c1412940b183aa113416280b105023ae20eaced703aa11b476b41d58c0a35a2091c637024e048c6a78dab053a00b40ea85830b9a1e1424b8ec5205a1be43e08ed6816302c41048e06816318dc02b820d0f0a1f5488880b10a510b167668281058a392a22ec4d305ed112e703820d100d10fe32a8c7a880b003c00581aa8543161c150439d8896215a1bac5a306e9004e1f3801282bb10140ae438d873a14f219cc3fd06710c462d3838c80a311ac02840018002324215ec3f705790ace543885c82bb0c440ae42898c220a22122c3e310850776308824483b70fe415940b589fa05e43fc81dd03b6117405a8027087e41fa192c40305f50c262d688c0849b0c941f680ca834b089c114871108060f5a011c85710f623d400c802308120dfc48581a5049a0c2446043258bea179c1138223057e153419244a992660e9c0654489805a18a483e42b5856a22146d482d31b390446088889a8543163426b8556853f0a846a2829f1a8d0dfe0ec837e889f0a04244437f8e22103c3af424f90ae0c1c46d41618cd619a447140cb819605842f385f903d21b7c008801907561d6c422808682e317d42f382270446316c33a82c682c3032c0b5824f10ae364c43d89030bce004401185f90dbe05c40b08924849f093c2d5816b16a2215a127c5930196226c10988c1049e24e20b0c14b02c105ae07f816b0b7216ac25081d70196004401185f9101a17440b887e5089e3ed41e083f10952165a0b5c0cb02d60dfc43d844b8432226a1bfc5bd101a164c1bf892482d7032c54885d303d2008c065801102d6179c2fc86df124a06dc22585052239164e065887a849f006401185bd049d13a62fa85e71f820fc433a832483d316e440640cb8b26240c1d784e908c6247c33480cb0b56365c49c40cb913616941ef80ff0bea179c0088223003e19d448f80cb014a07a46ba45c191b603fc008801f113603242d680a31a99164e1d785e70bf234b413f870f0b721572274c07f0bce17e442b83ad1a5a09fc387855d0b7621aa203c5a71b2d06160088019218606121bfc1b11206226c2b1892b06fe242c2c9832109d10dfe1128229080e068c37b837e8b6737ec2328dfc8b5b226c10a88568a7b066c29e459392060e0c43d42a38022007c064883701990a8615182a11d0d163e19087c68b0b029c0528aac8abf19ac33489ac802b005400580ca8abb203436f455b8b3a1d1a2a9c40b102d14262dd86ef09da365c2e9857d0a1114e61ff830f1f8d02ae1ff80aa8a2f0fac2d587530a2e3ed2055c3ab015514d62dc855d0ab613442be85ca8a2f161400287e08a171a6c26a80ce8a1313442ab45018b7616b2276c5c10a5513ae28485d289bf1a34343842c898b018c43344b98b8a4172057c2a1015d0016047803f0009123e378848e85830a347f383b9058112d610a8826896716a428385d0895720444064005800a190a07cc00501f10b5600282d4830300140c04193800a064a0dec005037912960028c28893f00143294499800a1b621e6c005079910e600289f481ef001407b40ef800a03ba17ec00505f902de00280b688670014742442f800a428a216c0050bf5009e0028026832b0f9c0ca442b8b8212aa214c03d00be11e422f855f02f2) (ReplayFast.packedGroup 6 0x142c5f9422b8b4a20e2114c847104e2daa111c063043b27ac10e83150451087611182290b3e26c41118a070b7a03444068989002628044e988210439088e504822313d6100c80689b11412088c11582ab131108ae1118a09080638ec4e98a070b7620346cb8a010b5220844fe4223933a088c4b982131312281c7268a088453403c4f540458816154c82c818d008908963b5876d0e5e1ebc166422393d6281c50485bb0446175c4c442239412088c5048797140e282424789df07ee0f942d281d113620a1c3358303044a274c19087bb044f38343ae8829184a0cec38d4225812e282203cc5c500f1026604c905e80f314743738078844706b44e1421d88c627f2084c30d0211084630e8442841b12e421f8078836b1bcc374801e8037006c0da895c841313f488441bd87d20a9a0dac01b126a006c2018571012906062a28f9282c3170c0138210803706040b08151003615844a28e4d1145006e0c0801b12b6393445641818302058428f801b02a206f44a1895b0b76100c0da85cf17ee354c2d4890907d2252c41088e6837b06f40fc818102c205442b08563128a04dc4418bf7091e241412c8910837b06040a881bd128a23240eed05703ab03f43f041bd8ac205820c0c161003624b40a88561123505860b0893b080e249a0b0c1e912ae34ac45590570b76074400d894f0ba613c42e785a9129205842da88cd09aa1f820b5c2130c4d04661fb817b01ae04620b0c41f084a108c2d081bc8037058449d816102a2246c00d8d970b3216ac2d4889d124213cc0ea841f084609420b0c5b70bae05840ee83250302125c00d8151083e108c10487ff1b6e05ac12888a31156159c4384209892e05ac46a88b9083e108c05284a3096906062db85cf0b520c944a6401b8b6e175c104801b064a22e40c082150ffe235200dc89d1276086410a887d0036230a104c1d503bb3104192886c83ab310442c41bd8cd20e120c0c181117104663988118836b06d42b38565129d06d644485611119069601e805f010d00162d583f10a9600147da41938afa0d820c2c5bd0b5617420c0c219112105c62d4901682d716942d088a682c313c42e9415f894e41ec81f4123907230542c7412189f61f9a088ceb11d6a119c759410b86ba303a081c65104723f0c0ee84f905221b5c00f40f9814e0a1c180873b048903d639080f481ef16e427d913a81eb1c9c27681a881df03bc07a8a19029e29d207ac14702962b72077cabf14aa05245d74023824e00dc02c90a900460f5205ac6170cba007a008c01101690016008800481c7004426f40d18022145a066c01101f1032e0088180817300440c940b7802206f2058c011094902be008849e813f004424c407980220f32039c0110871014600880f6808b0044077404180220bf2013c0110865008e00880b6803f00442164019804e004600c8011008a01cc06583ef06fe24e200cc0110082007c02285030022006402285ab121d007e0398023003e13a4127401f808a01cc00f80230bea179c23184e90cee0584755404580e624ca020c01100e6008c03f84e9008a032c499401f9b1a215a00cc07312710046011900f00f200644998011004612a40c240118046093401185f50bce236c00886770cd6141c75586bd1d9d00462fa85e70022007c46d80d1008219f40288d4c8033226c03c80230022007c03f88570032027c46d407980f201cc011822504460e74184887b126616f42548283019602bc37e8591127102be1ae82dd069901e603c807300fe044203cc023201e01e204fc24f019225ea03cc0eb127101ce011900e80a319bc48f40238046014418d85d312650146011850300a224ca02ac4fd017e1caa028c31b0045010646d889b0152247a011c05500a2010400cc011044e006400f8939098a1c4406583ed06fe06b40398def05aa3634011407381960fb4238817080ab01440208011044e006400f831d00aa01cc49c8711081a0b540b5407380c6010202ac051063a01042f385f50cee236c33585c111820bb449c405180a20f9c06584c480a301042fa85ef0bce17e4114822300c6015420b83f507fa100c20083ff122e234c480807303a6035c06583490d9a1b744aa859d062a17d42f382250cee23cc1f1866b050e1c6c6eb8dc3187220a2020c05110ae104402040558746032a028c05110ad01062fa85e7062a19dc425866b00820694435405180a20f9c20b840310d501460658866808b0fbc0af82a31a6900be28885bf08b6043a015c02f00563b1406684731dad00be0668ed7008a3b34315802f1d3e00ac762826304da3a5475c805100f2209422540519c9601540668ed7005621047624045808a3abc0668ed703aa011475780cd02150116071802f805e3a541388eaf008a3b340288c991b5501460668ed7005e3a5413880af1d5d01160178e9504e23abc066820d1dad00be0668ed7008a201c017404580563b1401a80cd1dae3ff481682430f82125c14d80450bc2000a022c0cd1dae00ac7628035205a1f047fe866d048500be01580b91d8900ae0158ed7024200ac76b827f04f23abc0588e94805700ac74a80f509063b440918ecd005e201484080511b56027c74f8269020500be0158e950c0a03d423081231ace3b32015c0f5005600bc76e8533036a01141a28fc1010a05ba017c0f508c2048c766862b0412)))) (q (q (q (ReplayFast.packedGroup 6 0x1ae476a423381aa205a0fbcea908e63a8a0c2c6910c92117208bca1714da053c5294007800e292207cc11701f2046e031875b12e9045e07c811b0bc2061451f866b1502393424783251436298453e875b12de028c42381170eba08d4517418581f2046c2f0866903ee06142d583eb01a2393451b84a116ca2a240d482b314cd06160068d4d030a029c0528a0e83ef06640fb8a4514a205dc2758303144629ec755875909e6107a0fbc31b0a02106c75586b90e023b4a0ccc313201d06164af80a912c5046e08d87971501046e2d0875b0cd206143ac80d11c9a026c411811b146d06160c288230f2e28dc528897714461f8418284f5014a035411941858cd216844118797023625dc0528a22823729444bb83050485045e0688c5481f329cc5388a6b091e31044b584f501f228ac1238a17104e02943b1874d035a046c52440f992d613d433485a103f206b4524830501ae045c0c2809b142e07dc07c8a6f033228ea0fbc4f5060a035c2478a5d07f216d433c419987e216ac0fb81d7091e16ec388842b0dde0bec1bb85cb054237b426783311ff60d040cc42b383063912123c0cf048e16ac15943778dde14d425e42b38b92103c388869b09b60aca197c31b1f8d05fe0bf817d16310ca63ad80aa85db0f9c5b241a786f60ddc19481a6855b0e143e940bb855a02ea065c23905da0cbc1a6402f805e032a210c9790152263a177c0a705dd107e0948ece84cf099c05280a71539099e133897c882316144c680a91369102e183884285471684151402380464292081c3a702050fd67738e508663075c198420187ba08021eac3ed1ae5069623c81a487a3169c255422f842608ba1e6c21307a10e7605489a8871705245d44385860a0c1c5a2437f8a5e1b6c00f4297892a0a5a1bcc71510790dc6379864a86df196c31c8694847708ec5d2434f847202ec7ef43458a220d3c1a28086869f00f401c8536868b016c02f8d3885130a2478f433d89620b0a195c5bf20b20674028430d9ed611cc7a9410f8afa15ec08742d58e1a0b543874309807a0dba17ec5df0bd10bb611c88bd1fbd0b7600a8c1e80a71f64029415382a641b216ac61f03690b362be804d1a76155a100c321028e0802110c45704410b260ce832a858f2f045df8431177903161f680c48333066407142c58076188a15fc03d0221096e12d898712e2051c4e842a78902054c16340c78986075c2d880c7091a0e2a026c57d00990a7e2888360853b19cc338801e851b0d3c37f8346850724fc33a424f892a06d20ccc3c3074e24620c8c1990321093602f866684470a3418582be8323064400c4195857e0b0c30887ee8157065417f80ab1a5a093410e8223032908a621f804084470c145c54195849e0a0c0ca41c980b606ba0cac19508c6088a0cac24f0446174c27881c9043a0a740ca85a5173e301c5a086690309065614e80ab03be087420185bb17ee354c40683e9001a08a42f0829f042a06546a6429f966a2ce4589882115f90a7603980aa8393093c0e4828381560c3c69642598b521f420e4c2230156093c10e81c91a562bc20e4d0571c9a2fdc55b8ac307be075454c81d307f6035c7268bf71586415c3408403091e354c56583e906420724554424f849a2fcc111824f043a2b5412c82150ba6142c59242599716088c10e82590b4a029433484f5030a08cc4728b24849f2fcc7268222848713d408b4073880201ec03942298452029c0528aa884532dac0518ae4832b19a43358b6a827304e481f401b84720652004c01b0011048e00d8728815702ac09181ad1511048e055822314de118c526821d060a048c50f85a514fa19a427a8185146616f43f080d51512415c08a801308421a045318a5706f229020c2c0a5042a045a091ce4d151102ae05581850446118c09182430452093c0d68c06849f08740d68219104e1d8c3dc875d0ed202942d2866905462d042ba905f17b20e5c2b585e118a908a61ff8223043a16f4009880d10460a7405280a316d5048e10e82430432088c1418123180e02941278b408247087410c85a5080616ec28081150dc20a7c5cb8b3517a60fec06b817b03fa048c3b58bb50e9e3f1c18a8228853f087410c88270ec61ee43ae8769014a16ec08a85a50f2e0a7c584817715f90a7e14f8575054719a45eb429f86ca417c5bf4283843a090c11185bd0802004c406829d014a0a0c603429d82de08642ea85e1001a353469b814708290a0e0ee822284c71674369828a8487088c10e8af10b76098c57285a90506090c54c4283a0ae1f8426a890e84c716ec08a8acb05062a64131821709ea035c07c879715510a0e009880d15862ba41ef838302960c84369833d04a33fa42bb4243835a2adc08a82511596090c56f4263835a2ada122c301050e09120c2c21d01562b54111818504b3118c5f3425387f205ec0a483d884a316a4282890e84673ee427341858432209c05284f50ec61d345f981ad1716046e182811a81570614119822308c6088c05582510439093e60384f5049d0946726875901362d0410b85ab20d613c4127cb9f180e0c142d08669022d08ce0c28223046609360d68bf28467087459285ab17162fcc2dd848f178608cc5f38243202e2f7a121c305042e13dc08c4233860a085c27a8118822f035c08b87490e961da43db882d06c9061611180d1030a) (ReplayFast.packedGroup 6 0x28471784731c65034e0538c4c814311b42328e30800b018406783eb09fe140c31981a1033a068c08883d3079603dc05c85c303b203c407d8051099a00140ad820b079e307c01e803b051a0284069841d01de380c5fe869f036e1bf46ff40d3807603440cb827f050206542f082ad047e07dc069419781a2065c163c9ef03ef086456c4197807a0c64069827b03ed034e01d803d01a2159c0cb82bf01a607041c182c71bf5065e13f81950bc20ab411f81971a8d0d1e1cf834682b7169c0ad43eb848e01821ebc30517110c6606881eb04b61a9c35c8e3683d70c140f542eb983e2c5a11fc55f04b6388a088c11100c21604250411180c203dc2ff88170b8641640788005022207641eb841704160e7c175414980c2170c2e740058b560014445411180c2091c03085c30416076403085c320b2205c266814906560a8454385ff07ae02e407b82eb0a9e165c2d38319065a034411f8111083a38941a686fd01a7034c6fe81c11d65034e1f581c11bea37ec0698dfe87d737e475b8eb11d6a18bc6c7411186320344712834d0dfa0b2408881c11bfa11b46ff42c9837e070c713846d1c5505260ec83d70b8641641a083a70291082e2ed85ce83d7159c5c4414983460b22030c06300c1031e0a48bb8814f029405382a880c301f44f6809500c20c941f5406180fa02e40638165141607ac030419797ca029456940b9875e065c2e1820b039e03c401c80b9209a174c3ff83eb80fa031a1c7c38f0e790f861f683270dae0d2206dc57d01b50f5672e8bf4874b05fc0bd8b34856f2e341fd8b2685070adc14143918afe206a1c5c14704260f621c4c6dd07a10e165af8303171901f6107807c861f03ac1078be2859b123c53d420d841a07ce10a85b503e50aa65508aab155a0aa42d38aa70ba60c94554856109fe2a8a154cd971555099e1f08db50551099627a84ba84c30c3c18d820d00c62712106c31b062a0c3c106826104ca2bd423189a3153a08542f08b4704ce0e2a132c20d062a0c3c130831b169a1f844d1905709aa118c1c485e1001a2d1c27a82671b1509861878315041a39345a6420d8b72175c1878315063609842dc8265138e264408a8325075626e405585b5041a25f44e080e712ca2fdc23183a484cb0c3c18a831b04c219ac2dc8463070a17841c5880d04ca025c5868215157509961c88215156a2aec19285d3015613fc2b08ab084c316e433587e102ca100454384630ae2178400682cd20ae15e426a84e104c2243c2d383a5070a35846c38d8b09ee09921d2c97d136e26fc41089c0859b05944e38abb16ee0ed41c282cd17350e465838a8f059a2c021c5c463001a35341c4c66b0cd22d1a1c2c0a701462acc2388aba86f710440518ae686f319ac55243778cd219ac57c436d87060c84369836c86d70c140f9425f8776097a1afc485007a4472198c1c106d50bbe15a82f7171d0b861d58df885af0f941ef897e823b023c08e86828407080c41342d187722132166c38504c50aee02f845e856703fc09c402f86f200ba022c5bd00890aae14384c6827334ac03189ed0556282a063c06313d902fe2d884c303ae030438885c509fa123405f9061018d02fe7298139017d0ac616b8b5a84530eac71f409f8d12027c114870882c70fec0b1428f822e0e2c129c14702962b4a08dc01d074a046c1ea40e78426094a02ac4fd00a902ce05980e682bf12b40af428b8af60b32106c4030419090e3348b5a846b10444ff422785de0b8457c41e787c2311c0f34225847e1baa0a9c5e30bbe1bea05fc7110b8a449202ac5b100aa02fc0a941af87221b3a0d3c0c11fbd032e36680ca82ab02940518b4e81db074c0bd822503fa0b441678dea80cf019c7f640118636004403ec0eb17e9004618b8bf5175601f40768b5f17ea0bfc5c681a7164e2b5c008807f04a900462d283fb050e19ac0e983df0022035472e8bc506420d7c11340118cd61c440e983df050e0fec72e8bc506420aec3dd876b105221240aa8bf100222fb20d3c0bf0b620ac41dc84fd098201e20aac6d3116501f618d807d17e9003e007800b035d01f6075809504fe0c5c03e412b808e111a03ec12b04f605540d88235051601b4134807d08121bc421b81a680fb118403e81b104861bbc3864243818606a41218e7a8517020c5f0424397d213cc5f04235862e1782104cb3f17c107961f08e3883ab0c0c70c416383f636f47b740ed8b8a03b4349820882c3124c0b04009871240dc004415580fe034208dc15502c6006207cc3e50da60794409857681cf0a3c07340d181f2046c11a8243051603440ee8a8081a3075414587e101a204b451189770b4602943348db7150a004c1f58a5a854313fc150428b8516075419282b2851716ac25081d5851625bc54090571c9a286c10a81d5145d0a2e0f4828b01a2004c2d0866903ba25dc5428a2307e2296a145c0ab1a560acc20185bb0a02045404b866906a20cc42cd81ad00f20ddc20f8a0d1422284c1bd85b507f6035c3698d590515107e2cd8215144e0fc605283eb8da60a2c1c2c8130aa10dee506818314290dde0b7907512ce096c6f886d30c2e37ca198ca3112e2085450e42b392ee288c10a8a368543115c123c51b0f25090e3ad8235823603e411a8a73019e03f434d423594e6310472680708237046c538422d846a1a9c11642359d5a)) (q (ReplayFast.packedGroup 6 0x2ec00d80950456069a05dc01b00e602540d380bb12da29ec4238797147902ee03980d101a6059453d4021804203ec08483a301a602540d3801b09ce026c612814107ce01cc0e8812d01a229ec53a896d025216a42dd850108060c9482e86ed0eea03e47e380ab147a02ec42485b50a1a0a7406282a70ed6122c2ad412d821202540d3801b0ef62ff44f98403108e3f1c18a8b6282130bb404b80d31b6e034c2d383e70dba0e8c38787090c761bec19386c70692118c17140fb8036034c0398095034e28b41158c250ef62c3c0a083891659006e07d80d3025a1d743b481090a7e067c00d8b0f076a158c5d7401b81a61d743b481090a7e067c009817d074614fc29c8b0500362bdc18a823909c5006e04a81a707ca1d8c0f6866b03ca36b4595801b014605944cb417d8dba0662084c1090652076c192801316650426069812d0ec61ee43ae8769012a0ca4192817d03f203e41fc905f02f627e45d981fd0aea035c5ca846302122fe420882a283f30e5c37b870d03b61e94135833883b70c940968bb282fb3104069412d8eba1da4069817d025a07e40cf80ab03b61b4c6c98bfa833f21240cf41f980e629dc424812901f104b60698073025a034412c8a2c825b034c0be81f90fc204b400d41f982fa006c069817d165e158c2038b2c83b71d843d48095034e08040cfc0f9091e006a0ccc563165905f60be80f901a602540d3832d00e60c940cc80d1028e0e0c0cf8b33076a05bc170419f8ec21ea404a81a704021b341ee838306421d743d587691f7a07440bd83f903b6067c1b183b703fa1b845ca8249050a0354382870907fe09f417941998a1e034a0bec3970dee1c3413f82e481f7034c039816881a7300c03189f7061e2cc406980f907f201cc53c8095034e169420182fb17fe0f341978bb081a702540d3806313ee16941878b3100e629e407d8b9307f6300c21b8bff079a0bb45d8407381a601cc09b40d39a5a0c6c18a8199012a034c00685e102fa35320ccc463033234b40fc8010812b34ac5f0809503f3025c60140959a5602520ccc06313ed025604a8be082fb19a43358b60819b03341a6416988c603420b2c5bb096504a61668a7881df05043fd80ee8037006c0d38199025205a45d941299806006c0d381290bb22cca094cbe3025229ec600817d03f2006c0d381651b7603e40d48383045106665fe8c010252158c53d401b82ca04a453d8c0117c606645d980131666006c3ad89f88333300c2d283e504561d743b1876903da158c5fe83b5166616d40be884903fe08bc07c83b3172a0e5c0cc856b13f22da4231840b17f1006e0be85b50a722e54431876b0e9e14e45ca83fb073e211c1ec8b6902820c5400d4165980604dc2de812914f63004406856317f904a65f18c011806059459985d31a5a13c409481a7040a27e417f820d180508162818c02825304e4094875882cb1004806830f13f2300c39a80f902ca069c5b480a3060e081485b8b94840b19ac2d283e503a20fdc14382ab03aa099c3668333063e05045d983e707420d2a101cbdd04062c7a0aac97f014e2b02092c155024907de11384211331079e2c385ce818f031c5108a59029e2a0a063c441018e2b12069c0d3046d069e5718ae10b76069c50c81e715be20342b18adc83d7150c76541e795c60c9456741a795c62b840d3847115b5069e56785bb101a2b740d3883103da100c6a98d2d07d20aa4130875b048a260a0d3c669159e098c5fb8abe81f32ef40f38bc7034e2f341878137179e393404b8d93158e2e8c07c8bc883cf118c5e641a7979a069c09b8259177a069c09b89d902ca2b1c10c8a5f080240345de8bcd034e04dc4ec8165158e2f1c33484f5014a1f842f0800d1b16135482b8bce834f2f340d38ac71c9a2f3a0d3c9d90b4a069c5bd81eb16ae028c18082870cd6079a0f5cbbd0f2e2f3a0d3c1ad179d068e223849d088906860ef80ef18490126024807d04a9067614383030c19065e5058197012e27b20cbc09513d905fe1f18b5e82c3069c78f415d8d4e39fa0a4c447088a18741e84111874a05fc5e9410f90063bd207dc39307fe0c4c20983bd02b903de14d837b0469034e14d80d3189a028c56d40a18c6244da002c061000a2204250400580c2001410283610afa327a002c005065600142e1816109dd010e05382b101462b42005c28f04a62af2002c061048e018400280cf054217fc07d80b901ee002c02185d903b2018400282a10bfe42dc1dd80f70172107405083ed02de03bc701869f0d321a9c6ff8e011bee195414140a1855a0c742f08eab0d323ab2021c0d102ca0f9c1f4816f01de178400680a1021e034c021410f9a6e086457140a1801a157c6268d3c8017043c03080050b8603ec1de80b901ee002c0b283e707d21784450803d0bc205bc06880a10682007c32a82c481430d042ae820b0c261bfc0cb80a08017002c0878061000a170c82c8817099a0a842ff80fb017203dc06883cf183e00f40f883410222052436f83f30dc6184c17580a104f6065e16481c1057d05261de837f07da0d52088c0b900c203dc85b82a1019e0f3c0058c1f03e200f406881110e1e028413d83a704b607dc1164111807a034413f8281044a0b1c2d9825b03d63a8c2328ea4821f043c0a440fb800a0f0403081d902b6205c2668a38800b018400288168143) (ReplayFast.packedGroup 6 0x120c777847d1de209b406e8ede8187041472740a19c9e06e474340118022000a01cc1c31d0d00460088ef100ce3bd40698eef0df2030c076804b094e00046478507014200e405540a18b6e0a6201cc03900223bc40338ef501a63bbc06185411df61bf41e8403980223bc40338ef501a63bbc37c80ed0096141c061852d079e00947278543015500460008c8f00be050c02584d11dee000c27d84d30a0636bc0088eef01ee3bd4330853f050209bc7768edf05ee0b6c0508789204a00e404381b1071a15a4290852300423be47058b7d0dfa071c1fa4039807201ec70581c101a1004601e84470832177c00841438002323c05e80cb1dde061c77a41378f8a435c07e413586a60dcc38f8ede81f3420407c412f842605da08ac219042e2a52051cb23167a1e5c57d813513362cec7268a97014607442dd8115163604bc1d5841b012e098458883f7064219ac0ea41358eb62c8a097c3e507c60aa207dc7bd01f5013602684a0825b07ac7244127824e3b1c0698ebc825300f40d1412780ce03dc75d412587ca0992091c9e9023f0854591408b8116279a08dcf1901a63c3a08bc57f03cd044e7aa80d31ec1043e0338f50821311842b640fd88c2114a07dc46108a103e62309082803711dc00d40f788e6006a07ac565003503be2b0801a81db11a400d40e988ce006a069c4650035032e23a801a80ab104402a40c78fee043a005c00b022d03161f383468143013c0504017802e046a061c61506bd011e02384470183118c00140bf8c2a04aa05ec46f003502ee28480028167159c00d408b96420854568407d8cd22a5203bc5430a8239aa039ce610a8a3da2036c5b70415018e7a381071ba5015607b8b6e809304940aa40298a22445c2cb401f9522265410989808023017c265815b08bd000e03181970006007c1d38010803f018c0cb807317ea007c3c0842b00fa03ac53881a9018600a432b8208805300a435c815c805339a434f8e64803f000c1c08063032e01cc5fa807d074e0e6c1d78a71005201b402a86bd0d66007c04586ff00ee112417d82b7070a0ee45938bab171a0c841ef80ed009202f4400828b03dd01de0d480c300ee39e430b84fd1e3d022e00f80550006018c0cb8073073600a41d78a71074e2fd403e808b0352030c74081ad00e6018c0cb807d056e0e1438c8b2717562fc436983cd17da0a9456b408b80e62fd4377870480ef06a40618e7c803f01540018063032e01cc1d3801117ea1c0c32a8277003e01e4031819700e62fd420687370709007e31c865b1fda1f6c00f80c104be412c1dc811e80ab000c031819700e60e6c0368029075e29c403e8b2702f60a041d38bab00220ebc1cd8ccd00aa39942a38275026a3bd4710814702960cec56b8bed1eee16bc017406d80e62f1202ac1a901863992014c063032e01cc00183a700222fd403e864d0d721adc3558029017601547b684d11ec501560cb83a700220ebc38880550bc23c7c14d823d0c3202cc03684d101060c3400d406d9ebe3bc47a884d504da01dc0368127043e00d421a8dc91e6600646b28777009e04bc045812280ab13f40088f5f010601dc03681b302f2015412a816f018e37da05dc063032e020c033c46d0035000e0398bf5035a01cc031819700fa2c9c0628bc501762d7c335817f17ea0e145c6800308562fc40c185c5099214ac05f85e102ea019c02040bf850e074c24684fd09ca442406a80e902c607ec22f869f0d4a0af432b8f84800701cc05d8b5f171a0a1c1c28063032e01f459380c5178a0fe4335817f03a62fd434380030dde01045f886550306019c428870e80cf195403380110db61c3a033ce6700fe0d42001c68100c6065c0338003017e3d3c1ad835705bd02fe00880d30caa225a05dc07317ea02ec0d68b8c8177018c0cb831700e601f45938bf5059602ec05e80cb175639745e2807f017e29c40bd838301de0a2416182d1047a01e2077c42b0352397c3538e6c8197018c0cb80bd062e0d3c7ef815902ce01b421740bb80e6018c0cb807d164e0fec18b8bf515ae16940758a7104aa032c75080ef175639745e2817b1c7a0d440d480f501760bea077c3cd07062fc421b8bc4819701cc031819700fa03ac12a8a7115ae0f9459383fb062e074c5fa86b301961dac0a183d517e22f1421582fb02f602ec0fe8bab059e1d9411540cb87ca16943a7882b04561c6c0658baa81d7018c03f819681a701e407186e70dae0d741398706818b01cc1ea40bb84720c5c1e183c50e6e24640b0409587f205ec1c5407380c61d6c0cb400b8362002a030c40520f10086218801b8036357c00d8be300422f7c07f84bf05f5008600d8be317c2123c03084970042006c5f08095034e03e4039820318822792039c01b17c601cc07589e480e7006c5f1840f00c2008404a81a707ca2f841df80a50ec61d3485b8b850466044a030c01b17ba006c5f084fb0b52243c5f1402180362f845f185bb0b1604dc07e80ce8037034c00d8137041e01cc0b4801b026e0ed401080ab012a069c10c856313e5008600d813700e602540d383b101f2008400983b5094203bc2e985990b52140c068821913e227cc4e683e50cd20db2010c01b00c204da00dc0d30042006c0398095034e004c1da81a08043008400d80d3012a069c05d80c5104e118c5d640c58042034c62089cc8177))) (q (q (ReplayFast.packedGroup 6 0x7760698f9e83b7019c07b8f8a82b7148c091414b8a220752054c0a9024500960a5869902b5000e012800280c7018c0014045808a000a094c129000501360268002807f00fc00140ad815a000a0eac4dd0005074e7ff8002822f045c001406d80da000a0a4c149000507461c8800281b7036c001415182a2000a0e0c5d70005008e01180028243048400141b98aa6000a0d9c311000506ae1da800283531d4c00141a78942000a0d1cdb7000506864068002833f365c001419d993e000a0cdc1f1000506668108002832f16dc001418d8b72000a0c3c5a70005060e27f800282ff173c001417d8b56000a0bcc5a9000505c600185810b12173a0b7c4d108b905ae8358002826734ac001412f9c7e150c759412581ea02aa04ec09d17dd03ae4f48bed08c603aa081cc2709cd03ae5368be5216e0f5c5f680eb15a639345f740eb8432049204ecbed0ba6103c5f685bd013a205a012c519004901a610d806881ab03ac0cd8103094102a6010808a8027065c0f4801281470e5c1f386dd06461e9438782730691004e00980d513ba02a400980a301aa27244ee8033075a20844d383e916da278a06ac0a3032e123c06a89d7029e281206ac0d5032e0e543b386cd091e05c401940d58146077c0b7825b032e123c0198b6507d200342af85e1082234f2051c2ed0026277405180a981a2278c05d85630439028e5fb89e28027065c0f4801301462812009c197002604cc068401381aa004c05180a8800b1354269800481ab05ac06880d5014600cc64d831504c226d409789a082e30dd44da40d581aa05ae0cb813382a21d9c28f80a3006600841088bcb0abe17840ef800d006610446bf40d581460344054c9d70da60f7401982510401028e01980970152028c06a899310421e5c4c740d583ba065a051c0a9032e03540ee80a281ab101c0cb40a9817608741fc80970066168c05480d104260f340b5876b0e9e18f43cb89a48153025c0ef82d7011a0fe420181970b7607440198d2d1aa620341f489d1135e157c19080a903aa0982046c0bb043a065c0a880ee806700cc4e789e7012e27fa019c17101a227fc1ef80d51332074c0cb85bb091e02ec72689db043a261419083f9030616d42d289e7080614046a9880d0dc20fa44fd89ad0abe1b4c286814f0e3620a441788330f561fac09987bb0ea21ea47de83670a920234143833f0aa200b4019417181aa26640cb89ff091e02ec4ed821d0b6a0254726898481ab27fc06a80d1032e16f440680bb13f6158c05540d593ce27fc06a8359135903560cb840f027226140e883e50e6a276c40b80d513ce415c5fb8681139e0c841ed819d137d05a670e80d31c3501de03b80bd01ee3daa03bcf5301963d52039c07700e5059e03380d31d521be4751404580f60112084c27f04de0bd207dc0fb0212019c7c74105820a08541bb41659d7e034c76441638cd2279a061c27f04de0ef41dc82f509aa030a031ceb100c63d1c011810d1add05861dc886082bb3e940698f9a82b73d5c0698f6282b33d9c0698f5a82ab0d6c015414b9eca034c7ac41479e8e034c7a441439606085455741378a4e3d5a091c12315a504d613f8000823f101c0014113804e043e2e98002821303ec7cb4105855219b41bc41038af615f43aa40ff9a9203dc6a540fd8dee109a07dc0f701a63e8207cc4a70a6103c60b4800281bb138404082f8818f044c07b810e81870ee488940bf92d60c1c51d40ad8e1e3f2405f8310814302846ec80f71bc1028606980671bb900fe01f84632151024e69880f71a65015e02b8d8501a635f202bc06701ee35e2028cd7b01ee3622025c11f15a500e607f80b9015600e4871818d00961a6a01cc53f216e395407f82ad00720acc17f87350b7a0ebc02b811704720f8400b80930e1a195c328810306de014403d80b0812731cc5a4408381fe0bc2034c305155d015e3e885a9022e174c1da87350b7a0ebc02b815300a6195c32886fb0be217ac33a80511fae416401182d080af0ebc3e885a9022e0ed42de870d0e12195c32886550dbe17c42f5867500a23f5c82c81cf01e243ec1684051831a01a4277804b80f6014201cd0b700722f2c3614039860a0c1c5a5402989f6000a013c503000500461e88002800300041a980390022020c23c8ef1090a3bd4315804b04da03f2000c0930286024c0d88083007a004423c8001191e015c050805b020a406433d8ffb0b86009c2d7843d0a62093c01440a18142024a02bc03906863be4008808308f23bc42428ef50c56012c1368edf00ae04da01cc09300723bb2049c011010611e477884851dea18ac025810901f21fb2041c0110106012c06e8011044202aa025c01101060374008804b1d0e174c04981968097037429f80ad0096004406380c31dda0374008844d089d030e06e853f015a012c00880c3018f3bc423f84e1018d030e00885410a863bec72780c306e604d476f878b00ae18dc07d40c3802202142a18e4f01ba14fc0568059018606ac0d48e0b027a081c0e08e8701a205c421d819720de024c77740dd8022121c23e84831dea3bc477780dd1dda0cc470581470a82150c0618efb1ada393a0a3c011090e3bd42418eef08fa3bc43159067002203747768809204a00e408440c38a7e150c06141439c1606fc74340fd9dbe015c07e81f50fb9037600884871dea) (ReplayFast.packedGroup 6 0x177c15d402b805600b409a402b8002031c26884d30022000406382bb0c4a01ac1be802503960bf402380f70055011e7ba8dcb1ef23cdc7a68f7306b6013c16d82570f0e203c32c868480573d5434f8f5880230004016802b025211340634001805a044c00983af000202ac060802b144a1be4226814b0022011c24380cb0266048c026808a808f044c00981391ea6387c0ad8ea6802313c40874001820a021429f8661022604e4016801301de00047a88ea30a823d7437e8011013a048a000c0850a7e19840168169075e051c0d88279000200fe19a80df026100d67a98f6b1e960cc470f402d838e00960128743021e060c0878029021e00d40898025005a06b40c681a1083200fc15d837d030a09ec386403f8272004c0368126805b044c087818d002600d40558139034200fc089818d02fe1be401a8661015600940dd86fd0caa1c0413c80c3025a04bc6d98337008e22040578f1f0d9230ac1a4802c808f00d43308113015609e46d9812f025a0cdc37c8139004a0474066822301e600b620a8164804b044c0ce8035005a01ec0428013015604e42be8187008e0df401f8c3d21c602c40a982d9075e014c31d827f0049011e087803500de011c23d8240808f02140bc8187083215ec2be8035005a01ec00980ab027203a405490e320b202c41e1813f039a011c1258072808f004c0bc818700c500960bc81870832009201fc0ef024500d601581a7089a064a016c03f0732073c0558085012e0df404180ab007e0e64042809706fa04bc0e7835300f604e40d886550dfa09e4137812d1b66042c0c680c1008e06240d08035005a05cc2898d48807f02ac1d7803f012f1c3433081ba807f030401f4083824e0e1c387403f81560ebc042837d0272073c01f81530256049c31d827f004b1bec2f58369004900fe0cf8083023e1b9c0bc837d0832049c32a80790082038c1dc8175110200fc0794083821e21dc26881ba8027043c0c1801280ff0eec12e401381ca030403f80970272004c5e58054802701fc00984d3027234b405e818d0202015a009c07f010604e469680bd00260ea40a180fb06fa1c320a1c18d0203068420c40fb8142049c0808056817b0c540064097802634b403f81390752383c0cf8b6d09a209fc0c3817907d200340428419024e015c26a80bc802734b403f83a9021e004c707819f012e047c268827f02f21c3c0a1813b0612021407d401380fe04e40608012810703943ff810f0182068c1d4870f0612020a0aecea500ce3aa20acc17d2045055e06a841882ab0e744c040cb82ce3a9205ec1010141014602880cb017a35f20a4c14b02260f3c14f4071818201c420c407d8286085c10c807c828719a401940138026263209bc1c301a104d601e8148822f00a4222410581821be207fc11701fe0412012c0250d661a9c0ae4117822e03fc7b9411781fe1a9c7d641058d721a7c7bd40ff8d321acc3558f7480bb0ab418e80c68037017400d40f38bc209e413f819481d303a42a085431ce903a60c08e6e81af050c4dd40d5832e061c1a24071830e05aa00fc01f00e1029e09280f0812706340d0405d80ba034c7c0406d80da27ba045c1590a4a05a202ec44d01d20792015c02b010a01ec06081a3088900ae05c80038182000a00dc1db1f05000e02e807f021e006c00181390346020c05d8085005601b4093402b89a2134c04580a900562ca45f5822d01ae00841858b9a811701b475e869f1d8101b6594821515b1017603f810f0036020c05d89ee800701fc09c85e100fe021404183af01760354006800305260c7415680c709a2116c14b82d500b9000e03f800d010a01bc03d81910032073c001815709a2024c091808b0042029c6be869f00d9029e04580a713dd024e00680ff008627ba041c0bb010a065c03f81c11a5a0c5413081a704d205e4079800d09a61344041805501fd020e2f0809301063d0c6f482db1f59024e00685e100aa024c03682db0d2e3582079c085024e01fc3ff83150bc203ec041c1050abd01b607b8d808057368c07b8da6803709fc042807f1a5a006c01580b9018204cc04580210346048a026c6fd00d900ae00d826f04fe043c026816f01e6020c01540f39a5a02ec37e81a31d9614845f740838dc201b2026c1a702f2068c00d827f1a5a02ec042807f009a018e4f783d700422faa026c063021e09fc69680bb1d4a134c0264063834e15f40d1801b04fe34b405d810f032e01fc26885571d4a1bf44f781df1d950136137827f05dd006e13f8d2d017609bc1408279021e021406a807f0362006c37e804d00da069c0e384d109a605bc0bc80630106055415a8b8280c7018c4f74083810604d46e38e1b1e623d7419a804f2229020e04186a71bbd020e08389ee80370214326810f09e2006c3ef874f04fe34b405d828100fe04dc09c81a70e1216640bc80b90fb603cc2aa81cf02822ca44f78ad9010608540f140f3832e01fc0d3857d0172045c09c827f1a5a02ec137807b0ab23aec79d8f5109de3e440c880f305a6050c4f7413784fe34b41408655021e01fc0d3870902f206d414a816318260ab409b416389a2135475d8f8f1ea23764083816283b703dc7bf415582aa3a6a076c0ed0196076a076c1dd01da02f47c641dd83ba3e520f3c1e701a603dc71941e79c62019c71741e580ce3dfa0efc52107ad)) (q (ReplayFast.packedGroup 6 0x4c5ae8ad300962fbc0bb81ad1711001e06080190007054400280bb17de03040048005017605440608419003a002c00680110bc22fbc010802f1afd00060608005000207640a880030172001c027800981660342003c0070182007c01240038126001401f800301de2fba001c007018202ec06785910dce038c06e8655087e1064004400182a2000c003870d04fe000c00d80051652003c00b80c1000e1c24366870d04f209bc161809b006e04cc56c80150086013408e8033085e000417986b30051005e001801b000e1c24366870d0caa030417e83690cea3c7c05a82910212005c1f68026802f0304137827f0caa19d41488f1f0cca001459480f3047600b401d801d0046011401c400f8036001c38486cd0e1a030400283b9078e0f24007802b0cca0bf41b480b501e600dc15c826f005a05f400e8035002e0124157402d81362b64026811d0066000417b80288057001c386827904fe058200dc0070e1a030426c8877001f09e41dc83c50fb601d2001c0c10266050c00180bb035a1b9c1be800f0caa010403c80e3092205d41dc8039007a03ca001c0c10286001c0028ad9165200cc00d802b0dfa049c028844d00be000c023867f01a100ae0028ad9165200cc003802517de00b401581b6805b00b40db401b800a2b64594803302860df400d8009005a1bf429d803080a302040934027831a009a015c1130055013e08980ea805301a4014404d82260b72025c04b00510126089856e808f044c712404582260932021c1130a2500fe08980aa802b044c00a403d8226308201dc113031a0192006c113001900e60c684ee806b06342cb4033842a00a2017c66d048500a6089800513de044c002811f13d2044c0464025830e02b200fc187005d004e009809c803b044c09c40178226017c60f400b8226010c0aa8032800b00140a88006800b06340d0815103161c340608419001e002c3bc8005021d003e1be8008801700740608419008e044c0c6870d0382004c060802b0102017c043803b031a044c3ec870f003a0704009807f0cfe03140df807d026e1b8c716400785020094003807101d9001e1d783ab006a0a0401283af04ea09ec1d583a704da002c00386b501fd001e08980d10012031c0cb834106e2001c05f829d0581002e0898017003e00d40078009029204cc015800b03cd003e08980d1007a00a42b780bf001e057201ac11301ea02ac06a80b3002e2fba00fc4d505ce048417480d10012031c059814902260f5c4f44017822602ec053400f822605c40dc801f002e065c0074029895e0cf2013c1a10dbd006600c80d0804b044c01283af034a017c60f8199015603d4068402582260a040cb80bb07560ebc0128029034a035402f80db0226307c0e980d100a238940ac8011004e02940598aec804f02cc0134029804a0742013c11313d1009608983af0052055c01286ff075e00a406883ab017606cc0134031836e2fba013c0b317dd00961408705075e00a426883a704f6044c06a813b01fd007600980f0803703c400cc1130249005e0eb84b10352066c1f780f902bd003e0048093007a045a004c0ed004e02ac093803501ea079c00780f1006203b40138139008a00c41d7801b01da009c0098139187a00940c7805b06a600d417f8995130221540f08057006e0064044808f012202842ca82ad01ae0e3c06c89cb028a0534004400f81ea00d401880ed004e03c40098139004a00e40e4800f003a04f40ea8123008a260401f81e1002e032402b4045820e043405080570052047201fc981029e272a01cc03101da009c07a80f1004a04e400980391302078402b8037016e023c34d89ee806b03b40138125005a03c2018c0ed004e031c055827b003600c40168e2500b203d401a4031809e031c0188271023500c602781e700620cd407680c70092013401380ab01de00fc06985431ce209a479e857306a6018409c812700a608c414d805d008a0724091851503a9014e02681e7066a037a01fcf8d04e200fc08d404f809a031c0f380f700ce03841388f0a809b031c13d8047808e006a024c0c7002609ec00d80f1008f070c093403582420342015c16d1c490046087801117d600ac2858b208057009c019813300222fac56880bb015613c40d68b87060a07ca008c1830056004400980d1166e06ac0598c048057004c06880270066085c008813309e22b9c0158bb704561d8c3a6803517aa0e5c00980d10066085c02381bd0ad60bfc53f8b98808f2b9c019805516de0c1c0814035804e00cc10b838302f60712015c01301a2009c019821709e200ac2da80ab006a2f5429c8b99060a046201ac7a507fa06bc13580fc80570e8c573801301a2009c01982170056028c3d28c050ef61d743b4836504c100ae06880270066085c5ea83f901ce05ec1ec8c0502821b7438786f90a75004600980d10266009c01984f11c1e116472e80bb0dc202ac00883510222045401585b50f2e0eac01a904506d6098201ac0bb015616d472e80350b4a158c023822f012a2df404f8bd0808f00342f08049082a350a01acac901322b02015c01301a2397405d811108b20d443cb85e1001a0ddc0fb8d428023383c26a87788003021400884f1000201c42788076802302140088029075e00040168071006900461d78001005a00440158f6b006a019c01e84471ebe) (ReplayFast.packedGroup 0 0x49800102a20014001803f0182001c00e801101de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28647 : (runProg 6 (evenMask 217) (s28647,get4 s28647 0) p28647).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h44 h56 h62 h64 h68 h80 h84 h103 h108 h124 h126
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u62 (R u56 Z3266 56) 62) 64)
  have u48 := (R u64 (R u62 (R u56 Z3278 56) 62) 64)
  have u32 := (R u64 (R u62 (R u56 Z3279 56) 62) 64)
  have good : Claims4 f s28647 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3773,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z748,Z4883,Z748,Z748⟩,⟨(R u93 Z1582 93),(R Z5778 u63 63),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2524 49),(R Z7197 u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u68 Z185 68),Z4082,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u84 (R u68 Z1035 68) 84),(R Z5028 u63 63),(R u84 (R u68 Z1035 68) 84),(R u84 (R u68 Z1035 68) 84)⟩,⟨Z1856,(R Z6328 u80 80),Z1856,Z1856⟩,⟨Z2787,Z7385,Z2787,Z2787⟩⟩,⟨⟨Z355,(R Z4418 u63 63),Z355,Z355⟩,⟨Z1204,Z5222,Z1204,Z1204⟩,⟨(R u103 Z2063 103),Z6572,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u124 Z3087 124),Z7514,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z524,(R Z4757 u32 32),Z524,Z524⟩,⟨Z1413,(R Z5527 u48 48),Z1413,Z1413⟩,⟨(R u109 Z2316 109),Z6997,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3496,Z7691,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3857,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4916 u48 48),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6078,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2558 113),Z7232,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z258,Z4150,Z258,Z258⟩,⟨Z1111,(R Z5091 u32 32),Z1111,Z1111⟩,⟨Z1945,Z6382,Z1945,Z1945⟩,⟨(R u56 Z2846 56),(R Z7423 u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u68 Z385 68),(R Z4519 u32 32),(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R u29 Z1255 29),(R Z5259 u32 32),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u44 Z2150 44),Z6660,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z3259 u128 128),Z7541,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z556,(R Z4783 u63 63),Z556,Z556⟩,⟨Z1451,(R (R Z5580 u48 48) u63 63),Z1451,Z1451⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z7071 u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3545,Z7782,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3976,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z924 84),Z4960,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1757,Z6156,Z1757,Z1757⟩,⟨(R u113 Z2613 113),(R Z7298 u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z289,(R Z4210 u32 32),Z289,Z289⟩,⟨Z1143,Z5118,Z1143,Z1143⟩,⟨Z1972,Z6454,Z1972,Z1972⟩,⟨(R u49 Z2895 49),(R Z7449 u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z459,Z4556,Z459,Z459⟩,⟨Z1336,(R Z5302 u63 63),Z1336,Z1336⟩,⟨(R u44 Z2197 44),Z6924,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3375,Z7599,Z3375,Z3375⟩⟩,⟨⟨(R u44 Z581 44),Z4819,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u93 Z1488 93),(R Z5656 u32 32),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2420 109),Z7099,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4013,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z988,Z4993,Z988,Z988⟩,⟨Z1818,Z6260,Z1818,Z1818⟩,⟨(R u113 Z2720 113),Z7334,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z325 u39 39),Z4332,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1171,(R Z5152 u48 48),Z1171,Z1171⟩,⟨(R u103 Z2022 103),Z6496,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2999,Z7490,Z2999,Z2999⟩⟩,⟨⟨Z498,Z4734,Z498,Z498⟩,⟨Z1380,Z5464,Z1380,Z1380⟩,⟨(R u44 Z2244 44),Z6966,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3454,Z7654,Z3454,Z3454⟩⟩,⟨⟨Z682,(R Z4844 u48 48),Z682,Z682⟩,⟨(R u29 Z1508 29),(R (R Z5712 u32 32) u48 48),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2507 113),Z7139,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3797,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z771 u80 80),(R Z4893 u63 63),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1592 93),(R (R Z5810 u48 48) u63 63),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2529 49),Z7202,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z194,Z4095,Z194,Z194⟩,⟨(R u29 Z1056 29),(R Z5046 u63 63),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1865 u108 108),(R Z6342 u80 80),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2828,(R Z7400 u80 80),Z2828,Z2828⟩⟩,⟨⟨Z362,Z4447,Z362,Z362⟩,⟨(R (R Z1222 u20 20) u32 32),Z5229,(R (R Z1222 u20 20) u32 32),(R (R Z1222 u20 20) u32 32)⟩,⟨Z2074,Z6584,Z2074,Z2074⟩,⟨(R (R u124 (R Z3101 u108 108) 124) u128 128),Z7520,(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩⟩,⟨⟨Z536,Z4762,Z536,Z536⟩,⟨(R (R (R Z1438 u20 20) u32 32) u60 60),(R Z5535 u32 32),(R (R (R Z1438 u20 20) u32 32) u60 60),(R (R (R Z1438 u20 20) u32 32) u60 60)⟩,⟨(R u109 Z2320 109),Z7010,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3503,Z7725,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z35,Z3873,Z35,Z35⟩,⟨(R u113 (R u65 Z876 65) 113),Z4925,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6106,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2577 49),Z7240,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z267,Z4156,Z267,Z267⟩,⟨Z1119,Z5096,Z1119,Z1119⟩,⟨Z1954,Z6410,Z1954,Z1954⟩,⟨(R u56 Z2850 56),(R Z7428 u80 80),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z395,(R Z4528 u32 32),Z395,Z395⟩,⟨(R u93 Z1292 93),(R (R Z5267 u32 32) u63 63),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2161,Z6678,Z2161,Z2161⟩,⟨Z3317,Z7552,Z3317,Z3317⟩⟩,⟨⟨Z561,(R Z4802 u32 32),Z561,Z561⟩,⟨(R u84 Z1456 84),(R Z5601 u32 32),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2357 109),(R Z7078 u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3566,Z7803,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3984,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z936,(R Z4968 u32 32),Z936,Z936⟩,⟨Z1762,Z6188,Z1762,Z1762⟩,⟨(R u113 Z2617 113),(R Z7304 u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z294,Z4215,Z294,Z294⟩,⟨Z1147,Z5129,Z1147,Z1147⟩,⟨Z1976,Z6462,Z1976,Z1976⟩,⟨(R u113 Z2934 113),(R Z7456 u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z472,Z4595,Z472,Z472⟩,⟨Z1355,Z5424,Z1355,Z1355⟩,⟨Z2215,(R Z6936 u80 80),Z2215,Z2215⟩,⟨Z3392,Z7634,Z3392,Z3392⟩⟩,⟨⟨Z594,Z4826,Z594,Z594⟩,⟨(R u93 Z1492 93),Z5665,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2424 109),Z7109,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4032 u48 48),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 (R u68 Z1021 68) 84),(R Z5002 u32 32),(R u84 (R u68 Z1021 68) 84),(R u84 (R u68 Z1021 68) 84)⟩,⟨(R u44 Z1823 44),(R Z6294 u80 80),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u62 (R u56 Z2748 56) 62),Z7339,(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨(R u103 Z333 103),Z4348,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1178,Z5172,Z1178,Z1178⟩,⟨(R u103 Z2026 103),Z6512,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u124 Z3028 124),Z7495,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z504,Z4739,Z504,Z504⟩,⟨Z1390,(R Z5472 u63 63),Z1390,Z1390⟩,⟨(R (R (R u44 Z2265 44) u48 48) u60 60),Z6976,(R (R (R u44 Z2265 44) u48 48) u60 60),(R (R (R u44 Z2265 44) u48 48) u60 60)⟩,⟨Z3460,Z7658,Z3460,Z3460⟩⟩,⟨⟨Z696,(R Z4852 u32 32),Z696,Z696⟩,⟨(R u93 Z1528 93),(R (R Z5720 u32 32) u48 48),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2511 113),Z7158,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z776,Z4907,Z776,Z776⟩,⟨Z1643,(R Z6042 u80 80),Z1643,Z1643⟩,⟨(R u113 Z2549 113),Z7206,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4119 u63 63),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1077 93),(R Z5062 u32 32),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6356,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u103 Z2832 103),(R Z7405 u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z369,Z4475,Z369,Z369⟩,⟨(R u84 Z1233 84),Z5240,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R u109 Z2110 109),Z6606,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7526,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z542,Z4770,Z542,Z542⟩,⟨(R u124 Z1443 124),Z5544,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2324 109),Z7029,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3528,Z7737,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3877,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z904 u20 20),Z4930,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1723,Z6122,Z1723,Z1723⟩,⟨(R u49 Z2588 49),Z7251,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z275,(R Z4169 u48 48),Z275,Z275⟩,⟨Z1127,Z5105,Z1127,Z1127⟩,⟨Z1963,Z6418,Z1963,Z1963⟩,⟨(R u64 (R u56 Z2854 56) 64),(R Z7434 u80 80),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4533 u32 32) u48 48),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1316,(R Z5272 u48 48),Z1316,Z1316⟩,⟨Z2180,Z6891,Z2180,Z2180⟩,⟨Z3324,Z7568,Z3324,Z3324⟩⟩,⟨⟨Z565,Z4807,Z565,Z565⟩,⟨(R u29 Z1470 29),(R Z5612 u48 48),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2364 109),Z7084,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3577,Z7844,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3994,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z958 u20 20),(R Z4978 u63 63),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1788 u39 39),Z6202,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u124 (R u84 Z2663 84) 124),Z7309,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z298,(R Z4236 u48 48),Z298,Z298⟩,⟨Z1154,(R Z5139 u32 32),Z1154,Z1154⟩,⟨(R u103 Z2009 103),Z6473,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u62 Z2964 62),(R Z7466 u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z483,Z4652,Z483,Z483⟩,⟨Z1359,Z5436,Z1359,Z1359⟩,⟨Z2233,Z6947,Z2233,Z2233⟩,⟨Z3401,Z7643,Z3401,Z3401⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4831,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1496 93),Z5673,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2485 u80 80) u128 128),Z7116,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,Z3641⟩⟩,⟨⟨⟨(R u68 Z176 68),Z4051,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨(R u84 (R u68 Z1027 68) 84),(R (R Z5007 u32 32) u48 48),(R u84 (R u68 Z1027 68) 84),(R u84 (R u68 Z1027 68) 84)⟩,⟨Z1830,(R Z6304 u80 80),Z1830,Z1830⟩,⟨Z2770,Z7356,Z2770,Z2770⟩⟩,⟨⟨(R u103 Z341 103),(R Z4352 u48 48),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1193,(R Z5182 u63 63),Z1193,Z1193⟩,⟨Z2030,Z6538,Z2030,Z2030⟩,⟨(R u124 Z3032 124),Z7503,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z509,Z4744,Z509,Z509⟩,⟨Z1402,(R Z5494 u48 48),Z1402,Z1402⟩,⟨(R u45 Z2297 45),Z6984,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3465,Z7665,Z3465,Z3465⟩⟩,⟨⟨(R Z719 u80 80),Z4859,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1534 93),(R (R Z5738 u32 32) u48 48),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2515 113),Z7183,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3850,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z788,Z4911,Z788,Z788⟩,⟨(R (R Z1656 u80 80) u128 128),Z6062,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2554 113),Z7213,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z244,Z4136,Z244,Z244⟩,⟨Z1091,Z5067,Z1091,Z1091⟩,⟨Z1936,Z6370,Z1936,Z1936⟩,⟨(R u64 (R u56 Z2842 56) 64),(R Z7412 u80 80),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨(R Z378 u4 4),(R Z4514 u32 32),(R Z378 u4 4),(R Z378 u4 4)⟩,⟨Z1241,Z5249,Z1241,Z1241⟩,⟨(R u109 Z2122 109),Z6616,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u64 (R u62 Z3170 62) 64),Z7533,(R u64 (R u62 Z3170 62) 64),(R u64 (R u62 Z3170 62) 64)⟩⟩,⟨⟨Z547,Z4775,Z547,Z547⟩,⟨(R u84 Z1447 84),(R Z5558 u63 63),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2329,Z7056,Z2329,Z2329⟩,⟨Z3538,Z7757,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3935,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u84 Z920 84),Z4953,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1737,Z6146,Z1737,Z1737⟩,⟨(R u113 Z2602 113),Z7285,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z282,(R Z4187 u63 63),Z282,Z282⟩,⟨Z1137,(R Z5110 u48 48),Z1137,Z1137⟩,⟨Z1967,Z6430,Z1967,Z1967⟩,⟨(R u64 (R u56 Z2858 56) 64),(R Z7442 u80 80),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4550 u32 32) u63 63),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1323,Z5292,Z1323,Z1323⟩,⟨(R Z2185 u108 108),Z6903,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3335,Z7573,Z3335,Z3335⟩⟩,⟨⟨(R u44 Z572 44),Z4814,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u93 Z1484 93),(R Z5633 u48 48),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7089,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3586⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4007 u32 32),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u84 Z967 84),(R Z4986 u48 48),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1799,Z6242,Z1799,Z1799⟩,⟨(R u49 Z2682 49),Z7314,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z317,Z4316,Z317,Z317⟩,⟨Z1161,(R (R Z5147 u32 32) u63 63),Z1161,Z1161⟩,⟨(R u103 Z2016 103),Z6480,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u124 Z2986 124),(R Z7481 u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z491,(R Z4676 u48 48),Z491,Z491⟩,⟨Z1368,(R Z5449 u48 48),Z1368,Z1368⟩,⟨(R Z2237 u108 108),Z6951,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3428,Z7648,Z3428,Z3428⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4839,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1500,(R Z5697 u63 63),Z1500,Z1500⟩,⟨(R u49 Z2492 49),Z7128,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3647⟩⟩,⟨⟨⟨(R u68 Z180 68),Z4068,(R u68 Z180 68),(R u68 Z180 68)⟩,⟨(R u84 (R u68 Z1031 68) 84),(R Z5016 u48 48),(R u84 (R u68 Z1031 68) 84),(R u84 (R u68 Z1031 68) 84)⟩,⟨(R u68 Z1848 68),(R Z6314 u80 80),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2783 u120 120),Z7371,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u103 Z345 103),Z4384,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1198,Z5213,Z1198,Z1198⟩,⟨(R (R Z2052 u39 39) u48 48),Z6552,(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,⟨Z3044,Z7509,Z3044,Z3044⟩⟩,⟨⟨Z513,Z4751,Z513,Z513⟩,⟨Z1409,(R Z5521 u32 32),Z1409,Z1409⟩,⟨(R (R u45 Z2312 45) u61 61),Z6992,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3489,Z7676,Z3489,Z3489⟩⟩,⟨⟨Z724,(R Z4867 u63 63),Z724,Z724⟩,⟨(R u29 Z1565 29),(R Z5760 u63 63),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2519 113),(R Z7191 u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3774,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z750,(R Z4884 u48 48),Z750,Z750⟩,⟨(R u93 Z1583 93),(R (R Z5782 u48 48) u63 63),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2525 49),(R Z7198 u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u84 (R u68 Z186 68) 84),Z4083,(R u84 (R u68 Z186 68) 84),(R u84 (R u68 Z186 68) 84)⟩,⟨(R u84 Z1037 84),(R Z5037 u48 48),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u68 Z1857 68),(R Z6330 u80 80),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u56 Z2791 56),Z7390,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z356,(R Z4426 u32 32),Z356,Z356⟩,⟨(R u56 Z1205 56),(R Z5224 u32 32),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u103 Z2065 103),Z6578,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u124 Z3093 124),Z7516,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z531,Z4758,Z531,Z531⟩,⟨Z1416,(R Z5531 u63 63),Z1416,Z1416⟩,⟨(R u109 Z2317 109),Z7001,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3498,Z7699,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4920 u63 63),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6080,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2574,Z7233,Z2574,Z2574⟩⟩,⟨⟨Z261,Z4151,Z261,Z261⟩,⟨Z1114,Z5092,Z1114,Z1114⟩,⟨Z1946,Z6386,Z1946,Z1946⟩,⟨(R u56 Z2847 56),(R Z7424 u80 80),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u68 Z386 68),(R Z4520 u32 32),(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R u93 Z1281 93),(R Z5261 u32 32),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2151 44),Z6664,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z3260 u128 128),Z7542,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z557,Z4799,Z557,Z557⟩,⟨(R u124 Z1452 124),Z5588,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2338 45),(R Z7072 u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3546,Z7784,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3978,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z926,(R Z4961 u48 48),Z926,Z926⟩,⟨Z1759,(R Z6174 u80 80),Z1759,Z1759⟩,⟨(R u113 Z2614 113),(R Z7301 u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z290,(R Z4211 u32 32),Z290,Z290⟩,⟨Z1144,Z5121,Z1144,Z1144⟩,⟨Z1973,Z6456,Z1973,Z1973⟩,⟨(R Z2916 u61 61),(R Z7450 u80 80),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z462,Z4567,Z462,Z462⟩,⟨Z1349,(R (R Z5306 u48 48) u63 63),Z1349,Z1349⟩,⟨(R u44 Z2198 44),Z6927,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3378,Z7618,Z3378,Z3378⟩⟩,⟨⟨(R u44 Z584 44),Z4820,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u93 Z1489 93),(R Z5657 u32 32),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2421 109),Z7102,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4016,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 (R u68 Z1018 68) 84),Z4996,(R u84 (R u68 Z1018 68) 84),(R u84 (R u68 Z1018 68) 84)⟩,⟨Z1819,Z6264,Z1819,Z1819⟩,⟨Z2731,Z7335,Z2731,Z2731⟩⟩,⟨⟨(R Z326 u39 39),Z4334,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1172,(R Z5156 u63 63),Z1172,Z1172⟩,⟨(R u103 Z2023 103),Z6500,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z3015,Z7491,Z3015,Z3015⟩⟩,⟨⟨Z499,Z4736,Z499,Z499⟩,⟨Z1381,Z5466,Z1381,Z1381⟩,⟨(R u44 Z2246 44),Z6971,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3455,Z7655,Z3455,Z3455⟩⟩,⟨⟨Z693,(R Z4848 u63 63),Z693,Z693⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5716 u32 32) u63 63),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2508 113),Z7146,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3799,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z772 u80 80),(R (R Z4897 u48 48) u63 63),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1593 93),(R (R Z5846 u48 48) u63 63),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2530 49),Z7203,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4096,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1057 29),(R (R Z5050 u48 48) u63 63),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1871,(R Z6344 u80 80),Z1871,Z1871⟩,⟨(R u103 Z2829 103),(R Z7401 u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z363,(R Z4470 u32 32),Z363,Z363⟩,⟨(R u84 Z1228 84),(R Z5230 u48 48),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R Z2082 u120 120),Z6586,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7522,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z537,(R Z4763 u48 48),Z537,Z537⟩,⟨(R (R (R Z1439 u20 20) u32 32) u60 60),(R Z5536 u32 32),(R (R (R Z1439 u20 20) u32 32) u60 60),(R (R (R Z1439 u20 20) u32 32) u60 60)⟩,⟨(R u109 Z2321 109),Z7011,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3505,Z7733,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3874,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z883,(R Z4926 u32 32),Z883,Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6110 u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2578 49),Z7242,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z268,Z4163,Z268,Z268⟩,⟨Z1121,(R Z5097 u48 48),Z1121,Z1121⟩,⟨Z1957,Z6412,Z1957,Z1957⟩,⟨(R u64 (R u56 Z2851 56) 64),(R Z7429 u80 80),(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨(R u68 Z398 68),(R Z4530 u32 32),(R u68 Z398 68),(R u68 Z398 68)⟩,⟨Z1304,Z5268,Z1304,Z1304⟩,⟨Z2170,Z6682,Z2170,Z2170⟩,⟨Z3318,Z7553,Z3318,Z3318⟩⟩,⟨⟨Z562,Z4803,Z562,Z562⟩,⟨(R u124 (R u84 Z1457 84) 124),(R (R Z5603 u32 32) u48 48),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u109 Z2359 109),(R Z7080 u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3572,Z7810,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z88,Z3990,Z88,Z88⟩,⟨Z953,Z4969,Z953,Z953⟩,⟨Z1763,Z6194,Z1763,Z1763⟩,⟨Z2626,(R Z7305 u80 80),Z2626,Z2626⟩⟩,⟨⟨Z295,Z4220,Z295,Z295⟩,⟨Z1148,Z5132,Z1148,Z1148⟩,⟨(R u103 Z2004 103),Z6464,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2942,(R Z7458 u80 80),Z2942,Z2942⟩⟩,⟨⟨Z475,Z4599,Z475,Z475⟩,⟨Z1356,(R Z5426 u48 48),Z1356,Z1356⟩,⟨Z2229,(R Z6940 u80 80),Z2229,Z2229⟩,⟨Z3393,Z7635,Z3393,Z3393⟩⟩,⟨⟨(R u68 Z599 68),(R Z4827 u32 32),(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R u93 Z1493 93),Z5666,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2482 u108 108) u128 128),Z7112,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4046 u63 63),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1022 84),(R Z5003 u32 32),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1824,(R Z6298 u80 80),Z1824,Z1824⟩,⟨(R u62 (R u56 Z2749 56) 62),Z7341,(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R u103 Z335 103),(R Z4349 u48 48),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1180,(R Z5173 u48 48),Z1180,Z1180⟩,⟨(R u103 Z2027 103),Z6514,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u124 Z3029 124),Z7497,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z506,(R Z4740 u32 32),Z506,Z506⟩,⟨Z1393,Z5475,Z1393,Z1393⟩,⟨(R (R u44 Z2266 44) u60 60),Z6977,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z3462,Z7661,Z3462,Z3462⟩⟩,⟨⟨Z716,(R Z4853 u32 32),Z716,Z716⟩,⟨(R u93 Z1529 93),(R (R Z5724 u32 32) u63 63),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2512 113),Z7165,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3829,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z778,Z4908,Z778,Z778⟩,⟨(R Z1653 u80 80),Z6046,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2550 113),Z7207,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4130,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1082 93),Z5063,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6362,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u103 Z2833 103),(R Z7407 u80 80),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z373,(R Z4494 u48 48),Z373,Z373⟩,⟨Z1235,Z5241,Z1235,Z1235⟩,⟨(R u109 Z2115 109),Z6608,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7527,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z543,Z4771,Z543,Z543⟩,⟨(R u84 Z1444 84),(R Z5546 u48 48),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2325 109),Z7039,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3531,Z7739,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3878,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z906 u20 20),Z4931,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1733,Z6130,Z1733,Z1733⟩,⟨(R u49 Z2589 49),Z7259,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z276,(R Z4170 u48 48),Z276,Z276⟩,⟨Z1132,Z5106,Z1132,Z1132⟩,⟨Z1964,Z6420,Z1964,Z1964⟩,⟨(R u64 (R u56 Z2855 56) 64),(R Z7435 u80 80),(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨Z429,(R (R Z4534 u32 32) u48 48),Z429,Z429⟩,⟨Z1317,(R Z5276 u63 63),Z1317,Z1317⟩,⟨Z2182,Z6895,Z2182,Z2182⟩,⟨Z3325,Z7569,Z3325,Z3325⟩⟩,⟨⟨Z568,(R Z4808 u48 48),Z568,Z568⟩,⟨(R u29 Z1474 29),(R Z5616 u63 63),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2382,Z7085,Z2382,Z2382⟩,⟨Z3581,Z7846,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3996,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z959 u20 20),(R Z4980 u32 32),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1789,Z6212,Z1789,Z1789⟩,⟨(R u124 Z2668 124),Z7310,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z299,(R Z4250 u63 63),Z299,Z299⟩,⟨Z1155,(R Z5141 u32 32),Z1155,Z1155⟩,⟨(R u103 Z2010 103),Z6474,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u62 Z2965 62),(R Z7474 u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z486,(R Z4656 u48 48),Z486,Z486⟩,⟨Z1360,(R Z5438 u48 48),Z1360,Z1360⟩,⟨Z2234,Z6948,Z2234,Z2234⟩,⟨Z3417,Z7644,Z3417,Z3417⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4832,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1497 93),Z5674,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),Z7118,(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩,Z3642⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),Z4062,(R u84 (R u68 Z177 68) 84),(R u84 (R u68 Z177 68) 84)⟩,⟨(R u84 Z1028 84),(R (R Z5011 u32 32) u63 63),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u44 Z1832 44),(R Z6305 u80 80),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2779,Z7357,Z2779,Z2779⟩⟩,⟨⟨(R u103 Z342 103),(R Z4366 u63 63),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1195,(R (R Z5186 u48 48) u63 63),Z1195,Z1195⟩,⟨(R u56 Z2042 56),Z6546,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u124 Z3033 124),Z7504,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z510,Z4745,Z510,Z510⟩,⟨Z1406,(R (R Z5502 u48 48) u63 63),Z1406,Z1406⟩,⟨(R u45 Z2301 45),Z6986,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3469,Z7673,Z3469,Z3469⟩⟩,⟨⟨(R Z720 u80 80),Z4861,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1552 u126 126),(R (R Z5742 u32 32) u63 63),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2516 113),Z7185,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3854,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z802 u32 32) u48 48),Z4912,(R (R Z802 u32 32) u48 48),(R (R Z802 u32 32) u48 48)⟩,⟨(R (R Z1657 u80 80) u128 128),Z6066,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 Z2555 113),Z7228,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z247,(R Z4146 u32 32),Z247,Z247⟩,⟨Z1095,(R Z5068 u48 48),Z1095,Z1095⟩,⟨Z1937,Z6372,Z1937,Z1937⟩,⟨(R u56 Z2843 56),(R Z7413 u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z379 u4 4),(R Z4515 u32 32),(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u84 Z1244 84),Z5251,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u109 Z2128 109),Z6654,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7534,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z548,Z4777,Z548,Z548⟩,⟨(R u124 (R u84 Z1448 84) 124),(R Z5571 u63 63),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u45 Z2334 45),(R Z7068 u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3539,Z7759,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3973,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u84 Z921 84),(R Z4955 u32 32),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1749,Z6148,Z1749,Z1749⟩,⟨(R u113 Z2603 113),(R Z7293 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z286,Z4194,Z286,Z286⟩,⟨Z1138,(R Z5114 u63 63),Z1138,Z1138⟩,⟨Z1968,Z6434,Z1968,Z1968⟩,⟨(R u56 Z2859 56),(R Z7444 u80 80),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4551 u32 32) u63 63),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1327,(R Z5293 u48 48),Z1327,Z1327⟩,⟨(R Z2186 u108 108),Z6909,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3337,Z7588,Z3337,Z3337⟩⟩,⟨⟨(R u44 Z575 44),(R Z4815 u32 32),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u93 Z1485 93),(R (R Z5646 u48 48) u63 63),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2411 109),Z7091,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3589⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4008 u32 32),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u84 Z968 84),(R Z4990 u63 63),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u103 Z1808 103),Z6246,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2708 113),Z7316,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z321,(R Z4326 u32 32),Z321,Z321⟩,⟨Z1167,Z5148,Z1167,Z1167⟩,⟨(R u103 Z2019 103),Z6484,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u124 Z2987 124),(R Z7484 u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z492,(R Z4691 u63 63),Z492,Z492⟩,⟨Z1369,(R Z5455 u32 32),Z1369,Z1369⟩,⟨(R Z2238 u108 108),Z6953,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3433,Z7649,Z3433,Z3433⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4840,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1505 29),(R (R Z5701 u48 48) u63 63),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2493 49),Z7129,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),(R Z4078 u32 32),(R u84 (R u68 Z181 68) 84),(R u84 (R u68 Z181 68) 84)⟩,⟨(R u84 (R u68 Z1032 68) 84),(R Z5020 u63 63),(R u84 (R u68 Z1032 68) 84),(R u84 (R u68 Z1032 68) 84)⟩,⟨Z1850,(R Z6318 u80 80),Z1850,Z1850⟩,⟨(R (R Z2784 u120 120) u126 126),Z7372,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u103 Z346 103),Z4388,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1199,Z5215,Z1199,Z1199⟩,⟨(R u103 Z2058 103),Z6554,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z3051,Z7510,Z3051,Z3051⟩⟩,⟨⟨Z518,Z4753,Z518,Z518⟩,⟨Z1410,Z5522,Z1410,Z1410⟩,⟨(R u109 Z2313 109),Z6993,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3491,Z7678,Z3491,Z3491⟩⟩,⟨⟨Z729,Z4869,Z729,Z729⟩,⟨(R u29 Z1567 29),Z5768,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2521 113),(R Z7192 u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3793,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z767,(R Z4888 u63 63),Z767,Z767⟩,⟨(R u93 Z1590 93),(R Z5801 u63 63),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2526 49),(R Z7199 u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u84 (R u68 Z187 68) 84),Z4088,(R u84 (R u68 Z187 68) 84),(R u84 (R u68 Z187 68) 84)⟩,⟨Z1042,(R Z5041 u63 63),Z1042,Z1042⟩,⟨(R u68 Z1860 68),(R Z6334 u80 80),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R Z2813 u39 39) u63 63),(R Z7398 u80 80),(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩,⟨⟨Z357,Z4431,Z357,Z357⟩,⟨(R u56 Z1211 56),Z5225,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2067,Z6580,Z2067,Z2067⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),Z7517,(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩,⟨⟨Z533,Z4759,Z533,Z533⟩,⟨(R (R Z1434 u20 20) u32 32),(R Z5532 u32 32),(R (R Z1434 u20 20) u32 32),(R (R Z1434 u20 20) u32 32)⟩,⟨(R u109 Z2318 109),Z7003,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3500,Z7706,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4922,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6082,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2575,Z7235,Z2575,Z2575⟩⟩,⟨⟨Z262,Z4152,Z262,Z262⟩,⟨Z1117,Z5093,Z1117,Z1117⟩,⟨Z1948,Z6402,Z1948,Z1948⟩,⟨(R u64 (R u56 Z2848 56) 64),(R Z7425 u80 80),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨(R u68 Z391 68),(R Z4526 u32 32),(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R u93 Z1286 93),(R Z5262 u32 32),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2152 44),Z6668,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z3261 u128 128),Z7543,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z559,Z4800,Z559,Z559⟩,⟨(R u84 Z1453 84),Z5591,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z7073 u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3547,Z7787,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3980,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z927,(R Z4965 u63 63),Z927,Z927⟩,⟨Z1760,Z6185,Z1760,Z1760⟩,⟨(R u113 Z2615 113),(R Z7302 u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z292,(R Z4212 u32 32),Z292,Z292⟩,⟨Z1145,(R Z5122 u48 48),Z1145,Z1145⟩,⟨Z1974,Z6458,Z1974,Z1974⟩,⟨(R u113 Z2921 113),(R Z7451 u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z465,(R Z4587 u63 63),Z465,Z465⟩,⟨Z1353,(R Z5420 u32 32),Z1353,Z1353⟩,⟨(R u44 Z2199 44),(R Z6932 u80 80),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3382,Z7625,Z3382,Z3382⟩⟩,⟨⟨(R Z586 u4 4),(R Z4821 u48 48),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u93 Z1490 93),(R (R Z5658 u32 32) u48 48),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7107,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4028,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1019 84),(R Z4997 u48 48),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u44 Z1820 44),Z6272,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2734,Z7337,Z2734,Z2734⟩⟩,⟨⟨Z328,Z4336,Z328,Z328⟩,⟨Z1173,Z5159,Z1173,Z1173⟩,⟨(R u103 Z2024 103),Z6502,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R Z3023 u60 60),Z7492,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z501,Z4737,Z501,Z501⟩,⟨Z1383,Z5467,Z1383,Z1383⟩,⟨(R u44 Z2251 44),Z6973,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3456,Z7656,Z3456,Z3456⟩⟩,⟨⟨Z694,(R Z4849 u32 32),Z694,Z694⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5718 u32 32),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2509 113),Z7147,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3800,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z773 u80 80),Z4904,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1594 93),(R (R Z5856 u48 48) u63 63),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2531 49),Z7204,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z213 1),Z4099,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u93 Z1070 93),Z5058,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6350,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u103 Z2830 103),(R Z7402 u80 80),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z367,(R Z4472 u32 32),Z367,Z367⟩,⟨Z1229,(R Z5234 u63 63),Z1229,Z1229⟩,⟨(R u45 Z2084 45),Z6588,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R u124 (R Z3103 u108 108) 124) u128 128),Z7523,(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩⟩,⟨⟨Z539,(R Z4767 u63 63),Z539,Z539⟩,⟨Z1440,(R (R Z5537 u32 32) u48 48),Z1440,Z1440⟩,⟨(R u109 Z2322 109),Z7022,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3506,Z7735,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3875,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z900,Z4927,Z900,Z900⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6114,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2579 49),Z7243,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z269,Z4167,Z269,Z269⟩,⟨Z1122,(R Z5101 u63 63),Z1122,Z1122⟩,⟨Z1961,Z6414,Z1961,Z1961⟩,⟨(R u56 Z2852 56),(R Z7430 u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z403 u80 80),(R Z4531 u32 32),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1307,Z5270,Z1307,Z1307⟩,⟨Z2171,Z6684,Z2171,Z2171⟩,⟨Z3321,Z7555,Z3321,Z3321⟩⟩,⟨⟨Z563,Z4804,Z563,Z563⟩,⟨(R u124 Z1458 124),Z5608,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2360 109),Z7082,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3574,Z7833,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3991,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z954,Z4973,Z954,Z954⟩,⟨Z1765,Z6198,Z1765,Z1765⟩,⟨Z2628,Z7307,Z2628,Z2628⟩⟩,⟨⟨Z296,Z4227,Z296,Z296⟩,⟨Z1149,(R Z5133 u48 48),Z1149,Z1149⟩,⟨(R u103 Z2007 103),Z6470,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2946,(R Z7459 u80 80),Z2946,Z2946⟩⟩,⟨⟨Z476,(R Z4619 u63 63),Z476,Z476⟩,⟨Z1357,(R Z5430 u63 63),Z1357,Z1357⟩,⟨Z2230,(R Z6941 u80 80),Z2230,Z2230⟩,⟨Z3395,Z7637,Z3395,Z3395⟩⟩,⟨⟨(R u68 Z605 68),Z4828,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u93 Z1494 93),(R Z5667 u48 48),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z7113,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3635⟩⟩,⟨⟨⟨(R u84 (R u68 Z173 68) 84),(R Z4047 u63 63),(R u84 (R u68 Z173 68) 84),(R u84 (R u68 Z173 68) 84)⟩,⟨(R u84 (R u68 Z1023 68) 84),(R Z5005 u32 32),(R u84 (R u68 Z1023 68) 84),(R u84 (R u68 Z1023 68) 84)⟩,⟨(R u44 Z1826 44),(R Z6300 u80 80),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u56 Z2750 56),Z7349,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u103 Z336 103),(R Z4350 u48 48),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1184,(R Z5177 u63 63),Z1184,Z1184⟩,⟨(R u103 Z2028 103),Z6534,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u124 Z3030 124),Z7501,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z507,Z4741,Z507,Z507⟩,⟨Z1394,(R Z5476 u48 48),Z1394,Z1394⟩,⟨(R (R (R u44 Z2267 44) u48 48) u60 60),Z6979,(R (R (R u44 Z2267 44) u48 48) u60 60),(R (R (R u44 Z2267 44) u48 48) u60 60)⟩,⟨Z3463,Z7662,Z3463,Z3463⟩⟩,⟨⟨Z717,(R (R Z4854 u32 32) u48 48),Z717,Z717⟩,⟨(R u93 Z1531 93),(R (R Z5733 u32 32) u48 48),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2513 113),(R Z7173 u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3830,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z779,Z4909,Z779,Z779⟩,⟨(R Z1654 u128 128),Z6050,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2551 113),Z7209,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4132,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1083 93),Z5064,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1917 109),Z6366,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2835 u120 120),(R Z7409 u80 80),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z374 u4 4),(R Z4496 u48 48),(R Z374 u4 4),(R Z374 u4 4)⟩,⟨(R u84 Z1238 84),(R Z5242 u48 48),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u109 Z2116 109),Z6610,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7529,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z544,(R Z4773 u32 32),Z544,Z544⟩,⟨Z1445,(R Z5550 u63 63),Z1445,Z1445⟩,⟨(R u109 Z2326 109),(R Z7053 u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3533,Z7742,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3879,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z907 u20 20),(R Z4932 u48 48),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1735,Z6134,Z1735,Z1735⟩,⟨(R u49 Z2590 49),Z7266,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z277,(R Z4171 u48 48),Z277,Z277⟩,⟨Z1135,Z5108,Z1135,Z1135⟩,⟨Z1965,Z6426,Z1965,Z1965⟩,⟨(R u56 Z2856 56),(R Z7438 u80 80),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4535 u32 32) u48 48),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1321,Z5279,Z1321,Z1321⟩,⟨(R Z2183 u108 108),Z6896,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3327,Z7570,Z3327,Z3327⟩⟩,⟨⟨(R u44 Z569 44),(R Z4812 u63 63),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u29 Z1477 29),Z5619,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2395 45),Z7086,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3582⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4005 u32 32),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z960 u20 20),Z4981,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1791 u39 39),Z6214,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u124 (R u84 Z2669 84) 124),Z7311,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z300,(R Z4251 u63 63),Z300,Z300⟩,⟨Z1158,(R Z5142 u32 32),Z1158,Z1158⟩,⟨(R u103 Z2013 103),Z6476,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u124 Z2975 124),(R Z7475 u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z488,(R Z4670 u63 63),Z488,Z488⟩,⟨Z1362,(R Z5443 u32 32),Z1362,Z1362⟩,⟨Z2235,Z6949,Z2235,Z2235⟩,⟨Z3422,Z7646,Z3422,Z3422⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4833 u48 48),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1498 93),(R Z5679 u63 63),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),Z7120,(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩,Z3644⟩⟩,⟨⟨⟨(R u68 Z178 68),Z4064,(R u68 Z178 68),(R u68 Z178 68)⟩,⟨(R u84 (R u68 Z1029 68) 84),Z5014,(R u84 (R u68 Z1029 68) 84),(R u84 (R u68 Z1029 68) 84)⟩,⟨(R u44 Z1835 44),(R Z6308 u80 80),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R (R Z2781 u120 120) u126 126),Z7360,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z343,(R Z4378 u32 32),Z343,Z343⟩,⟨Z1196,Z5208,Z1196,Z1196⟩,⟨(R u56 Z2046 56),Z6548,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u124 Z3034 124),Z7506,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z511,(R Z4746 u48 48),Z511,Z511⟩,⟨Z1407,(R Z5516 u48 48),Z1407,Z1407⟩,⟨(R u45 Z2303 45),Z6987,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3470,Z7674,Z3470,Z3470⟩⟩,⟨⟨(R Z721 u80 80),Z4862,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1553,(R (R (R Z5746 u32 32) u48 48) u63 63),Z1553,Z1553⟩,⟨(R u113 Z2517 113),(R Z7188 u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3855,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z803 u32 32) u48 48),Z4914,(R (R Z803 u32 32) u48 48),(R (R Z803 u32 32) u48 48)⟩,⟨(R (R Z1658 u80 80) u128 128),Z6068,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u113 Z2556 113),Z7229,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z250,(R Z4147 u32 32),Z250,Z250⟩,⟨Z1107,Z5088,Z1107,Z1107⟩,⟨Z1940,Z6378,Z1940,Z1940⟩,⟨(R u56 Z2844 56),(R Z7419 u80 80),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u68 Z380 68),(R Z4516 u32 32),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R Z1251 u120 120),(R Z5253 u48 48),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2133,Z6656,Z2133,Z2133⟩,⟨Z3255,Z7537,Z3255,Z3255⟩⟩,⟨⟨Z551,Z4778,Z551,Z551⟩,⟨(R u124 Z1449 124),(R Z5572 u48 48),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z7069 u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3540,Z7761,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3974,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u84 Z922 84),Z4956,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1752,Z6150,Z1752,Z1752⟩,⟨(R u113 Z2604 113),(R Z7295 u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z287,Z4196,Z287,Z287⟩,⟨Z1140,(R Z5116 u32 32),Z1140,Z1140⟩,⟨Z1969,Z6450,Z1969,Z1969⟩,⟨(R u64 (R u56 Z2860 56) 64),(R Z7447 u80 80),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4552 u32 32) u63 63),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1330,(R Z5297 u63 63),Z1330,Z1330⟩,⟨(R Z2188 u108 108),Z6912,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3372,Z7591,Z3372,Z3372⟩⟩,⟨⟨Z577,Z4816,Z577,Z577⟩,⟨(R u93 Z1486 93),(R Z5653 u32 32),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2412 109),Z7093,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3591⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4010,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u84 Z970 84),(R Z4991 u32 32),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u103 Z1809 103),Z6248,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2713 113),Z7318,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z322 u39 39),(R Z4328 u32 32),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1169,Z5150,Z1169,Z1169⟩,⟨(R u103 Z2020 103),Z6486,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u124 Z2988 124),(R Z7486 u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z496,(R (R Z4707 u48 48) u63 63),Z496,Z496⟩,⟨Z1370,(R Z5457 u32 32),Z1370,Z1370⟩,⟨(R Z2239 u108 108),Z6954,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3451,Z7650,Z3451,Z3451⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4842,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1506 29),(R Z5708 u32 32),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2505 49),Z7131,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3651⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),(R Z4079 u32 32),(R u84 (R u68 Z183 68) 84),(R u84 (R u68 Z183 68) 84)⟩,⟨(R u84 Z1033 84),Z5023,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u68 Z1851 68),(R Z6320 u80 80),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2785 u126 126),Z7383,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z347,(R Z4402 u48 48),Z347,Z347⟩,⟨Z1200,Z5216,Z1200,Z1200⟩,⟨(R u103 Z2060 103),Z6556,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u124 Z3080 124),Z7512,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z519,Z4754,Z519,Z519⟩,⟨Z1411,Z5523,Z1411,Z1411⟩,⟨(R u109 Z2314 109),Z6995,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3493,Z7680,Z3493,Z3493⟩⟩,⟨⟨Z745,Z4870,Z745,Z745⟩,⟨(R u93 Z1580 93),(R Z5773 u63 63),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2522,(R Z7193 u80 80),Z2522,Z2522⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3794,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z768,(R Z4889 u48 48),Z768,Z768⟩,⟨(R u93 Z1591 93),(R Z5806 u63 63),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2527 49),(R Z7200 u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u68 Z189 68),Z4094,(R u68 Z189 68),(R u68 Z189 68)⟩,⟨(R u29 Z1044 29),(R Z5042 u48 48),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u68 Z1863 68),(R Z6336 u80 80),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u103 Z2827 103),(R Z7399 u80 80),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z361,Z4444,Z361,Z361⟩,⟨(R u56 Z1217 56),Z5228,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2071,Z6582,Z2071,Z2071⟩,⟨(R (R u124 Z3100 124) u128 128),Z7518,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z534,Z4761,Z534,Z534⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z5533 u32 32),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2319 109),Z7004,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3501,Z7707,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4924,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6086,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2576 49),Z7239,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z263,Z4155,Z263,Z263⟩,⟨Z1118,Z5095,Z1118,Z1118⟩,⟨Z1951,Z6404,Z1951,Z1951⟩,⟨(R u64 (R u56 Z2849 56) 64),(R Z7426 u80 80),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨(R u68 Z392 68),(R Z4527 u32 32),(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R u93 Z1287 93),(R (R Z5263 u32 32) u48 48),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2156,Z6674,Z2156,Z2156⟩,⟨Z3263,Z7544,Z3263,Z3263⟩⟩,⟨⟨Z560,Z4801,Z560,Z560⟩,⟨(R u124 (R u84 Z1454 84) 124),(R Z5593 u48 48),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u109 Z2356 109),(R Z7076 u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3564,Z7789,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3982,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z934,Z4967,Z934,Z934⟩,⟨Z1761,Z6186,Z1761,Z1761⟩,⟨(R u113 Z2616 113),(R Z7303 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z293,Z4214,Z293,Z293⟩,⟨Z1146,Z5128,Z1146,Z1146⟩,⟨Z1975,Z6460,Z1975,Z1975⟩,⟨(R u113 Z2933 113),(R Z7455 u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z471,(R Z4588 u63 63),Z471,Z471⟩,⟨Z1354,Z5422,Z1354,Z1354⟩,⟨Z2209,(R Z6934 u80 80),Z2209,Z2209⟩,⟨Z3385,Z7633,Z3385,Z3385⟩⟩,⟨⟨(R u68 Z593 68),(R Z4825 u63 63),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u93 Z1491 93),Z5663,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7108,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4030 u48 48),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1020 84),(R Z5001 u63 63),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1821,Z6274,Z1821,Z1821⟩,⟨(R u62 (R u56 Z2745 56) 62),Z7338,(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨(R u103 Z330 103),Z4347,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1177,(R Z5164 u63 63),Z1177,Z1177⟩,⟨(R u103 Z2025 103),Z6504,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u124 Z3026 124),Z7493,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z502,Z4738,Z502,Z502⟩,⟨Z1386,(R Z5468 u48 48),Z1386,Z1386⟩,⟨(R u44 Z2257 44),Z6974,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3458,Z7657,Z3458,Z3458⟩⟩,⟨⟨Z695,(R Z4850 u32 32),Z695,Z695⟩,⟨(R u93 Z1527 93),(R Z5719 u32 32),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2510 113),Z7150,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3821,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z774 u80 80),Z4906,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1595 93),Z6030,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2532 49),Z7205,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4104 u48 48),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1076 93),Z5059,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1906 109),Z6354,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2831,(R Z7403 u80 80),Z2831,Z2831⟩⟩,⟨⟨Z368,Z4474,Z368,Z368⟩,⟨(R u84 Z1232 84),Z5237,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u45 Z2095 45),Z6596,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R (R u124 (R Z3104 u108 108) 124) u128 128),Z7525,(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩⟩,⟨⟨Z541,Z4769,Z541,Z541⟩,⟨(R u84 Z1441 84),(R (R Z5541 u32 32) u63 63),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2323 109),Z7028,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3527,Z7736,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3876,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z901,Z4928,Z901,Z901⟩,⟨Z1712,Z6118,Z1712,Z1712⟩,⟨(R u49 Z2587 49),Z7248,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z270,Z4168,Z270,Z270⟩,⟨Z1124,(R Z5104 u32 32),Z1124,Z1124⟩,⟨Z1962,Z6416,Z1962,Z1962⟩,⟨(R u56 Z2853 56),(R Z7432 u80 80),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z406,(R Z4532 u32 32),Z406,Z406⟩,⟨Z1310,Z5271,Z1310,Z1310⟩,⟨Z2179,Z6887,Z2179,Z2179⟩,⟨Z3323,Z7559,Z3323,Z3323⟩⟩,⟨⟨Z564,Z4806,Z564,Z564⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5610,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u109 Z2362 109),Z7083,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3575,Z7835,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3992,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z957 u20 20),(R Z4974 u48 48),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1786 u39 39),Z6200,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R (R Z2652 u20 20) u60 60),Z7308,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z297,(R Z4234 u48 48),Z297,Z297⟩,⟨Z1151,(R Z5138 u32 32),Z1151,Z1151⟩,⟨(R u103 Z2008 103),Z6472,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u62 Z2953 62),(R Z7463 u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z478,Z4651,Z478,Z478⟩,⟨Z1358,Z5434,Z1358,Z1358⟩,⟨Z2231,(R Z6944 u80 80),Z2231,Z2231⟩,⟨Z3397,Z7638,Z3397,Z3397⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4829,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1495 93),(R Z5671 u63 63),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),Z7114,(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,Z3639⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),Z4050,(R u84 (R u68 Z175 68) 84),(R u84 (R u68 Z175 68) 84)⟩,⟨(R u84 (R u68 Z1025 68) 84),(R Z5006 u32 32),(R u84 (R u68 Z1025 68) 84),(R u84 (R u68 Z1025 68) 84)⟩,⟨(R u44 Z1829 44),(R Z6302 u80 80),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u62 Z2754 62),Z7353,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z340,(R Z4351 u48 48),Z340,Z340⟩,⟨Z1190,(R Z5178 u48 48),Z1190,Z1190⟩,⟨(R u103 Z2029 103),Z6536,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u124 Z3031 124),Z7502,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z508,Z4742,Z508,Z508⟩,⟨Z1396,(R Z5480 u63 63),Z1396,Z1396⟩,⟨(R (R (R u44 Z2268 44) u48 48) u60 60),Z6982,(R (R (R u44 Z2268 44) u48 48) u60 60),(R (R (R u44 Z2268 44) u48 48) u60 60)⟩,⟨Z3464,Z7664,Z3464,Z3464⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4858 u32 32) u63 63),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1532 93),(R (R Z5737 u32 32) u63 63),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2514 113),Z7174,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3840,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z782,(R Z4910 u32 32),Z782,Z782⟩,⟨(R (R Z1655 u80 80) u128 128),Z6054,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2553 113),Z7211,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4134,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1088 93),Z5066,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1924,Z6368,Z1924,Z1924⟩,⟨(R u56 Z2841 56),(R Z7411 u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z377,(R Z4510 u63 63),Z377,Z377⟩,⟨(R u84 Z1239 84),Z5248,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u109 Z2121 109),Z6614,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u64 (R u62 Z3169 62) 64),Z7531,(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩,⟨⟨Z545,Z4774,Z545,Z545⟩,⟨(R u124 Z1446 124),Z5553,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2328 109),Z7054,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3536,Z7754,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3881,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z908,(R Z4936 u63 63),Z908,Z908⟩,⟨Z1736,Z6138,Z1736,Z1736⟩,⟨(R u49 Z2591 49),Z7279,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z281,(R Z4172 u48 48),Z281,Z281⟩,⟨Z1136,Z5109,Z1136,Z1136⟩,⟨Z1966,Z6428,Z1966,Z1966⟩,⟨(R u64 (R u56 Z2857 56) 64),(R Z7440 u80 80),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4536 u32 32) u48 48),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1322,(R Z5284 u63 63),Z1322,Z1322⟩,⟨(R Z2184 u108 108),(R Z6902 u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3328,Z7572,Z3328,Z3328⟩⟩,⟨⟨Z571,Z4813,Z571,Z571⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5624 u63 63),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2409 109),Z7087,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4006 u32 32),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z962,Z4985,Z962,Z962⟩,⟨(R u103 Z1796 103),(R Z6236 u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u124 (R u84 Z2674 84) 124),Z7312,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z308,Z4314,Z308,Z308⟩,⟨Z1160,(R (R Z5143 u32 32) u48 48),Z1160,Z1160⟩,⟨(R u103 Z2015 103),Z6478,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u124 Z2976 124),(R Z7477 u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z489,(R Z4671 u63 63),Z489,Z489⟩,⟨Z1364,Z5444,Z1364,Z1364⟩,⟨(R Z2236 u108 108),Z6950,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3427,Z7647,Z3427,Z3427⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4837 u63 63),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1499 93),(R Z5693 u48 48),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2490 49),Z7123,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3645⟩⟩,⟨⟨⟨(R u84 (R u68 Z179 68) 84),Z4066,(R u84 (R u68 Z179 68) 84),(R u84 (R u68 Z179 68) 84)⟩,⟨(R u84 Z1030 84),Z5015,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1841 u4 4),(R Z6310 u80 80),(R Z1841 u4 4),(R Z1841 u4 4)⟩,⟨(R (R Z2782 u120 120) u126 126),Z7364,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u103 Z344 103),Z4382,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1197,Z5212,Z1197,Z1197⟩,⟨(R u56 Z2049 56),Z6550,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u124 Z3035 124),Z7508,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z512,(R Z4750 u63 63),Z512,Z512⟩,⟨Z1408,(R Z5520 u63 63),Z1408,Z1408⟩,⟨(R u45 Z2310 45),Z6989,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3488,Z7675,Z3488,Z3488⟩⟩,⟨⟨Z722,(R Z4863 u48 48),Z722,Z722⟩,⟨(R u29 Z1564 29),(R Z5756 u48 48),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2518 113),(R Z7190 u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3856,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4915,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6070,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2557 113),Z7230,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z255,(R Z4148 u32 32),Z255,Z255⟩,⟨Z1108,Z5089,Z1108,Z1108⟩,⟨Z1943,Z6380,Z1943,Z1943⟩,⟨(R u64 (R u56 Z2845 56) 64),(R Z7421 u80 80),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨Z382,(R Z4518 u32 32),Z382,Z382⟩,⟨Z1254,(R Z5258 u32 32),Z1254,Z1254⟩,⟨Z2136,Z6658,Z2136,Z2136⟩,⟨(R Z3258 u128 128),Z7540,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z554,(R Z4779 u48 48),Z554,Z554⟩,⟨(R u84 Z1450 84),(R Z5576 u63 63),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2336 45),(R Z7070 u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3542,Z7770,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3975,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z923 84),Z4957,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1756,Z6154,Z1756,Z1756⟩,⟨(R u113 Z2612 113),(R Z7296 u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z288,Z4198,Z288,Z288⟩,⟨Z1142,Z5117,Z1142,Z1142⟩,⟨Z1971,Z6452,Z1971,Z1971⟩,⟨(R u56 Z2863 56),(R Z7448 u80 80),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z455,Z4554,Z455,Z455⟩,⟨Z1332,(R Z5298 u48 48),Z1332,Z1332⟩,⟨Z2189,Z6918,Z2189,Z2189⟩,⟨Z3373,Z7597,Z3373,Z3373⟩⟩,⟨⟨(R u44 Z578 44),Z4817,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u93 Z1487 93),(R Z5654 u32 32),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7095,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3593⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4012,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u84 Z971 84),Z4992,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1815,Z6256,Z1815,Z1815⟩,⟨(R u113 Z2719 113),Z7332,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z323 u39 39),Z4330,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1170,Z5151,Z1170,Z1170⟩,⟨(R u103 Z2021 103),Z6488,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z2997 u126 126),Z7489,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z497,Z4733,Z497,Z497⟩,⟨Z1374,(R (R Z5459 u32 32) u48 48),Z1374,Z1374⟩,⟨(R Z2240 u108 108),Z6963,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3452,Z7652,Z3452,Z3452⟩⟩,⟨⟨Z671,Z4843,Z671,Z671⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5711 u32 32),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2506 113),Z7133,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3653⟩⟩,⟨⟨⟨(R u84 (R u68 Z184 68) 84),(R Z4080 u32 32),(R u84 (R u68 Z184 68) 84),(R u84 (R u68 Z184 68) 84)⟩,⟨(R u84 (R u68 Z1034 68) 84),(R Z5024 u48 48),(R u84 (R u68 Z1034 68) 84),(R u84 (R u68 Z1034 68) 84)⟩,⟨(R u68 Z1854 68),(R Z6326 u80 80),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R (R Z2786 u120 120) u126 126),Z7384,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z353,(R Z4404 u48 48),Z353,Z353⟩,⟨Z1201,(R Z5217 u48 48),Z1201,Z1201⟩,⟨(R u103 Z2061 103),Z6570,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u124 Z3082 124),Z7513,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z522,Z4755,Z522,Z522⟩,⟨Z1412,Z5526,Z1412,Z1412⟩,⟨(R u109 Z2315 109),Z6996,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3495,Z7688,Z3495,Z3495⟩⟩,⟨⟨Z747,(R Z4875 u63 63),Z747,Z747⟩,⟨(R u93 Z1581 93),(R Z5774 u48 48),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2523 49),(R Z7196 u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28647 ok28647)
