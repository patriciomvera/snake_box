import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s38196 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 69826975227967) (lf 1153055656032239652) (lf 57349)) (node (lf 11342766245) (lf 918841537910636588) (lf 11342766245) (lf 11342766245)) (node (lf 11953940559313576148996) (lf 9371810772940340330536) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 843877) (lf 1130534363923857512) (lf 843877) (lf 843877))) (node (node (lf 4899086345) (lf 3391789) (lf 1153030369411907652) (lf 4899086345)) (node (lf 131403384971407) (lf 1135019269370642508) (lf 131403384971407) (lf 131403384971407)) (node (lf 119310502109321) (lf 8855355988668131672116) (lf 119310502109321) (lf 119310502109321)) (node (lf 1908841) (lf 8707610875103090622472) (lf 1908841) (lf 1908841))) (node (node (lf 14161207443) (lf 3228003) (lf 1153056759033544792) (lf 14161207443)) (node (lf 93696104703966975552176150) (lf 900818886352863248) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 62127843385361) (lf 1130481580922486792) (lf 62127843385361) (lf 62127843385361)) (node (lf 69826572574767) (lf 1153022669072302092) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 4362313745) (lf 109955995164688) (lf 4362313745) (lf 4362313745)) (node (lf 1466539) (lf 7379481341585722294300) (lf 1466539) (lf 1466539)) (node (lf 1108004270018969750) (lf 1130494776941264932) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 139104664461493) (lf 1153055654958497812) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1597587) (lf 141304358772929) (lf 9002947947960004640806) (lf 1597587)) (node (lf 15637749897) (lf 900818886352986164) (lf 15637749897) (lf 15637749897)) (node (lf 98531217821732469624815622) (lf 9372080988917983051816) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990851) (lf 5460866824533992112136) (lf 1990851) (lf 1990851))) (node (node (lf 13624270987) (lf 3522871) (lf 1153049061109858372) (lf 13624270987)) (node (lf 131954281660588) (lf 756690501989793808) (lf 131954281660588) (lf 131954281660588)) (node (lf 1663115) (lf 8265060179407863906358) (lf 1663115) (lf 1663115)) (node (lf 1080992019110232232) (lf 9002893888271801679880) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 14429642899) (lf 3375473) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361651925158) (lf 918839882200645648) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1080987069898653896) (lf 140754333794312) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 9372026984762366017710) (lf 7674584203072756809742) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 88253503491431971867082756) (lf 139648916504592) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953559213) (lf 8264961085922410414108) (lf 12953559213) (lf 12953559213)) (node (lf 778333) (lf 1130531060959739942) (lf 778333) (lf 778333)) (node (lf 140204310421687) (lf 7674737329858134196246) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 13221568645) (lf 3350935) (lf 9076680890955053170744) (lf 13221568645)) (node (lf 11068532865973856059404) (lf 918839882200670272) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57729796874311) (lf 8265060173910305767468) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443580645) (lf 7231790284410349322248) (lf 16443580645) (lf 16443580645))) (node (node (lf 112711552966797) (lf 3342661) (lf 9076770970644182138950) (lf 112711552966797)) (node (lf 64325255864357) (lf 819747494782369808) (lf 64325255864357) (lf 64325255864357)) (node (lf 130306960662733) (lf 8265105220901695832128) (lf 130306960662733) (lf 130306960662733)) (node (lf 68726792478765) (lf 1153035862943596552) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 5973155863) (lf 3187075) (lf 5973155863) (lf 5973155863)) (node (lf 4362543157) (lf 1144026463994478608) (lf 4362543157) (lf 4362543157)) (node (lf 16443449493) (lf 1130494775464869902) (lf 16443449493) (lf 16443449493)) (node (lf 16175194345) (lf 8707538824106122330132) (lf 16175194345) (lf 16175194345))) (node (node (lf 8412526040113556504708) (lf 963856087936163868) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575607) (lf 8855355975473992138780) (lf 12953575607) (lf 12953575607)) (node (lf 6510321741) (lf 140754334187576) (lf 6510321741) (lf 6510321741)) (node (lf 7986815033) (lf 1153056754604359702) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 2617434119) (lf 3522841) (lf 9076770962947600744504) (lf 2617434119)) (node (lf 8707709974640019669132) (lf 963880284506996808) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 99135754491495030974873608) (lf 9371846805035894243374) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 7449927751) (lf 9076473698983914684424) (lf 7449927751) (lf 7449927751))) (node (node (lf 1433743) (lf 3359063) (lf 9003056057440805912656) (lf 1433743)) (node (lf 9002857885867424759972) (lf 1008900880973791248) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 13624729743) (lf 8265105227498765598796) (lf 13624729743) (lf 13624729743)) (node (lf 132507057823917) (lf 1153055654153191432) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 103914386137229) (lf 89620666875920) (lf 103914386137229) (lf 103914386137229)) (node (lf 105565532897448) (lf 8264898035527627112476) (lf 105565532897448) (lf 105565532897448)) (node (lf 103367511432038939215151126) (lf 1130531059751780372) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986896947) (lf 7674737328758622568468) (lf 7986896947) (lf 7986896947))) (node (node (lf 8486322024707362447522) (lf 918841537642201128) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12953559225) (lf 6715425583125804515368) (lf 12953559225) (lf 12953559225)) (node (lf 6510338135) (lf 1130538759688732742) (lf 6510338135) (lf 6510338135)) (node (lf 2056435) (lf 8560172045895129923620) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1106053) (lf 14093884496544365527102) (lf 8560118003799113007142) (lf 1106053)) (node (lf 15637749927) (lf 1080971124496269356) (lf 15637749927) (lf 15637749927)) (node (lf 112713432342661) (lf 8855337967672552390696) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892581) (lf 1130534364192292972) (lf 1892581) (lf 1892581))) (node (node (lf 110512261111941) (lf 3359023) (lf 8781587035567761784900) (lf 110512261111941)) (node (lf 12953444525) (lf 1135024762163740739) (lf 12953444525) (lf 12953444525)) (node (lf 128107132035209) (lf 9371954894725486215220) (lf 128107132035209) (lf 128107132035209)) (node (lf 7584161865) (lf 7674674271766769500168) (lf 7584161865) (lf 7584161865))) (node (node (lf 99516339626131) (lf 3211625) (lf 1153051262549065832) (lf 99516339626131)) (node (lf 135802102669491) (lf 1080962874132037648) (lf 135802102669491) (lf 135802102669491)) (node (lf 12396716465226405969936) (lf 1130494775062216712) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 13503584176538450182190) (lf 7969885229540465754124) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 794641) (lf 112163272884240) (lf 794641) (lf 794641)) (node (lf 1548349) (lf 8855220867485170778140) (lf 1548349) (lf 1548349)) (node (lf 6510288983) (lf 1130522264732368932) (lf 6510288983) (lf 6510288983)) (node (lf 2023543) (lf 7305739397988488773654) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1409359877) (lf 141303419248833) (lf 8707836071577133973542) (lf 1409359877)) (node (lf 3154485291) (lf 1080962877555081268) (lf 3154485291) (lf 3154485291)) (node (lf 127008023060679) (lf 8264952087519248678956) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876069) (lf 7674476113383164837896) (lf 1876069) (lf 1876069))) (node (node (lf 42333143965709) (lf 3522875) (lf 1153055658179723332) (lf 42333143965709)) (node (lf 3691421747) (lf 819740897712504848) (lf 3691421747) (lf 3691421747)) (node (lf 59928820162573) (lf 9371954895824997842998) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449960491) (lf 7969885227341442498568) (lf 7449960491) (lf 7449960491))) (node (node (lf 14429905047) (lf 3482023) (lf 14429905047) (lf 14429905047)) (node (lf 9076653868811560468630) (lf 1135012667535654928) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728659) (lf 1130504670935449612) (lf 1728659) (lf 1728659)) (node (lf 62129856913489) (lf 8560172033800502018062) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 99517413531813) (lf 774708756574732316) (lf 99517413531813) (lf 99517413531813)) (node (lf 12685058205) (lf 7896071240443822080028) (lf 12685058205) (lf 12685058205)) (node (lf 778323) (lf 1130538757541249062) (lf 778323) (lf 778323)) (node (lf 140204310192311) (lf 1153030366324899862) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 11074183301) (lf 3547567) (lf 8560181064089500958776) (lf 11074183301)) (node (lf 15906218155) (lf 1008911876090257472) (lf 15906218155) (lf 15906218155)) (node (lf 57729259986953) (lf 9298167914032467279916) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676933) (lf 8559955857719852957704) (lf 15906676933) (lf 15906676933))) (node (node (lf 918828892453707914) (lf 3293511) (lf 9076843028238220197958) (lf 918828892453707914)) (node (lf 93091568025198314593337364) (lf 963862685005709328) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8707854109071898132676) (lf 8855446067257749012544) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129722466349) (lf 9002983960264349253640) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 3825377289) (lf 3416479) (lf 3825377289) (lf 3825377289)) (node (lf 466997) (lf 1144031961552699408) (lf 466997) (lf 466997)) (node (lf 1098999269854691524) (lf 1130517865209397262) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 141303419347177) (lf 7674674278363839266836) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 56628540203047) (lf 1080953531236483100) (lf 56628540203047) (lf 56628540203047)) (node (lf 12819292335) (lf 9298122869240100470812) (lf 12819292335) (lf 12819292335)) (node (lf 6241755165) (lf 1130531062973005892) (lf 6241755165) (lf 6241755165)) (node (lf 7852466233) (lf 7674593222366639472676) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 10134560903) (lf 3178789) (lf 9076861034940148318264) (lf 10134560903)) (node (lf 61026049777679) (lf 1080973874818842696) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595147973) (lf 9371954891426951331886) (lf 128106595147973) (lf 128106595147973)) (node (lf 6912794663) (lf 7674584199774221926408) (lf 6912794663) (lf 6912794663))) (node (node (lf 1140973577) (lf 3490135) (lf 9076861048134287851600) (lf 1140973577)) (node (lf 9002857885867424645268) (lf 810743593928343568) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 114362766901390) (lf 9372026965513663807564) (lf 114362766901390) (lf 114362766901390)) (node (lf 139104127590605) (lf 6789140486433576091660) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 120958896808084) (lf 92369915805712) (lf 120958896808084) (lf 120958896808084)) (node (lf 499755) (lf 6641602571436743295004) (lf 499755) (lf 499755)) (node (lf 119311441748167) (lf 140754333892628) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880243) (lf 9076689878363098628116) (lf 16577880243) (lf 16577880243))) (node (node (lf 1384489) (lf 1080971124227833896) (lf 1384489) (lf 1384489)) (node (lf 565315) (lf 9371756729744811786280) (lf 565315) (lf 565315)) (node (lf 6510321745) (lf 1130533262801600592) (lf 6510321745) (lf 6510321745)) (node (lf 14020088513050675347516) (lf 7969930278730879074340) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 1597573) (lf 1153061709118619838) (lf 1153022670817132582) (lf 1597573)) (node (lf 12416524453) (lf 864786790463569966) (lf 12416524453) (lf 12416524453)) (node (lf 125907840311429) (lf 8265060171711282511912) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876131) (lf 1130537662861443182) (lf 1876131) (lf 1876131))) (node (node (lf 900812293645844612) (lf 3375413) (lf 8560262135479863541828) (lf 900812293645844612)) (node (lf 16174817455) (lf 1135030264486920288) (lf 16174817455) (lf 16174817455)) (node (lf 8560262138234951729288) (lf 7896071254737473241142) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789404873) (lf 8781478916191355863048) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10537312389) (lf 3359083) (lf 9076897092324469669996) (lf 10537312389)) (node (lf 101717107859607) (lf 900819985864507408) (lf 101717107859607) (lf 101717107859607)) (node (lf 16174948557) (lf 1130517864806744072) (lf 16174948557) (lf 16174948557)) (node (lf 16175194343) (lf 9002947933666353479692) (lf 16175194343) (lf 16175194343))) (node (node (lf 319523) (lf 123151745310736) (lf 319523) (lf 319523)) (node (lf 8389140541) (lf 7379508363183486566428) (lf 8389140541) (lf 8389140541)) (node (lf 6510288969) (lf 1130537657895387172) (lf 6510288969) (lf 6510288969)) (node (lf 8523800663) (lf 9076626829067826954262) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 2483134469) (lf 9482770506746634698944) (lf 9076861025044543668262) (lf 2483134469)) (node (lf 11611234443) (lf 864791194952532022) (lf 11611234443) (lf 11611234443)) (node (lf 15503777927) (lf 7379562415175108132908) (lf 15503777927) (lf 15503777927)) (node (lf 7047258149) (lf 6789041405042750504968) (lf 7047258149) (lf 7047258149))) (node (node (lf 81000833945388945089052676) (lf 3440961) (lf 8707800060372300988486) (lf 81000833945388945089052676)) (node (lf 16308936883) (lf 963856087935844368) (lf 16308936883) (lf 16308936883)) (node (lf 100344827939109294114947084) (lf 8855337980866691924032) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726059) (lf 9076689871766028861448) (lf 15906726059) (lf 15906726059))) (node (node (lf 1543675913) (lf 3252619) (lf 1543675913) (lf 1543675913)) (node (lf 3825655861) (lf 1008916274136809488) (lf 3825655861) (lf 3825655861)) (node (lf 14564352149) (lf 1130522263121756172) (lf 14564352149) (lf 14564352149)) (node (lf 1657386792662171728) (lf 9002947934765865107470) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 125905424130181) (lf 819740898585133084) (lf 125905424130181) (lf 125905424130181)) (node (lf 16980091037) (lf 9371810766343270563868) (lf 16980091037) (lf 16980091037)) (node (lf 1810643) (lf 1130517868027969592) (lf 1810643) (lf 1810643)) (node (lf 1144050111280234678) (lf 1153035863883120662) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 1105927) (lf 3293449) (lf 8560226100085774745656) (lf 1105927)) (node (lf 11611185293) (lf 1135012670153392192) (lf 11611185293) (lf 11611185293)) (node (lf 57730333745221) (lf 8264952088618760306734) (lf 57730333745221) (lf 57730333745221)) (node (lf 15369543845) (lf 6124994647185017716744) (lf 15369543845) (lf 15369543845))) (node (node (lf 9961448974183116652550) (lf 3539273) (lf 1153051260267364422) (lf 9961448974183116652550)) (node (lf 134702322573461) (lf 1144006672784883728) (lf 134702322573461) (lf 134702322573461)) (node (lf 8707854109071898083468) (lf 8855355999663247949896) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104396091627) (lf 9003056017858387312648) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 729097) (lf 3539325) (lf 729097) (lf 729097)) (node (lf 466985) (lf 1135039055815114768) (lf 466985) (lf 466985)) (node (lf 1098999269451923604) (lf 140754333843470) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 17248952557) (lf 8781478922788425629716) (lf 17248952557) (lf 17248952557))) (node (node (lf 88859811120682653817520134) (lf 1144003926019784732) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 17114325167) (lf 9371954881531346681884) (lf 17114325167) (lf 17114325167)) (node (lf 16980386013) (lf 1130538759554515012) (lf 16980386013) (lf 16980386013)) (node (lf 1693418338057388088) (lf 1153012775078117412) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 11208351879) (lf 3162407) (lf 1153055657374416952) (lf 11208351879)) (node (lf 11142328850567594852366) (lf 1144024269602144328) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 114912455614601) (lf 7527136372163099492404) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257831) (lf 8781388844198808289288) (lf 15638257831) (lf 15638257831))) (node (node (lf 44531361882121) (lf 3375457) (lf 8781695132953935151192) (lf 44531361882121)) (node (lf 65424767508519) (lf 918829986595848208) (lf 65424767508519) (lf 65424767508519)) (node (lf 1712209) (lf 9371954913417183887446) (lf 1712209) (lf 1712209)) (node (lf 9298240007368016167116) (lf 6789149493632830849036) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 12751913102) (lf 107214061027344) (lf 12751913102) (lf 12751913102)) (node (lf 94905178124558540946620442) (lf 7527046286976412385308) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 119311441649815) (lf 1130512368188047382) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852679221) (lf 9076734914359372414996) (lf 7852679221) (lf 7852679221))) (node (node (lf 31338833174537) (lf 1144006672785104936) (lf 31338833174537) (lf 31338833174537)) (node (lf 1614019) (lf 7896026211044618059816) (lf 1614019) (lf 1614019)) (node (lf 141302345474265) (lf 140754334384208) (lf 141302345474265) (lf 141302345474265)) (node (lf 141304224719085) (lf 9002947946860493013028) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 1597575) (lf 141304359002337) (lf 7674737338654227218470) (lf 1597575)) (node (lf 128105521160357) (lf 1008913530592428078) (lf 128105521160357) (lf 128105521160357)) (node (lf 56630687899719) (lf 9371909852132142661672) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892515) (lf 1130538762775740532) (lf 1892515) (lf 1892515))) (node (node (lf 9597722763) (lf 3408183) (lf 9076770969544670511172) (lf 9597722763)) (node (lf 16174817449) (lf 1135039060579942512) (lf 16174817449) (lf 16174817449)) (node (lf 1679563) (lf 7896107283534492270646) (lf 1679563) (lf 1679563)) (node (lf 1080992019110461640) (lf 7674728314962298044424) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1237015) (lf 3162479) (lf 1237015) (lf 1237015)) (node (lf 135801968418967) (lf 1080963973643681808) (lf 135801968418967) (lf 135801968418967)) (node (lf 123709085556937) (lf 1130534357481406472) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114718443) (lf 1153051256375050252) (lf 17114718443) (lf 17114718443))) (node (node (lf 1400995) (lf 131954482479120) (lf 1400995) (lf 1400995)) (node (lf 4094009373) (lf 9297969746852769595420) (lf 4094009373) (lf 4094009373)) (node (lf 14564384969) (lf 1130511269750145062) (lf 14564384969) (lf 14564384969)) (node (lf 69826975260727) (lf 7969876227838769135638) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 4630814725) (lf 3195139) (lf 7674728341350577111096) (lf 4630814725)) (node (lf 1417261) (lf 900825489529700416) (lf 1417261) (lf 1417261)) (node (lf 48933166964805) (lf 9371810775139363586092) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852564549) (lf 5534689829625983565832) (lf 7852564549) (lf 7852564549))) (node (node (lf 112711552835723) (lf 3195205) (lf 1153035867104346182) (lf 112711552835723)) (node (lf 1482805) (lf 1144000075715018768) (lf 1482805) (lf 1482805)) (node (lf 112713566560397) (lf 8265060184905422045248) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941613) (lf 8707800026287440527368) (lf 1941613) (lf 1941613))) (node (node (lf 466967) (lf 3449251) (lf 466967) (lf 466967)) (node (lf 3825655849) (lf 963882476215304208) (lf 3825655849) (lf 3825655849)) (node (lf 16443482329) (lf 1130534357749841932) (lf 16443482329) (lf 16443482329)) (node (lf 141303419363565) (lf 9076861011850404134926) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 6641602578041397330052) (lf 900805692213452828) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8523358271) (lf 9298059818845317169180) (lf 8523358271) (lf 8523358271)) (node (lf 2056403) (lf 1130534360702631992) (lf 2056403) (lf 2056403)) (node (lf 7986913385) (lf 8707908120375079010326) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 4764803079) (lf 3326221) (lf 1153035866164822072) (lf 4764803079)) (node (lf 15906218125) (lf 918844280247222307) (lf 15906218125) (lf 15906218125)) (node (lf 48933703852041) (lf 7896071250339426730030) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986815079) (lf 7674521149379438624776) (lf 7986815079) (lf 7986815079))) (node (node (lf 11745222795) (lf 3178833) (lf 8707836094666878156880) (lf 11745222795)) (node (lf 134702591025301) (lf 864785690750451728) (lf 134702591025301) (lf 134702591025301)) (node (lf 16040730823) (lf 9371954905720602493000) (lf 16040730823) (lf 16040730823)) (node (lf 139104127639725) (lf 9003074032256896827400) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 237595) (lf 3441023) (lf 237595) (lf 237595)) (node (lf 106115288703145) (lf 7084306414808068325404) (lf 106115288703145) (lf 106115288703145)) (node (lf 48934106488855) (lf 1130511268542185492) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175145169) (lf 7674728321559367811092) (lf 16175145169) (lf 16175145169))) (node (node (lf 127005875314855) (lf 900812295390167080) (lf 127005875314855) (lf 127005875314855)) (node (lf 1441187619047702584) (lf 7379472340983537303592) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1810589) (lf 1130531063107223622) (lf 1810589) (lf 1810589)) (node (lf 1040507) (lf 8781478931584518651940) (lf 1040507) (lf 1040507)))) (node (node (node (lf 13356032135) (lf 3309863) (lf 8560181070686570725444) (lf 13356032135)) (node (lf 12819226791) (lf 1080976068271767619) (lf 12819226791) (lf 12819226791)) (node (lf 119311039013061) (lf 9298023803242437673012) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577781959) (lf 7305658325498614562824) (lf 16577781959) (lf 16577781959))) (node (node (lf 10134659219) (lf 3490145) (lf 9076861052532334362712) (lf 10134659219)) (node (lf 65424633159703) (lf 1135002771930857488) (lf 65424633159703) (lf 65424633159703)) (node (lf 62128917192781) (lf 9372081028500401651824) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298226494919463764140) (lf 7674674273965792755724) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12751913102) (lf 105564055535632) (lf 12751913102) (lf 12751913102)) (node (lf 2056381) (lf 9297933718055750565916) (lf 2056381) (lf 2056381)) (node (lf 135804116066455) (lf 1130534358420930582) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980549875) (lf 8707908119275567382548) (lf 16980549875) (lf 16980549875))) (node (node (lf 57728185999397) (lf 864785690951942188) (lf 57728185999397) (lf 57728185999397)) (node (lf 1613893) (lf 7527136365566029725736) (lf 1613893) (lf 1613893)) (node (lf 123709823844560) (lf 1130537661385048152) (lf 123709823844560) (lf 123709823844560)) (node (lf 9445872513900345000124) (lf 8707836070477622345764) (lf 9445872513900345000124) (lf 9445872513900345000124)))))) (node (node (node (node (node (lf 90117) (lf 14093884496544902529118) (lf 7231952430489609371686) (lf 90117)) (node (lf 92919941079177) (lf 1008900885470511148) (lf 92919941079177) (lf 92919941079177)) (node (lf 11953940561512599404548) (lf 7527172394363048755240) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 827427) (lf 1130537662458789992) (lf 827427) (lf 827427))) (node (node (lf 4899282953) (lf 3440941) (lf 7969930296323065118788) (lf 4899282953)) (node (lf 131403384938639) (lf 1144026466477916236) (lf 131403384938639) (lf 131403384938639)) (node (lf 128106595131529) (lf 9298077846437966217268) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584161895) (lf 1153012773199069192) (lf 7584161895) (lf 7584161895))) (node (node (lf 945853788350218387) (lf 3309923) (lf 8781713156148537688168) (lf 945853788350218387)) (node (lf 93696104730989123407757334) (lf 918833285130780688) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 62128917192721) (lf 1130484879457419272) (lf 62128917192721) (lf 62128917192721)) (node (lf 69826438324271) (lf 7305793435686459179020) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 6509797393) (lf 109964249595920) (lf 6509797393) (lf 6509797393)) (node (lf 2056371) (lf 7527055294175667142684) (lf 2056371) (lf 2056371)) (node (lf 1108003719927611542) (lf 1130504672546062372) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16980549813) (lf 1153056754470141972) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 7158066364012550996100) (lf 141304224686305) (lf 9076734924254977064998) (lf 7158066364012550996100)) (node (lf 128105521160329) (lf 900827139937992756) (lf 128105521160329) (lf 128105521160329)) (node (lf 12027736550504384708614) (lf 8264925065921484406828) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990819) (lf 6789032397843495747592) (lf 1990819) (lf 1990819))) (node (node (lf 909820592747806859) (lf 3359035) (lf 9076861041537218084932) (lf 909820592747806859)) (node (lf 131954281660584) (lf 774704900767711248) (lf 131954281660584) (lf 131954281660584)) (node (lf 1679437) (lf 8265105215404137693238) (lf 1679437) (lf 1679437)) (node (lf 1080992018976014504) (lf 9076680864566774104072) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 118209782145171) (lf 3408241) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925142) (lf 963875879145439248) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728595) (lf 1130481581190922252) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 1153022669206519822) (lf 1974385) (lf 1974385))) (node (node (lf 88255274378863047984037892) (lf 139646432993296) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953559197) (lf 9371765730346996776988) (lf 12953559197) (lf 12953559197)) (node (lf 761939) (lf 1130533259983028262) (lf 761939) (lf 761939)) (node (lf 135805995245751) (lf 7969885235038023893014) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 10000375941) (lf 3449251) (lf 1153029269094957112) (lf 10000375941)) (node (lf 11068532865973856010252) (lf 963875884313002048) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 44535120453641) (lf 9298077842039919706156) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638241477) (lf 7305577260705321746440) (lf 15638241477) (lf 15638241477))) (node (node (lf 774704907278172292) (lf 3162439) (lf 1153040265150922822) (lf 774704907278172292)) (node (lf 64325255864341) (lf 864783491727163408) (lf 64325255864341) (lf 64325255864341)) (node (lf 130306960629957) (lf 8855401031261475225664) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129722662989) (lf 8560262102494514708488) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 172041) (lf 3219847) (lf 172041) (lf 172041)) (node (lf 4362543157) (lf 1008923970718318608) (lf 4362543157) (lf 4362543157)) (node (lf 16443482309) (lf 1130504671069667342) (lf 16443482309) (lf 16443482309)) (node (lf 141303419363537) (lf 1153003977911222292) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1368103) (lf 1008895937198424092) (lf 1368103) (lf 1368103)) (node (lf 12953575599) (lf 9298077833243826683932) (lf 12953575599) (lf 12953575599)) (node (lf 8389402717) (lf 1130512371275055172) (lf 8389402717) (lf 8389402717)) (node (lf 7986683961) (lf 6789149506826970382372) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 4764917767) (lf 3391773) (lf 8707908139066776682552) (lf 4764917767)) (node (lf 1433647) (lf 1008916278633300040) (lf 1433647) (lf 1433647)) (node (lf 99135754527527676485877768) (lf 8265060175009817395246) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449927719) (lf 1153003977105915912) (lf 7449927719) (lf 7449927719))) (node (node (lf 9346855575561) (lf 3408215) (lf 9076843033735778336848) (lf 9346855575561)) (node (lf 9002857885867424759956) (lf 1080958476085461008) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16040681615) (lf 8855446073854818779212) (lf 16040681615) (lf 16040681615)) (node (lf 139104396091597) (lf 1153056753664835592) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 121506572181645) (lf 85766403489808) (lf 121506572181645) (lf 121506572181645)) (node (lf 105565532881064) (lf 8855193845887406506012) (lf 105565532881064) (lf 105565532881064)) (node (lf 103367511405016791359471638) (lf 1130533258775068692) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577896691) (lf 7969885233938512265236) (lf 16577896691) (lf 16577896691))) (node (node (lf 8486285992611741450374) (lf 963877533915988008) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17248559293) (lf 7084360464600666636328) (lf 17248559293) (lf 17248559293)) (node (lf 8523620447) (lf 140754334302278) (lf 8523620447) (lf 8523620447)) (node (lf 2056427) (lf 1153029267752779812) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1138821) (lf 141304358953199) (lf 8707691956389057855526) (lf 1138821)) (node (lf 101716168335497) (lf 1135001675037114412) (lf 101716168335497) (lf 101716168335497)) (node (lf 13490495621) (lf 9298059825442386935848) (lf 13490495621) (lf 13490495621)) (node (lf 1925349) (lf 1130537662727225452) (lf 1925349) (lf 1925349))) (node (node (lf 92368171745412) (lf 3408175) (lf 9002947964452679057476) (lf 92368171745412)) (node (lf 16174669997) (lf 1080987066810892384) (lf 16174669997) (lf 16174669997)) (node (lf 128107668906121) (lf 9298239976024551850036) (lf 128107668906121) (lf 128107668906121)) (node (lf 7584161833) (lf 7969822176946659196936) (lf 7584161833) (lf 7584161833))) (node (node (lf 10537312403) (lf 3228009) (lf 1153056760107286632) (lf 10537312403)) (node (lf 105015777091751) (lf 1135006070465789968) (lf 105015777091751) (lf 105015777091751)) (node (lf 12396716473473078722576) (lf 1130504670667014152) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 140203907735787) (lf 8560181039900245147660) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 794689) (lf 117658683621392) (lf 794689) (lf 794689)) (node (lf 4362575925) (lf 9297942725255005323292) (lf 4362575925) (lf 4362575925)) (node (lf 5973401673) (lf 1130531060825522212) (lf 5973401673) (lf 5973401673)) (node (lf 8523800691) (lf 7674674279463350894614) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 2483101701) (lf 1157564759124345056) (lf 1153040263003439142) (lf 2483101701)) (node (lf 7181017131) (lf 1080962874132160564) (lf 7181017131) (lf 7181017131)) (node (lf 118210990497927) (lf 8855247897879028072492) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315726437) (lf 7969624018563054534664) (lf 7315726437) (lf 7315726437))) (node (node (lf 42334217707533) (lf 3350935) (lf 1153056757691367492) (lf 42334217707533)) (node (lf 7717969971) (lf 864776894657298448) (lf 7717969971) (lf 7717969971)) (node (lf 59928551661581) (lf 7527172407557188288576) (lf 59928551661581) (lf 59928551661581)) (node (lf 109412288176133265261412394) (lf 8560181037701221892104) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 118209782145159) (lf 3506545) (lf 118209782145159) (lf 118209782145159)) (node (lf 1515577) (lf 1144019866924613648) (lf 1515577) (lf 1515577)) (node (lf 14430134419) (lf 1130511268005314572) (lf 14430134419) (lf 14430134419)) (node (lf 62129722695761) (lf 7969885230639977381902) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 95119098552453) (lf 783715955829489692) (lf 95119098552453) (lf 95119098552453)) (node (lf 16980091061) (lf 8265006121918684200988) (lf 16980091061) (lf 16980091061)) (node (lf 778315) (lf 140754334040102) (lf 778315) (lf 778315)) (node (lf 135805189939383) (lf 8560226081394077073430) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 13221666949) (lf 3178761) (lf 9076689898154307928120) (lf 13221666949)) (node (lf 130303739125925) (lf 1008913531800387648) (lf 130303739125925) (lf 130303739125925)) (node (lf 48933703852101) (lf 9371954890327439704108) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906676901) (lf 8707529810309797806088) (lf 15906676901) (lf 15906676901))) (node (node (lf 918828892453707908) (lf 3342663) (lf 1153049061244076102) (lf 918828892453707908)) (node (lf 93091568025198314593222676) (lf 1008898681950502928) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8117504253868195217548) (lf 9298167925027583557696) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68726792233005) (lf 9076770936559321677832) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5972860937) (lf 3441021) (lf 5972860937) (lf 5972860937)) (node (lf 4362543145) (lf 1080987063388209168) (lf 4362543145) (lf 4362543145)) (node (lf 990910679371776148) (lf 1130531059349127182) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 132507057856721) (lf 7969822183543728963604) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 88858040197222780681601030) (lf 1080949679992627228) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1564855) (lf 9371909845535072895004) (lf 1564855) (lf 1564855)) (node (lf 8389369885) (lf 1130533261996294212) (lf 8389369885) (lf 8389369885)) (node (lf 7047159865) (lf 7969741127546529169444) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 11208302727) (lf 3195173) (lf 1153051259327840312) (lf 11208302727)) (node (lf 11142112669538808283150) (lf 1135017065582231619) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 110514274869385) (lf 7084369478396991160372) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040927463) (lf 7969732104954111623176) (lf 16040927463) (lf 16040927463))) (node (node (lf 44531361898505) (lf 3539287) (lf 1153051260938453072) (lf 44531361898505)) (node (lf 1499191) (lf 819750793317302288) (lf 1499191) (lf 1499191)) (node (lf 130855844003982) (lf 9372081008709192351820) (lf 130855844003982) (lf 130855844003982)) (node (lf 139104127590573) (lf 7674584201973245181964) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 120958896808076) (lf 94568939094032) (lf 120958896808076) (lf 120958896808076)) (node (lf 516147) (lf 6715389547731715719196) (lf 516147) (lf 516147)) (node (lf 135804250415315) (lf 1130494776001740822) (lf 135804250415315) (lf 135804250415315)) (node (lf 9224480056519836713138) (lf 1153030366190682132) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 31338833174565) (lf 1134999476013858856) (lf 31338833174565) (lf 31338833174565)) (node (lf 581699) (lf 7084369471799921393704) (lf 581699) (lf 581699)) (node (lf 6510288977) (lf 1130534362313244752) (lf 6510288977) (lf 6510288977)) (node (lf 14020088513050675216444) (lf 8560226089090658467876) (lf 14020088513050675216444) (lf 14020088513050675216444))))) (node (node (node (node (lf 1138823) (lf 1153061709118554302) (lf 7674728331454972461094) (lf 1138823)) (node (lf 11342749833) (lf 900827139535339566) (lf 11342749833) (lf 11342749833)) (node (lf 15369543813) (lf 8855355982071061905448) (lf 15369543813) (lf 15369543813)) (node (lf 1925351) (lf 1130538762373087342) (lf 1925351) (lf 1925351))) (node (node (lf 109962438189190) (lf 3391797) (lf 8707836088069808390212) (lf 109962438189190)) (node (lf 12953428137) (lf 1144037463741677664) (lf 12953428137) (lf 12953428137)) (node (lf 8560262142083443769480) (lf 8265006136212335362102) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789388457) (lf 9076626821371245559816) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 12147990677) (lf 3178861) (lf 1153055660864077932) (lf 12147990677)) (node (lf 135802102669479) (lf 918834384642424848) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101206729) (lf 1130522262853320712) (lf 15101206729) (lf 15101206729)) (node (lf 17114734831) (lf 8560262104693537964044) (lf 17114734831) (lf 17114734831))) (node (node (lf 417827) (lf 123158389325840) (lf 417827) (lf 417827)) (node (lf 4094074925) (lf 7527082315773431414812) (lf 4094074925) (lf 4094074925)) (node (lf 794713) (lf 1130538757407031332) (lf 794713) (lf 794713)) (node (lf 8523800631) (lf 1153022669743390742) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 4630618117) (lf 1157564758318907584) (lf 1153051258119880742) (lf 4630618117)) (node (lf 15772000427) (lf 900819985864613942) (lf 15772000427) (lf 15772000427)) (node (lf 8486466154191170060422) (lf 7527136367765052981292) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852630117) (lf 8707502788712033533960) (lf 7852630117) (lf 7852630117))) (node (node (lf 81000834017446539126980612) (lf 3522881) (lf 8781587036667273412678) (lf 81000834017446539126980612)) (node (lf 12282388627) (lf 1008892084880637968) (lf 12282388627) (lf 12282388627)) (node (lf 100344827939109294114897932) (lf 9298059838636526469184) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943787) (lf 1153030365385375752) (lf 16040943787) (lf 16040943787))) (node (node (lf 3825393685) (lf 3375481) (lf 3825393685) (lf 3825393685)) (node (lf 3825655861) (lf 1080973869248479248) (lf 3825655861) (lf 3825655861)) (node (lf 16443400389) (lf 1130531059214909452) (lf 16443400389) (lf 16443400389)) (node (lf 1657386792662138960) (lf 9076734911060837531662) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 99517413499013) (lf 864780749122306076) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564735) (lf 7896107269240841109532) (lf 1564735) (lf 1564735)) (node (lf 1810635) (lf 1130522266074546232) (lf 1810635) (lf 1810635)) (node (lf 1112522164304265398) (lf 8560262110191096102934) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1006706695) (lf 3326217) (lf 8707800052675719594040) (lf 1006706695)) (node (lf 15906218149) (lf 1135012667535679552) (lf 15906218149) (lf 15906218149)) (node (lf 48933166948361) (lf 9371756733043346669614) (lf 48933166948361) (lf 48933166948361)) (node (lf 9003074085041038983332) (lf 6789077433839769534472) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1215997189231337478) (lf 3391821) (lf 1153055658313941062) (lf 1215997189231337478)) (node (lf 103916265447589) (lf 783720896249823248) (lf 103916265447589) (lf 103916265447589)) (node (lf 14027415751) (lf 9298077857433082495048) (lf 14027415751) (lf 14027415751)) (node (lf 132507057873101) (lf 9076842994153359736840) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 729145) (lf 3359103) (lf 729145) (lf 729145)) (node (lf 106115288719541) (lf 1144046255204073488) (lf 106115288719541) (lf 106115288719541)) (node (lf 1098999269854576788) (lf 1130493676355878932) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16175177937) (lf 9076626827968315326484) (lf 16175177937) (lf 16175177937))) (node (node (lf 88859811120685952352403462) (lf 1144000075715338268) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 2089151) (lf 9298239962830412316700) (lf 2089151) (lf 2089151)) (node (lf 15101304989) (lf 140754334285892) (lf 15101304989) (lf 15101304989)) (node (lf 1693417238545760312) (lf 7674674287159932289060) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 13355835527) (lf 3211559) (lf 1153056756886061112) (lf 13355835527)) (node (lf 11142328850567594819598) (lf 1008918477656555596) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 128107668906183) (lf 7896071253637961613364) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577847527) (lf 9002749773083725561864) (lf 16577847527) (lf 16577847527))) (node (node (lf 5435957261) (lf 3408225) (lf 9076843038133824847960) (lf 5435957261)) (node (lf 65424767508503) (lf 963865983540641808) (lf 65424767508503) (lf 65424767508503)) (node (lf 53331750395977) (lf 9298240000213807661152) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298240007368016167084) (lf 7674593209172499939340) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1228942) (lf 98966985670672) (lf 1228942) (lf 1228942)) (node (lf 1564861) (lf 7895981168451274506268) (lf 1564861) (lf 1564861)) (node (lf 135804250415255) (lf 1130517865746268182) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389566517) (lf 8560262109091584475156) (lf 8389566517) (lf 8389566517))) (node (node (lf 57728185999399) (lf 1144021519011135528) (lf 57728185999399) (lf 57728185999399)) (node (lf 1630403) (lf 8855256902879259574312) (lf 1630403) (lf 1630403)) (node (lf 141302345474257) (lf 1130531064315183192) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304224653501) (lf 9076734923155465437220) (lf 141304224653501) (lf 141304224653501))))) (node (node (node (node (lf 1204363) (lf 141304359002305) (lf 8560181054193896308774) (lf 1204363)) (node (lf 128104447385737) (lf 1135002774548742190) (lf 128104447385737) (lf 128104447385737)) (node (lf 47833655336967) (lf 8855446054063609479208) (lf 47833655336967) (lf 47833655336967)) (node (lf 1990891) (lf 140754334679156) (lf 1990891) (lf 1990891))) (node (node (lf 11476770955) (lf 3424567) (lf 1153040265016705092) (lf 11476770955)) (node (lf 105564794618024) (lf 1144046255204073539) (lf 105564794618024) (lf 105564794618024)) (node (lf 15772262603) (lf 8265042165009354391606) (lf 15772262603) (lf 15772262603)) (node (lf 1080992019110461608) (lf 7969876220142187741192) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 5838659603) (lf 3211631) (lf 5838659603) (lf 5838659603)) (node (lf 105015642742935) (lf 1135007169977434128) (lf 105015642742935) (lf 105015642742935)) (node (lf 132505178579145) (lf 1130537656016338952) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114718439) (lf 1153055654421626892) (lf 17114718439) (lf 17114718439))) (node (node (lf 1466531) (lf 138549404860432) (lf 1466531) (lf 1466531)) (node (lf 8389107757) (lf 7084369465202851627036) (lf 8389107757) (lf 8389107757)) (node (lf 123709622509769) (lf 1130512369261789222) (lf 123709622509769) (lf 123709622509769)) (node (lf 65428660084791) (lf 8560172038198548529174) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 9463472261) (lf 3219847) (lf 7969876246530466807864) (lf 9463472261)) (node (lf 59926403915789) (lf 900825483422752832) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259987013) (lf 7527172396562072010796) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564517) (lf 6051198663690790535176) (lf 7852564517) (lf 7852564517))) (node (node (lf 95118293049477) (lf 3227973) (lf 8560262136579375169606) (lf 95118293049477)) (node (lf 31339638579237) (lf 774711497837576208) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510062301381) (lf 8855355995265201438784) (lf 121510062301381) (lf 121510062301381)) (node (lf 68727060930667) (lf 8781587002582412951560) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 729111) (lf 3473785) (lf 729111) (lf 729111)) (node (lf 3825655849) (lf 1008918473160097808) (lf 3825655849) (lf 3825655849)) (node (lf 14832836757) (lf 1130537656284774412) (lf 14832836757) (lf 14832836757)) (node (lf 16175194349) (lf 6789077440436839301140) (lf 16175194349) (lf 16175194349))) (node (node (lf 8412526040113757855906) (lf 900827138327379996) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4228309039) (lf 9371846795140289593372) (lf 4228309039) (lf 4228309039)) (node (lf 2056395) (lf 1130537659237564472) (lf 2056395) (lf 2056395)) (node (lf 7986913369) (lf 9076843001849941131286) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 1543626759) (lf 3162383) (lf 8560262128882793775160) (lf 1543626759)) (node (lf 103915460010125) (lf 918844280247222339) (lf 103915460010125) (lf 103915460010125)) (node (lf 57729796874249) (lf 8265006131814288850990) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274567) (lf 7969669054559328321544) (lf 7047274567) (lf 7047274567))) (node (node (lf 11745222791) (lf 3211601) (lf 9076770976141740277840) (lf 11745222791)) (node (lf 103915996881045) (lf 900814488306286608) (lf 103915996881045) (lf 103915996881045)) (node (lf 14027382927) (lf 9298239987019668127816) (lf 14027382927) (lf 14027382927)) (node (lf 130307900154029) (lf 9076861008551869251592) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1286173) (lf 3473791) (lf 1286173) (lf 1286173)) (node (lf 864792845495992488) (lf 7379454319987958022172) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 65426915254295) (lf 1130512368053829652) (lf 65426915254295) (lf 65426915254295)) (node (lf 17248952529) (lf 7969876226739257507860) (lf 17248952529) (lf 17248952529))) (node (node (lf 127004935774343) (lf 900827139132686376) (lf 127004935774343) (lf 127004935774343)) (node (lf 12953575609) (lf 7084333443002902364200) (lf 12953575609) (lf 12953575609)) (node (lf 16980353229) (lf 1130533262130511942) (lf 16980353229) (lf 16980353229)) (node (lf 1007723) (lf 9002839860469435924516) (lf 1007723) (lf 1007723)))) (node (node (node (lf 1122313) (lf 3326247) (lf 8707755023276515573828) (lf 1122313)) (node (lf 11745419407) (lf 1080976073842098252) (lf 11745419407) (lf 11745419407)) (node (lf 128107132035269) (lf 9371810779537410097204) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781927) (lf 7674593206973476683784) (lf 16577781927) (lf 16577781927))) (node (node (lf 12013707411) (lf 3514795) (lf 1153051261475323992) (lf 12013707411)) (node (lf 93694038668630720082395158) (lf 1144009971319816208) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53331750395921) (lf 137997836312584) (lf 53331750395921) (lf 53331750395921)) (node (lf 9298240007367613317292) (lf 7969822179145682452492) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 237585) (lf 105557613084688) (lf 237585) (lf 237585)) (node (lf 1564851) (lf 9371720694350722990108) (lf 1564851) (lf 1564851)) (node (lf 1108004270019068102) (lf 1130537656955863062) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 139104664576181) (lf 9076843000750429503508) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 57727112224777) (lf 900814488306475052) (lf 57727112224777) (lf 57727112224777)) (node (lf 11953940561512800755778) (lf 8265006128515753967656) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 140752589652184) (lf 1130538760896692312) (lf 140752589652184) (lf 140752589652184)) (node (lf 9445872513899808129212) (lf 1153040262869221412) (lf 9445872513899808129212) (lf 9445872513899808129212)))))) (node (node (node (node (node (lf 548871) (lf 14093884496544902529086) (lf 7674674288259443916838) (lf 548871)) (node (lf 12416524455) (lf 1008913530458210348) (lf 12416524455) (lf 12416524455)) (node (lf 13758963909) (lf 7896107275837910876200) (lf 13758963909) (lf 13758963909)) (node (lf 942187) (lf 1130538761970434152) (lf 942187) (lf 942187))) (node (node (lf 79791760605864921497911300) (lf 3457325) (lf 8560226106682844512324) (lf 79791760605864921497911300)) (node (lf 8781505959233624260750) (lf 1008923977362178134) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128107668971721) (lf 8855446060660679245876) (lf 128107668971721) (lf 128107668971721)) (node (lf 7584161893) (lf 7231952413996934955016) (lf 7584161893) (lf 7584161893))) (node (node (lf 1220629) (lf 3342691) (lf 9003074085033454960744) (lf 1220629)) (node (lf 101717107957927) (lf 963869282075574288) (lf 101717107957927) (lf 101717107957927)) (node (lf 12396716473473078755400) (lf 1130485978969063432) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 110621361578709332567834670) (lf 7969876222341210996748) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 6510092317) (lf 112161125400592) (lf 6510092317) (lf 6510092317)) (node (lf 2056363) (lf 7895990175650529263644) (lf 2056363) (lf 2056363)) (node (lf 1777753) (lf 1130512369127571492) (lf 1777753) (lf 1777753)) (node (lf 16443547829) (lf 7674584207470803320854) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1089541) (lf 141304224686273) (lf 1153035864956862502) (lf 1089541)) (node (lf 8560118005452542083208) (lf 963877534721294388) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14430052551) (lf 7084360466799689891884) (lf 14430052551) (lf 14430052551)) (node (lf 1597603) (lf 7231754255613330292744) (lf 1597603) (lf 1597603))) (node (node (lf 1155085) (lf 3391803) (lf 1153051260133146692) (lf 1155085)) (node (lf 131954281644200) (lf 783712100156669968) (lf 131954281644200) (lf 131954281644200)) (node (lf 59928820162629) (lf 8855446061760190873654) (lf 59928820162629) (lf 59928820162629)) (node (lf 1925227) (lf 1153029265873731592) (lf 1925227) (lf 1925227))) (node (node (lf 12282159239) (lf 3441009) (lf 12282159239) (lf 12282159239)) (node (lf 9076626847213796245654) (lf 1008911876090232848) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1761491) (lf 1130484879725854732) (lf 1761491) (lf 1761491)) (node (lf 62129856946281) (lf 7305793436785970806798) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 88255274414891845003001860) (lf 139651063988240) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 16980123837) (lf 7379562406379015110684) (lf 16980123837) (lf 16980123837)) (node (lf 761931) (lf 1130534359494672422) (lf 761931) (lf 761931)) (node (lf 140204310323415) (lf 8560181045397803286550) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 11074117765) (lf 3482023) (lf 7674737348549831868472) (lf 11074117765)) (node (lf 11611234469) (lf 963875879145463872) (lf 11611234469) (lf 11611234469)) (node (lf 57730333745223) (lf 9371864818334892130348) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638241445) (lf 7674512142180183867400) (lf 15638241445) (lf 15638241445))) (node (node (lf 918820095354028164) (lf 3211591) (lf 8707908146763358076998) (lf 918820095354028164)) (node (lf 64324987297813) (lf 900812289282998288) (lf 64324987297813) (lf 64324987297813)) (node (lf 121509793800333) (lf 9298122889031309770816) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727060930637) (lf 8707836055084459556872) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 466965) (lf 3375485) (lf 466965) (lf 466965)) (node (lf 3825639465) (lf 1080981565829988368) (lf 3825639465) (lf 3825639465)) (node (lf 14832672917) (lf 1130511268139532302) (lf 14832672917) (lf 14832672917)) (node (lf 17248952559) (lf 7674584206371291693076) (lf 17248952559) (lf 17248952559))) (node (node (lf 30239724216359) (lf 1008892084880957468) (lf 30239724216359) (lf 30239724216359)) (node (lf 1581247) (lf 8265105201110486532124) (lf 1581247) (lf 1581247)) (node (lf 6510321693) (lf 1130517868833275972) (lf 6510321693) (lf 6510321693)) (node (lf 7852597337) (lf 7231871364596804927524) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 4765048839) (lf 3440925) (lf 1153049060304551992) (lf 4765048839)) (node (lf 25841409253391) (lf 1008916280780783688) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912455614661) (lf 8855446057362144362542) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986798663) (lf 6125057697579801018376) (lf 7986798663) (lf 7986798663))) (node (node (lf 1140973581) (lf 3424599) (lf 8781713142954398154832) (lf 1140973581)) (node (lf 9002839869819446395028) (lf 1135001672419213328) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16040648847) (lf 9298167931624653324364) (lf 16040648847) (lf 16040648847)) (node (lf 139104396091565) (lf 8707529812508821061644) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 103364630315148) (lf 107212852920336) (lf 103364630315148) (lf 103364630315148)) (node (lf 516157) (lf 9371702679952213475356) (lf 516157) (lf 516157)) (node (lf 103367511432038939215052822) (lf 1130537656821645332) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16443662515) (lf 8560181044298291658772) (lf 16443662515) (lf 16443662515))) (node (node (lf 8486322021408760414342) (lf 1008898686447255592) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 17248559289) (lf 7379508369780556333096) (lf 17248559289) (lf 17248559289)) (node (lf 8523604055) (lf 1130522267685158992) (lf 8523604055) (lf 8523604055)) (node (lf 2072701) (lf 7674737337554715590692) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1204357) (lf 1153061709118619886) (lf 9002839861568947552294) (lf 1204357)) (node (lf 128105521160359) (lf 1135014320024813612) (lf 128105521160359) (lf 128105521160359)) (node (lf 15369609413) (lf 9371846801737359360040) (lf 15369609413) (lf 15369609413)) (node (lf 1990885) (lf 1130538762238869612) (lf 1990885) (lf 1990885))) (node (node (lf 109960357789828) (lf 3440943) (lf 9076734940747651481668) (lf 109960357789828)) (node (lf 12953444521) (lf 1080987068958376032) (lf 12953444521) (lf 12953444521)) (node (lf 8560262142083443769540) (lf 7379562420672666271798) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7047028777) (lf 8560117987306438590472) (lf 7047028777) (lf 7047028777))) (node (node (lf 12147925139) (lf 3309929) (lf 9076870070726705397868) (lf 12147925139)) (node (lf 105015777091735) (lf 1144013269854748688) (lf 105015777091735) (lf 105015777091735)) (node (lf 14027432137) (lf 1130511267736879112) (lf 14027432137) (lf 14027432137)) (node (lf 16175194347) (lf 8707800028486463782924) (lf 16175194347) (lf 16175194347))) (node (node (lf 6510092305) (lf 117653516083216) (lf 6510092305) (lf 6510092305)) (node (lf 4362575917) (lf 9371729701549977747484) (lf 4362575917) (lf 4362575917)) (node (lf 5973401673) (lf 1130533259848810532) (lf 5973401673) (lf 5973401673)) (node (lf 7986896983) (lf 7969822184643240591382) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 4630585349) (lf 1157564759124345024) (lf 8707908129171172032550) (lf 4630585349)) (node (lf 7181033515) (lf 1144013269854871604) (lf 7181033515) (lf 7181033515)) (node (lf 15503909063) (lf 9297969755648862617644) (lf 15503909063) (lf 15503909063)) (node (lf 7852597349) (lf 8559919828922833928200) (lf 7852597349) (lf 7852597349))) (node (node (lf 42334217805837) (lf 3375425) (lf 7969930297422576746566) (lf 42334217805837)) (node (lf 12282405043) (lf 900805692213133328) (lf 12282405043) (lf 12282405043)) (node (lf 100344827939109294114947140) (lf 7896107289032050409536) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040960235) (lf 8707754990291166740488) (lf 16040960235) (lf 16040960235))) (node (node (lf 963870385950048390) (lf 3178869) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35737953558581) (lf 918844280247222288) (lf 35737953558581) (lf 35737953558581)) (node (lf 14564352197) (lf 1130512367516958732) (lf 14564352197) (lf 14564352197)) (node (lf 13577312605488510992464) (lf 8560181040999756775438) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 99517145063557) (lf 783712101566103580) (lf 99517145063557) (lf 99517145063557)) (node (lf 12684992669) (lf 8855301932278463594524) (lf 12684992669) (lf 12684992669)) (node (lf 778267) (lf 1130511270958104632) (lf 778267) (lf 778267)) (node (lf 1144050111280365782) (lf 8707800033984021921814) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 13221798021) (lf 3211529) (lf 1153030368606601272) (lf 13221798021)) (node (lf 130303739125901) (lf 1080969474624847936) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729796874309) (lf 9372026947921477763116) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547845) (lf 9076464691784659927048) (lf 16443547845) (lf 16443547845))) (node (node (lf 1171471) (lf 3457353) (lf 9003074066341757288518) (lf 1171471)) (node (lf 101716973740197) (lf 1080956277062172688) (lf 101716973740197) (lf 101716973740197)) (node (lf 8707854109071898132620) (lf 9371954901322555981888) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 110016824881924623630630988) (lf 1153040260990173192) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 5973155861) (lf 3473789) (lf 5973155861) (lf 5973155861)) (node (lf 4362543145) (lf 1135030259721961488) (lf 4362543145) (lf 4362543145)) (node (lf 1098999269854691476) (lf 1130533258372415502) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16175177961) (lf 8560117993903508357140) (lf 16175177961) (lf 16175177961))) (node (node (lf 88859811120685952419553314) (lf 1134996726765027356) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 17114325175) (lf 8855446047466539712540) (lf 17114325175) (lf 17114325175)) (node (lf 1843421) (lf 1130534361507938372) (lf 1843421) (lf 1843421)) (node (lf 1693418338862825560) (lf 8560036937906308562980) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 13355786375) (lf 3309861) (lf 9076870042139403075640) (lf 13355786375)) (node (lf 11142328850567594852390) (lf 1135017070347386952) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 119311039013063) (lf 8264961099116549947444) (lf 119311039013063) (lf 119311039013063)) (node (lf 16577798375) (lf 8560027915313891016712) (lf 16577798375) (lf 16577798375))) (node (node (lf 5435957263) (lf 3440987) (lf 9076897076931306881104) (lf 5435957263)) (node (lf 31339772796967) (lf 864786790262095888) (lf 31339772796967) (lf 31339772796967)) (node (lf 130855843971214) (lf 8855446079352376918102) (lf 130855843971214) (lf 130855843971214)) (node (lf 130307497500845) (lf 9002749775282748817420) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 990895282651824268) (lf 95668450738192) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 516139) (lf 7084324429206577840156) (lf 516139) (lf 516139)) (node (lf 119311441748119) (lf 1130504671606538262) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007157) (lf 8560226080294565445652) (lf 2007157) (lf 2007157))) (node (node (lf 22542605918217) (lf 1135014319756378152) (lf 22542605918217) (lf 22542605918217)) (node (lf 614467) (lf 7379517376979811090472) (lf 614467) (lf 614467)) (node (lf 12986944728738600517712) (lf 1130537660848177232) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14020088513050138345532) (lf 8707800041680603316260) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 1204359) (lf 1148555360443678910) (lf 8560172046994641551398) (lf 1204359)) (node (lf 15637749925) (lf 918829992434565166) (lf 15637749925) (lf 15637749925)) (node (lf 8412634141899923931268) (lf 9298077839840896450600) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990887) (lf 140753461166107) (lf 1990887) (lf 1990887))) (node (node (lf 109962438189188) (lf 3424565) (lf 8781623064364780814404) (lf 109962438189188)) (node (lf 16174653609) (lf 1135039058432458864) (lf 16174653609) (lf 16174653609)) (node (lf 8560262142083443753096) (lf 9298023804341949300790) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108474212521) (lf 1153022668803866632) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 12147925125) (lf 3244397) (lf 1153056760375722092) (lf 12147925125)) (node (lf 135802102669463) (lf 963870381587218448) (lf 135802102669463) (lf 135802102669463)) (node (lf 16174948553) (lf 1130531058946473992) (lf 16174948553) (lf 16174948553)) (node (lf 140203907735727) (lf 8707836057283482812428) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1351843) (lf 131952334995472) (lf 1351843) (lf 1351843)) (node (lf 4094074909) (lf 8264952078723155656732) (lf 4094074909) (lf 4094074909)) (node (lf 729161) (lf 140754334023716) (lf 729161) (lf 729161)) (node (lf 7986798679) (lf 7305793441184017317910) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 2483200005) (lf 1157563658807279808) (lf 1153056755678101542) (lf 2483200005)) (node (lf 11745452171) (lf 1008913531129298998) (lf 11745452171) (lf 11745452171)) (node (lf 1646665) (lf 7896071249239915102252) (lf 1646665) (lf 1646665)) (node (lf 7315693637) (lf 9076437670186895654920) (lf 7315693637) (lf 7315693637))) (node (node (lf 95118293049483) (lf 3547567) (lf 9002947965552190685254) (lf 95118293049483)) (node (lf 16308953267) (lf 1080949679992307728) (lf 16308953267) (lf 16308953267)) (node (lf 114912724082885) (lf 9371846814931498893376) (lf 114912724082885) (lf 114912724082885)) (node (lf 15772246187) (lf 7969930263337716285448) (lf 15772246187) (lf 15772246187))) (node (node (lf 5972877333) (lf 3408249) (lf 5972877333) (lf 5972877333)) (node (lf 4362543159) (lf 1135017065582231568) (lf 4362543159) (lf 4362543159)) (node (lf 14161584277) (lf 1062926486128656396) (lf 14161584277) (lf 14161584277)) (node (lf 1657386792527921232) (lf 8560262105793049591822) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 125906229502117) (lf 864776894858919964) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592311) (lf 8265042150715703230492) (lf 4362592311) (lf 4362592311)) (node (lf 2056413) (lf 1130531062167699512) (lf 2056413) (lf 2056413)) (node (lf 1144050110474928310) (lf 9076770944255903072278) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 1543577607) (lf 3195149) (lf 9002947957855609290808) (lf 1543577607)) (node (lf 12684992653) (lf 1144019869408149568) (lf 12684992653) (lf 12684992653)) (node (lf 57729259970569) (lf 8264961095818015064110) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 7231799291609604079624) (lf 1892455) (lf 1892455))) (node (node (lf 11745222795) (lf 3457357) (lf 1153056757825585222) (lf 11745222795)) (node (lf 101716973625493) (lf 810742494416699408) (lf 101716973625493) (lf 101716973625493)) (node (lf 16040730827) (lf 8265105225299742343240) (lf 16040730827) (lf 16040730827)) (node (lf 132507057873069) (lf 1153049057083326472) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5973155849) (lf 3383707) (lf 5973155849) (lf 5973155849)) (node (lf 101717107974313) (lf 1144052852273938448) (lf 101717107974313) (lf 101717107974313)) (node (lf 1761367) (lf 1130494775867523092) (lf 1761367) (lf 1761367)) (node (lf 141303419314385) (lf 1153022669609173012) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 100617059377319) (lf 783718705078321192) (lf 100617059377319) (lf 100617059377319)) (node (lf 1581121) (lf 9372026939125384740892) (lf 1581121) (lf 1581121)) (node (lf 1810637) (lf 1130517868967493702) (lf 1810637) (lf 1810637)) (node (lf 2056315) (lf 7969822192339821985828) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11208417415) (lf 3227943) (lf 7674737355146901635140) (lf 11208417415)) (node (lf 11745452199) (lf 1008918479804039244) (lf 11745452199) (lf 11745452199)) (node (lf 119310502125705) (lf 8265006135112823734324) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040911047) (lf 1153011673687425032) (lf 16040911047) (lf 16040911047))) (node (node (lf 5435957257) (lf 3440993) (lf 1153049062452035672) (lf 5435957257)) (node (lf 65424633258023) (lf 1008901980485435408) (lf 65424633258023) (lf 65424633258023)) (node (lf 62127843418185) (lf 9372026976508780085344) (lf 62127843418185) (lf 62127843418185)) (node (lf 8855504637150434525356) (lf 1153012773467504652) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1556630) (lf 100066497314832) (lf 1556630) (lf 1556630)) (node (lf 1548467) (lf 8264916049926136627228) (lf 1548467) (lf 1548467)) (node (lf 135804116164807) (lf 1130522263792844822) (lf 135804116164807) (lf 135804116164807)) (node (lf 7852564533) (lf 8707836061681529323540) (lf 7852564533) (lf 7852564533))) (node (node (lf 57727112241161) (lf 810742501865848876) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663171) (lf 9371765736944066543656) (lf 1663171) (lf 1663171)) (node (lf 141302345441489) (lf 1130533263338471512) (lf 141302345441489) (lf 141302345441489)) (node (lf 9445872513900345131228) (lf 1153035864822644772) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 1335435) (lf 141304358904033) (lf 1153030367398641702) (lf 1335435)) (node (lf 12416524425) (lf 864790095440904244) (lf 12416524425) (lf 12416524425)) (node (lf 12027664485213765386246) (lf 9298167911833444024360) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1925315) (lf 140753998102555) (lf 1925315) (lf 1925315))) (node (node (lf 13624254603) (lf 3473719) (lf 8707908145663846449220) (lf 13624254603)) (node (lf 1080969475363537064) (lf 1144052854756982908) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 13758980235) (lf 9298059833138968330294) (lf 13758980235) (lf 13758980235)) (node (lf 8855486620552901755048) (lf 8560172030501967134728) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5838921751) (lf 3285391) (lf 5838921751) (lf 5838921751)) (node (lf 135801968320663) (lf 1144014369366392848) (lf 135801968320663) (lf 135801968320663)) (node (lf 132506252353741) (lf 1130538755527983112) (lf 132506252353741) (lf 132506252353741)) (node (lf 16040911023) (lf 1153003977508569102) (lf 16040911023) (lf 16040911023))) (node (node (lf 1351717) (lf 138546787147792) (lf 1351717) (lf 1351717)) (node (lf 8389107741) (lf 7379517370382741323804) (lf 8389107741) (lf 8389107741)) (node (lf 15101272265) (lf 1130517866820010022) (lf 15101272265) (lf 15101272265)) (node (lf 69826975031351) (lf 8707745990788493377558) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 10000343173) (lf 3293443) (lf 8560172056890246201400) (lf 10000343173)) (node (lf 11068316684945203691532) (lf 900827140743299136) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 40136939708425) (lf 9298059827641410191404) (lf 40136939708425) (lf 40136939708425)) (node (lf 6778560549) (lf 6124985639985762959368) (lf 6778560549) (lf 6778560549))) (node (node (lf 112710479093893) (lf 3260741) (lf 8707836089169320017990) (lf 112710479093893)) (node (lf 64324987412517) (lf 783718697226534928) (lf 64324987412517) (lf 64324987412517)) (node (lf 130306155323589) (lf 9298077853035035983936) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129722712141) (lf 9002947931467330224136) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 3825393673) (lf 3506553) (lf 3825393673) (lf 3825393673)) (node (lf 466999) (lf 1080976068271767568) (lf 466999) (lf 466999)) (node (lf 16443449541) (lf 1130538755796418572) (lf 16443449541) (lf 16443449541)) (node (lf 141303419363561) (lf 7674521155976508391444) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 8412490009117514285188) (lf 918823944650850332) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8523341879) (lf 7896125283639350624284) (lf 8523341879) (lf 8523341879)) (node (lf 137453719142602) (lf 1107986671322202139) (lf 137453719142602) (lf 137453719142602)) (node (lf 7986913337) (lf 1153049058022850582) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 2617368583) (lf 3244303) (lf 8707836081472738623544) (lf 2617368583)) (node (lf 130304812884133) (lf 918844288233209928) (lf 130304812884133) (lf 130304812884133)) (node (lf 57730333745161) (lf 9298023799943902789678) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047274535) (lf 8559964864919107715080) (lf 7047274535) (lf 7047274535))) (node (node (lf 1171591) (lf 3244369) (lf 1153040265822011472) (lf 1171591)) (node (lf 134702322458773) (lf 918828887084204048) (lf 134702322458773) (lf 134702322458773)) (node (lf 16040730767) (lf 9372026963314640552008) (lf 16040730767) (lf 16040730767)) (node (lf 139104396091621) (lf 1153051256106614792) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1946329101) (lf 3506559) (lf 1946329101) (lf 1946329101)) (node (lf 105565532897460) (lf 7527028272577902870556) (lf 105565532897460) (lf 105565532897460)) (node (lf 65426780905495) (lf 1130517865612050452) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445818464107210014928) (lf 8560172037099036901396) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 100617059360903) (lf 918826688060915747) (lf 100617059360903) (lf 100617059360903)) (node (lf 141300197744825) (lf 7379481348182792060968) (lf 141300197744825) (lf 141300197744825)) (node (lf 14832738461) (lf 1130534361642156102) (lf 14832738461) (lf 14832738461)) (node (lf 2072827) (lf 1153022670682914852) (lf 2072827) (lf 2072827)))) (node (node (node (lf 2751537157) (lf 3522857) (lf 9002902928456405270596) (lf 2751537157)) (node (lf 16040452263) (lf 1135019267223158860) (lf 16040452263) (lf 16040452263)) (node (lf 114912455598217) (lf 8265042163909842763828) (lf 114912455598217) (lf 114912455598217)) (node (lf 15503777959) (lf 7969741112153366380552) (lf 15503777959) (lf 15503777959))) (node (node (lf 14161191059) (lf 3162467) (lf 1153052360986968152) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 819754091852234768) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 62127843418129) (lf 138004682096667) (lf 62127843418129) (lf 62127843418129)) (node (lf 1957999) (lf 8707691942095406694412) (lf 1957999) (lf 1957999))) (node (node (lf 532509) (lf 107215269134352) (lf 532509) (lf 532509)) (node (lf 1564843) (lf 6641611578635998052380) (lf 1564843) (lf 1564843)) (node (lf 972895731106496662) (lf 1130538756467507222) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16443662517) (lf 1153049057888632852) (lf 16443662517) (lf 16443662517))) (node (node (lf 57728185999369) (lf 900827139401121836) (lf 57728185999369) (lf 57728185999369)) (node (lf 11953832472922519257092) (lf 8855301938875533361192) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 140752589652176) (lf 140754334449752) (lf 140752589652176) (lf 140752589652176)) (node (lf 9335178535360133824700) (lf 8707908128071660404772) (lf 9335178535360133824700) (lf 9335178535360133824700)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 14093884496544902398014) (lf 7969822193439333613606) (lf 77978150488493595035746308)) (node (lf 11342766217) (lf 1080958476085649452) (lf 11342766217) (lf 11342766217)) (node (lf 125907840344261) (lf 8265042157312772997160) (lf 125907840344261) (lf 125907840344261)) (node (lf 106994141370981130044981282) (lf 140754334580840) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110512261111943) (lf 3506477) (lf 8707800059272789360708) (lf 110512261111943)) (node (lf 11745468585) (lf 1080981565829988419) (lf 11745468585) (lf 11745468585)) (node (lf 119311039013001) (lf 9298167918430513791028) (lf 119311039013001) (lf 119311039013001)) (node (lf 7047258185) (lf 7305739390291907379208) (lf 7047258185) (lf 7047258185))) (node (node (lf 3557007381) (lf 3178857) (lf 9076861061328427384936) (lf 3557007381)) (node (lf 101717107957911) (lf 1008905279020367888) (lf 101717107957911) (lf 101717107957911)) (node (lf 12396644407632368042000) (lf 1130493675550572552) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 13503521126143666995246) (lf 8560172032700990390284) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 532497) (lf 112155286855696) (lf 532497) (lf 532497)) (node (lf 1126004373065187498) (lf 8264925057125391384604) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 6510288983) (lf 1130517866685792292) (lf 6510288983) (lf 6510288983)) (node (lf 1135041812513980596) (lf 7305658333195195957270) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 872488965) (lf 141304224555201) (lf 8560262118987189125158) (lf 872488965)) (node (lf 1400875) (lf 1008913530995081268) (lf 1400875) (lf 1400875)) (node (lf 15503794375) (lf 7527082324569524437036) (lf 15503794375) (lf 15503794375)) (node (lf 8929278100447367282850) (lf 7305541231908302716936) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 24740957921293) (lf 3473723) (lf 1153052359644790852) (lf 24740957921293)) (node (lf 1466419) (lf 810733698323546128) (lf 1466419) (lf 1466419)) (node (lf 44535388872717) (lf 9298167919530025418806) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976939) (lf 7674737322161552801800) (lf 7449976939) (lf 7449976939))) (node (node (lf 14429642887) (lf 3457393) (lf 14429642887) (lf 14429642887)) (node (lf 9076653869361651826838) (lf 1080969471201902608) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990867) (lf 1130494775330652172) (lf 1990867) (lf 1990867)) (node (lf 62129856946257) (lf 7969876223440722624526) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 88255274414894044026257412) (lf 756694358065217564) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12685058221) (lf 7527136358968959959068) (lf 12685058221) (lf 12685058221)) (node (lf 761883) (lf 1130537658029604902) (lf 761883) (lf 761883)) (node (lf 140204310323383) (lf 9076689879462610255894) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 13221601413) (lf 3514795) (lf 7969885253729721565240) (lf 13221601413)) (node (lf 11611234445) (lf 1008911880586788928) (lf 11611234445) (lf 11611234445)) (node (lf 48933166964745) (lf 8855446056262632734764) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443613413) (lf 7969660047360073564168) (lf 16443613413) (lf 16443613413))) (node (node (lf 918828891447050372) (lf 3227975) (lf 9003056051943247773766) (lf 918828891447050372)) (node (lf 93089501971846011145191444) (lf 918826688060915728) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 130305886822541) (lf 9371909865326282195008) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727060930605) (lf 8781623031379431981064) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 729109) (lf 3391869) (lf 729109) (lf 729109)) (node (lf 3825639465) (lf 1135024762163740688) (lf 3825639465) (lf 3825639465)) (node (lf 16443285653) (lf 1130512367651176462) (lf 16443285653) (lf 16443285653)) (node (lf 16175194321) (lf 1153012774004375572) (lf 16175194321) (lf 16175194321))) (node (node (lf 30239724199943) (lf 1008913529384468508) (lf 30239724199943) (lf 30239724199943)) (node (lf 17114341567) (lf 8855401011470265925660) (lf 17114341567) (lf 17114341567)) (node (lf 8389369933) (lf 1130522266879852612) (lf 8389369933) (lf 8389369933)) (node (lf 7852597305) (lf 7305658340891777351716) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 9597689991) (lf 3490077) (lf 9003074058645175894072) (lf 9597689991)) (node (lf 61026049810471) (lf 1080973869248479299) (lf 61026049810471) (lf 61026049810471)) (node (lf 119310502125765) (lf 9298167915131978907694) (lf 119310502125765) (lf 119310502125765)) (node (lf 7986798631) (lf 6789140484234552836104) (lf 7986798631) (lf 7986798631))) (node (node (lf 44531361898509) (lf 3473751) (lf 9003074071839315427408) (lf 44531361898509)) (node (lf 9002857884217955877012) (lf 1144008871808172048) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 130855844004038) (lf 9371954907919625748556) (lf 130855844004038) (lf 130855844004038)) (node (lf 132507057627309) (lf 6125057699778824273932) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 120956816359564) (lf 92361661374480) (lf 120956816359564) (lf 120956816359564)) (node (lf 499763) (lf 6420241642551826022428) (lf 499763) (lf 499763)) (node (lf 103367511432038389123694614) (lf 1130538756333289492) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577880275) (lf 8707754996888236507156) (lf 16577880275) (lf 16577880275))) (node (node (lf 8486322024707295297670) (lf 1008913530189774888) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1153027620231151800) (lf 7896017203845363302440) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1843297) (lf 1130531063778312272) (lf 1843297) (lf 1843297)) (node (lf 14020088513050675347548) (lf 8560181053094384680996) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 1335429) (lf 9445881521099734106302) (lf 9076626837863919976486) (lf 1335429)) (node (lf 128104447402121) (lf 864786796906020910) (lf 128104447402121) (lf 128104447402121)) (node (lf 13758931077) (lf 7896125290236420390952) (lf 13758931077) (lf 13758931077)) (node (lf 1876163) (lf 140754334613612) (lf 1876163) (lf 1876163))) (node (node (lf 900812293645844612) (lf 3457327) (lf 1153035866970128452) (lf 900812293645844612)) (node (lf 16174669993) (lf 1135030262339436640) (lf 16174669993) (lf 16174669993)) (node (lf 8560226109437932765320) (lf 7527136373262611120182) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807456308923179341512744) (lf 8707691939896383438856) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 99516339626117) (lf 3342697) (lf 1153052362329145452) (lf 99516339626117)) (node (lf 135802505339063) (lf 864791188308672528) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101206733) (lf 1130512367248523272) (lf 15101206733) (lf 15101206733)) (node (lf 140203907735783) (lf 8781587004781436207116) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 303139) (lf 123156241842192) (lf 303139) (lf 303139)) (node (lf 4362575901) (lf 7084360458003596869660) (lf 4362575901) (lf 4362575901)) (node (lf 729175) (lf 1130534359360454692) (lf 729175) (lf 729175)) (node (lf 7986896951) (lf 8560117995003019984918) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 1409392645) (lf 1157564759124213952) (lf 1153049059096592422) (lf 1409392645)) (node (lf 11745468587) (lf 1144021519816441908) (lf 11745468587) (lf 11745468587)) (node (lf 14430036103) (lf 8264961094718503436332) (lf 14430036103) (lf 14430036103)) (node (lf 7047258181) (lf 8707493781512778776584) (lf 7047258181) (lf 7047258181))) (node (node (lf 80999653353768227677749252) (lf 3408193) (lf 8560226107782356140102) (lf 80999653353768227677749252)) (node (lf 12148170899) (lf 918820090991050768) (lf 12148170899) (lf 12148170899)) (node (lf 100344827885064449117683724) (lf 8265042170506912530496) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726091) (lf 9002902895471056437256) (lf 15906726091) (lf 15906726091))) (node (node (lf 188437) (lf 3277173) (lf 188437) (lf 188437)) (node (lf 31339772813353) (lf 963880277192015888) (lf 31339772813353) (lf 31339772813353)) (node (lf 16443449555) (lf 1130517865075179532) (lf 16443449555) (lf 16443449555)) (node (lf 1657386792662171752) (lf 8707800029585975410702) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 125906229469349) (lf 810737553593761820) (lf 125906229469349) (lf 125906229469349)) (node (lf 16980091053) (lf 9298023790048298139676) (lf 16980091053) (lf 16980091053)) (node (lf 104576584825608356753915930) (lf 1130512370469748792) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1144050111280365750) (lf 9076734915458884042774) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 7231862348606289805445) (lf 3227913) (lf 7969930289725995352120) (lf 7231862348606289805445)) (node (lf 12684992677) (lf 1080969471201927232) (lf 12684992677) (lf 12684992677)) (node (lf 44535120437257) (lf 9372080991117006307372) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547813) (lf 1153002877594271752) (lf 16443547813) (lf 16443547813))) (node (node (lf 9961448974183116652550) (lf 3490121) (lf 9076861042636729712710) (lf 9961448974183116652550)) (node (lf 99517816152213) (lf 1134999473395925008) (lf 99517816152213) (lf 99517816152213)) (node (lf 8707854107422429315212) (lf 9372081002112122585152) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110016382146554406048989228) (lf 8707908112678497615880) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 466953) (lf 3506557) (lf 466953) (lf 466953)) (node (lf 532537) (lf 1144037459110920208) (lf 532537) (lf 532537)) (node (lf 1098997070428668052) (lf 1130534357884059662) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 141303419347153) (lf 8707691946493453205524) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 88859811084653856798556166) (lf 1134992876326379548) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1564847) (lf 9298167905236374257692) (lf 1564847) (lf 1564847)) (node (lf 15101305037) (lf 1130537660042870852) (lf 15101305037) (lf 15101305037)) (node (lf 1693418338862694456) (lf 8707610890496253411364) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 10134610055) (lf 3326245) (lf 1153052358839484472) (lf 10134610055)) (node (lf 11142328842320922066958) (lf 1144024264971190339) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 128107132035271) (lf 7379562419573154644020) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257863) (lf 8707601867903835865096) (lf 15638257863) (lf 15638257863))) (node (node (lf 1140957193) (lf 3318163) (lf 8707908156658962727000) (lf 1140957193)) (node (lf 31339772698647) (lf 900815587817930768) (lf 31339772698647) (lf 31339772698647)) (node (lf 130855441318030) (lf 9298167937122211463254) (lf 130855441318030) (lf 130855441318030)) (node (lf 139104127393965) (lf 9076536751577721241612) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12819030159) (lf 95662008287248) (lf 12819030159) (lf 12819030159)) (node (lf 417835) (lf 7379472334386467536924) (lf 417835) (lf 417835)) (node (lf 135804250415303) (lf 1130511268676403222) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389566579) (lf 8707800032884510294036) (lf 8389566579) (lf 8389566579))) (node (node (lf 57727112241189) (lf 1144006675268616232) (lf 57727112241189) (lf 57727112241189)) (node (lf 680003) (lf 7527091329569755938856) (lf 680003) (lf 680003)) (node (lf 123709890961617) (lf 1130538760359821392) (lf 123709890961617) (lf 123709890961617)) (node (lf 114852565098911132447113276) (lf 8781587017975575740452) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1335431) (lf 141304359002353) (lf 1153029267886997542) (lf 1335431)) (node (lf 101716168319113) (lf 1008901984982138926) (lf 101716168319113) (lf 101716168319113)) (node (lf 1630279) (lf 9371864816135868874792) (lf 1630279) (lf 1630279)) (node (lf 1892547) (lf 140754334629998) (lf 1892547) (lf 1892547))) (node (node (lf 1006739467) (lf 3359031) (lf 9002983993249698086980) (lf 1006739467)) (node (lf 16174817453) (lf 1135039055815114819) (lf 16174817453) (lf 16174817453)) (node (lf 7181279307) (lf 9371810780636921724982) (lf 7181279307) (lf 7181279307)) (node (lf 132506789159081) (lf 7305793433487435923464) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 810733704834072708) (lf 3309933) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 100617327796375) (lf 1008906378532012048) (lf 100617327796375) (lf 100617327796375)) (node (lf 16175079633) (lf 1130533257969762312) (lf 16175079633) (lf 16175079633)) (node (lf 16175194287) (lf 9076861010750892507148) (lf 16175194287) (lf 16175194287))) (node (node (lf 1368227) (lf 131948912074768) (lf 1368227) (lf 1368227)) (node (lf 8389107765) (lf 8855247889082935050268) (lf 8389107765) (lf 8389107765)) (node (lf 15101272279) (lf 1130504672680280102) (lf 15101272279) (lf 15101272279)) (node (lf 7986667575) (lf 7674728322658879438870) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 4630683653) (lf 3187075) (lf 7305793459875714990136) (lf 4630683653)) (node (lf 8633859947400709554314) (lf 1135007172595253302) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120453701) (lf 8265006130714777223212) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315693605) (lf 1152999579059339272) (lf 7315693605) (lf 7315693605))) (node (node (lf 112710479093899) (lf 3178821) (lf 9076734941847163109446) (lf 112710479093899)) (node (lf 8929043885775664726162) (lf 1134992876326060048) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130305886871749) (lf 7896125303430559924288) (lf 130305886871749) (lf 130305886871749)) (node (lf 9224444023324234301610) (lf 8560226073697495678984) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 188425) (lf 3424633) (lf 188425) (lf 188425)) (node (lf 4362543159) (lf 1144024264971190288) (lf 4362543159) (lf 4362543159)) (node (lf 16443400341) (lf 1130533258238197772) (lf 16443400341) (lf 16443400341)) (node (lf 132507192107241) (lf 8707908115977032499214) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 125906229436549) (lf 878307490923020316) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362592303) (lf 8855337961075482624028) (lf 4362592303) (lf 4362592303)) (node (lf 1728715) (lf 1130533261190987832) (lf 1728715) (lf 1728715)) (node (lf 9372058511608756486326) (lf 1153040261929697302) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 2617319431) (lf 3244301) (lf 9076734934150581715000) (lf 2617319431)) (node (lf 15906349229) (lf 1144019866924638272) (lf 15906349229) (lf 15906349229)) (node (lf 57730333810761) (lf 7379562416274619760686) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449944167) (lf 7305586267904576503816) (lf 7449944167) (lf 7449944167))) (node (node (lf 1171595) (lf 3490125) (lf 8560262142076933308496) (lf 1171595)) (node (lf 134702591025317) (lf 819749693805658128) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027415695) (lf 9298167929425630068808) (lf 14027415695) (lf 14027415695)) (node (lf 139104127639757) (lf 8781713103371979554824) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10330573028832359645192) (lf 3408255) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 106115288719529) (lf 6641584557038233780252) (lf 106115288719529) (lf 106115288719529)) (node (lf 65426915254343) (lf 1130504671472320532) (lf 65426915254343) (lf 65426915254343)) (node (lf 17248952553) (lf 7305793440084505690132) (lf 17248952553) (lf 17248952553))) (node (node (lf 100616656707719) (lf 864783498371137576) (lf 100616656707719) (lf 100616656707719)) (node (lf 4362592313) (lf 6641602578033813061672) (lf 4362592313) (lf 4362592313)) (node (lf 2072797) (lf 1130522267014070342) (lf 2072797) (lf 2072797)) (node (lf 1024123) (lf 8560118002699601379364) (lf 1024123) (lf 1024123)))) (node (node (node (lf 13355901063) (lf 3260711) (lf 7969885260326791331908) (lf 13355901063)) (node (lf 11745452175) (lf 1080976071694614604) (lf 11745452175) (lf 11745452175)) (node (lf 128106595147913) (lf 8855301945472603127860) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911015) (lf 6789149491433807593480) (lf 16040911015) (lf 16040911015))) (node (node (lf 1543675923) (lf 3473761) (lf 9003074076237361938520) (lf 1543675923)) (node (lf 65425170161703) (lf 1080959575597105168) (lf 65425170161703) (lf 65425170161703)) (node (lf 44535388905489) (lf 9372081019704308629600) (lf 44535388905489) (lf 44535388905489)) (node (lf 9298240007368015970476) (lf 7231952416195958210572) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1556622) (lf 100060054863888) (lf 1556622) (lf 1556622)) (node (lf 1548459) (lf 8855211860285916020764) (lf 1548459) (lf 1548459)) (node (lf 118211661586583) (lf 1130531059885998102) (lf 118211661586583) (lf 118211661586583)) (node (lf 13724936101522781798452) (lf 1153040261795479572) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 31338833158153) (lf 864785697394393132) (lf 31338833158153) (lf 31338833158153)) (node (lf 1728707) (lf 7379562412976084877352) (lf 1728707) (lf 1728707)) (node (lf 1153045214430691536) (lf 1130534362850115672) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 9445872513900345131196) (lf 8560262117887677497380) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 1597579) (lf 141304358904001) (lf 8707800042780114944038) (lf 1597579)) (node (lf 15637881001) (lf 864790088998453300) (lf 15637881001) (lf 15637881001)) (node (lf 12027736542807803314182) (lf 9371954888128416448552) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1925283) (lf 140754334695542) (lf 1925283) (lf 1925283))) (node (node (lf 11476787339) (lf 3506487) (lf 9076843027138708570180) (lf 11476787339)) (node (lf 131953073684648) (lf 1144052852273938499) (lf 131953073684648) (lf 131953073684648)) (node (lf 1925323) (lf 9371846809433940754486) (lf 1925323) (lf 1925323)) (node (lf 1049465172316979368) (lf 8707745983091911983112) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12282159251) (lf 3342703) (lf 12282159251) (lf 12282159251)) (node (lf 7010591510958326464662) (lf 900825483422728208) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 132506252353737) (lf 140746615382024) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114718383) (lf 6789140487533087719438) (lf 17114718383) (lf 17114718383))) (node (node (lf 29140078370853) (lf 138551552344080) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953559221) (lf 7896026204447548293148) (lf 12953559221) (lf 12953559221)) (node (lf 123159866687688) (lf 1130522264866586662) (lf 123159866687688) (lf 123159866687688)) (node (lf 140204310421719) (lf 1153029266813255702) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 11074084997) (lf 3326211) (lf 8707746009480191049784) (lf 11074084997)) (node (lf 11068532865973856059428) (lf 918839888039215168) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 48933703852103) (lf 9371846803936382615596) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906709733) (lf 6789068426640514777096) (lf 15906709733) (lf 15906709733))) (node (node (lf 112711552835717) (lf 3293509) (lf 9002983994349209714758) (lf 112711552835717)) (node (lf 31339638464533) (lf 810740295393411088) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912724033677) (lf 9371864829330008408128) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792478797) (lf 9076734907762302648328) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 5972877321) (lf 3539321) (lf 5972877321) (lf 5972877321)) (node (lf 35737953542185) (lf 1135019264605519888) (lf 35737953542185) (lf 35737953542185)) (node (lf 14564237461) (lf 140754333827084) (lf 14564237461) (lf 14564237461)) (node (lf 132507192074449) (lf 7969669061156398088212) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 8412526037914533249156) (lf 918820090991370268) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8523341871) (lf 8265060165114212745244) (lf 8523341871) (lf 8523341871)) (node (lf 1810525) (lf 1130538758749208632) (lf 1810525) (lf 1810525)) (node (lf 7986815065) (lf 9076861016248450646038) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 4764852231) (lf 3490073) (lf 9002983986652628320312) (lf 4764852231)) (node (lf 130303739076749) (lf 963880277192015939) (lf 130303739076749) (lf 130303739076749)) (node (lf 99135164195684672269221896) (lf 7527172397661583638574) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7986864231) (lf 8707538817509052563464) (lf 7986864231) (lf 7986864231))) (node (node (lf 11745222791) (lf 3342673) (lf 8707908152260916215888) (lf 11745222791)) (node (lf 6936804533563976614036) (lf 963864884028997648) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16040681671) (lf 9372081006510169096264) (lf 16040681671) (lf 16040681671)) (node (lf 132507057823949) (lf 1153052355618258952) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 85837127663780156267462668) (lf 3539327) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 101717040857256) (lf 7895963154052764991516) (lf 101717040857256) (lf 101717040857256)) (node (lf 103367511432038939215151174) (lf 1130522263658627092) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986913395) (lf 1153029266679037972) (lf 7986913395) (lf 7986913395))) (node (node (lf 6715398561535624495238) (lf 918826693899681832) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 17248559295) (lf 8264925063722461151272) (lf 17248559295) (lf 17248559295)) (node (lf 16980353181) (lf 1130537660177088582) (lf 16980353181) (lf 16980353181)) (node (lf 2089211) (lf 7674728330355460833316) (lf 2089211) (lf 2089211)))) (node (node (node (lf 2751602697) (lf 3375405) (lf 9076689904751377694788) (lf 2751602697)) (node (lf 16040452239) (lf 1135019264605519939) (lf 16040452239) (lf 16040452239)) (node (lf 128107668906181) (lf 8265060178308352278580) (lf 128107668906181) (lf 128107668906181)) (node (lf 9076870068535266164902) (lf 8560036922513145774088) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 12013723795) (lf 3195235) (lf 1153055659521900632) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 864790088797028368) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 62128917192777) (lf 1130480481410842632) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856929839) (lf 9076626823570268815372) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 794653) (lf 109962102112272) (lf 794653) (lf 794653)) (node (lf 2056383) (lf 7084333436405832597532) (lf 2056383) (lf 2056383)) (node (lf 1108004270019068054) (lf 140754333909014) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16980549861) (lf 9076861015148939018260) (lf 16980549861) (lf 16980549861))) (node (node (lf 89464347826474012186542088) (lf 918828892922937388) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 97926681079912863791333380) (lf 9298023796645367906344) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 140752589619408) (lf 1130533264412213352) (lf 140752589619408) (lf 140752589619408)) (node (lf 2089087) (lf 9076861023945032040484) (lf 2089087) (lf 2089087)))))))
set_option maxRecDepth 524288 in
private def p38196 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ad61f28ff4a56723bc43c52b18c361c822b6c56d0b794abe8fc8906a55b0c547f952ab9fbe11fc954c1511fd14a9e1f4863908014a9645588cb083d4a8e3e48ff0a5431d8c3268626a5170be4945529f8f961f147e982d91fe14a7601580271dd54a6e332855d08414a664778850a52f01a404843278cf201b42194325864a0dec19352958076495a949c6410d3d47860c791e0a51706449455291825a003404640cf819e21d643a928f92622172946c57108654a2e32e806103a10dd6111848b01290ba60d6811505cb0ba41ba82e4a51310942bd517f80f245fa943c5170bf9146628c927aa3130f448c4528588f6190c34c52838076022c00980c6a503065402281b8a4ff1264274527d81f2045a93dc5cd0df716742fc46f78df6182c37b52798fae171c05585a50d96090493bc94d110b24a444249478ee61fa44a3894d129224a449188850e6203cc1205275845209c2939c651038149c62ec8166a4df14d42de526d84e2251c4a4888aa4d7026406152698ec61e1a933c7630c9a1e1a932c37302ed498e06b8022a4c30b9c1ae41e787960f3c0f3525f87920c7a92ec6090c161c8292dc3c502ed44ae13887d92255243e455890e906f20dc48341a3831e00c411d81a2a4b317640b552578132031a92ac7df0fba20ba3dac09902ed1ec63d886150f69494e0bd81891799451e8a385bca4a3042c91c524f832e493633d81e6a49716cc27352498b9a17e2923c0f902e949162e985f8a487257c454c371116a22a2920c2ff247f256444dc939113548f6339880b0f5d48ee2ec854702d148e62ec8168a3170f3c8c552378f5e1eb418e857ca46b0c542be51d38312474a919c099018948c60cc8231004548be02c921891870bc40e84837906e230c20f522d8a4e1daa915c0170c4d48a6334841f87d6107a913c0ef010924be1f580650841247648e892ea44b0ab41c35223832e19dc3135221a25a212a438c44310e1487e3ef85bca43b250c426521ba25a241a90bc52d0b7921c64389217010948661f5841f010a230c90bc941109548566f687b91bdd484e22d84411a1d48466dd82bf1ac9483e31387e10ece16f2438c3eb032221c446181d10f2e1082906c47f0d31482e335869aa4130cf41a78c8ca40f063c8ba81a6a40b167441a5203876e0f62900c94b126f1f3c421c843126d47fe1c887e8a3fb0fa41ff51fb90d247e64a088c2a3ef0bc45f651f5831e068a3f4c7d70fd147ce034808ca3e3050c09b814f1e7547be29785bc8fcf1f5c3f351ed8fae0e5c3f451eb96661a3456651e987d218bc22683fea3cf126426551e584920e1a8f1c5330b79478615f8631006a06928efc7830ff1032e1e988128193032400580caa3bb175420284caa3b71f7c3d48810a3b31dfc3bc86268ff71f643c888028b4b0e6c36587ec89671f7c1e38821102219cc1d285d10ff61ab48e744af895e1694259511f8b8e1b1488f51d78fbe20848eac3c71025474e0bd8187175547462ed87faa39f1f743fc87fb0ec6191c3134217832a00fc32782d7042e06fa04ac0950012024a41dc069012520e6003883b1071473688c88f0a3970f4440a51c9832e0c4410681e4a38f18c40d1486f87e621ba8e2c3cd101d470e3ac846f0d4147062b78432a37f14cc2a185bca37b065c338820903c546ee18e91a0a3731d5c320869aa36f19e43b191b5862a1eca8d9c5d5099946c61568320a35f22e420051ad81f204b240ac7df102946ae29285bca35317542de4919928224628d3c4d30aee16f28d2c651009a10528d1c8ef117d21ae4a1886aa3431d8c3d9519f85720d72437c57108da10ca420c0fb070d09e6420886e84eb09e413a8386a33b173c24c850f0995466e3ef81e70cee19ec40a51998cf607928cbc19703cd465628c85f8a327174c43351918222042c011518f8c361e1a8c6c5d50a95462e0708176a3131f7c38f8812a30f065c33e81e6a30b14942a848579262215a48ac9311229460e3ee87faa303250c45c517f8cfa07928bec915126222ea470c95511c122064a4888091d323ec474517b908623928bcc5dd22ef0e8c0b55175917e23bc43651738bb6133a060c5dd018145be2ef916e901f1f7c40751719172250c484516f876205aa8b6c773072e1faa8b5c6ad0de5254e4a98730a2d3225449c894aa2cf256408c91659086226c17f51638cda1a628b0c6410f0e185434c46a38c121eba350c6a10c121a8a8afc847129d457633987aea2b71ccc4a9c95312aa2482493d13f0d8e25343988845908a249a89fc399227d456688c8944a29b0e548a65157817a05aa8aac19903360e1a8a9c49d0b7945463ee83af0dde1ff28a7c68b0e6544c63eb9130a29b1f5c2e587730fd544ce1da913290c72524431514ba26e0f6261ec391071a30f28a4c0db02ed451e080817491272524449514587ea0fdc2de5143a23a1cd28a0c6c7048144fe2e586c70fd944f6156913b845e0e9c1c351398fae0d0c3b983d90fd244de88d88aea26b05f40c38aaca2670aa417f51318b961faa897c869225b250443848b392be0f64424c849116523f641b88fd0c0d44ae8938808a25309c4893c95b111f24a4447512584e22484444c9551111448e07c8022a24314942a6511f8e621fb488ec923223725244a3511992aa254a060c0c110cf0eb40b54847908e219a88bc49f09cd) (ReplayFast.packedGroup 6 0x1bc43f88ff4a64701f47348feb261a088c045803d1e8a0dd47f481351f094c367e98221261a024a962c065258a4b82990c19722fd4bfe2bc8ff3251a4bfa98fc22125ad154e0128041254e3f7a2a7c54f0b62154a962d2c510f54c762ec9176a637088c04a5319825e3d12956c5550aae4ab4096531780760242989c12d079605da988c0d1251e231a987c7bd1fe14c0645c894300ca4c02986c48b1fd246e63e187c91fe63fd47f8866d23714bfe3e18fe8898f120c97f407d9fd6131c03e52fd89c216f297ccfdf043e4c1a978c66f041a4c1c7ef863525e23fb297bc2ef03a14bd62db857a898b0fc402384c48ccb14fc2a086651fbd4bae1318706a5d3126427548c38322230a972c6a70d9d131e03f84c6a58711cc959c21f25ad131e2638fe5026e3e14954928d8cde0fcc239928ca55709ec8de44c780b2131c7e4814f1fa6087c91488c911de21e495592e0a40b0c1c1c351e587d60be494d92e123934acc46444c7a37a09ec0748f20898b131c20a44b9898a12e28e0c64325f921461f9866d08e64702301d1e51fa510767f781d58cc2107a03ecfeb00fa07540f486290c0619bc983841d0d35180e8e481d510a23f247f292a903d207c47e986030e9a1a8423f8fdf0c723fc49028ff4a53b09dc124809f046d48161f292048c073fcc02b86030c023fb431986351fe23f7c29e8fe925862324477887925564c2494e52ab85d64ad294ec1d304c63fd41f282a2a39307540f486290cda4c3c34f8fed0c6a4aaa428c1d503d218a4338869b0d3e053c7e991c91f0a214420ecfdf0c6a10747f6485188fe4b52384c14f1fa5199631c8ff08c0b016496141d58c52180c30081d50c0a19947f492e51fe61c247e48057253a2144477887903a20bc497c52e58c0218a40ea86050cca3fa430187091f92015c94e884d10a2250c47788b910f2074417592f725d23f4c2bc91e5827a3e12384c6050cde0754314820926191996337847325e918167f292a90c024b920eacfed0c6a3f7c3198ff10a7a4aa203ecfeb00fa07521ffc4690d39095e302870880fb01f431f81e904ae19bc975425780fa4c3c7f293110c2619c47e492a903d207c47e992b50e9a1a8423f8fdf259e06447f9866500b20fac31f8d8705d64c4c13183c903a621cc43d8943115622e446583ff2536128c7c286f5060e095c8f25313a6263fd298ac94311fe181a989cd8707ca0a741b1825704920ab41c3830d25b948163f89204a62318fc0f492eaa61f18fc0f4866d261b1d3434d530b832e079203ec07d25514c1e337846925ff190c34f407d80fa07a423992d7a6121a8203ecfe500b2053c7e992ff1f924c1c03e92a91fda19ac7f786a70cda3fcc334819107d648a4462894311fe22e430392d70ebe14f47f8530783d24c1c95453098eae3fd295ad2b506c14c1e96792ff1f92016498486431fbe4c2c9835309a5fe3f2402c9309261722e44a19300a6131a7c23f8fdf259e4c1e1f58400a60b0b64981c1431e894c064629228a5ff19c48e492dd826e3e1296ac13f1fd107567f581d525ba4b5497ccfd325ef1d34337863f25f14bc631f92f0a5e7064402b88c38cce230a96ad2f71fd24b543e18ff2a5ab4bdc7f4866f0c7e4b547e48057253a21344a188b925e54bf62348698a5ab19bc0cb92d51fa6083497dc31303c94b5697b92d4a5e73fd43a492f30d314bde33784730c7e4bd296ecfeb25ba075297ac41d0d314b767f292dd1fa64bd47e492f7259e4aa297cc21f0d354bde334922ea5eb18fc33892f1841a4bae20e869aa5bb01640aa8fe9259e021442988ab11964b7402c81551fd24b3c042884d128622e433892cf07d618fc20e920d25ad4b462b991ac883b1d247fa41d59fd63fb40ea841d1fd24b447e4805725d63f4c94e884d128622e497892f388d24bb47ef52f18cde4bb47ef864325df087c34f52ed87d24b8a94ec66f07e6361c042814b004a00b494e8f451fbe11a43218415086614942a284b9897216f2975c41d25ab05547f452d19fda10747f4866f032e4b547e9820d03ca0c4c7f987bb25a14b5696a8feca5d319bc1f984330f6611a43b18fdf25ce3fc290ed21d11714b9e01692a6a5c700b420052d5883a3fa43e492d19fea3fc432092e2883b19bc1f98473086615c42b78f851fe60154968885310a222ac477891f10f210747e492d38322199c17c81d0883b19bc1f98473086615bc7f985711f0a065c09e8fd3041a078c35082630e461c5c7f786a70cbe1c1a0eacfe525523fac02c92cf010a2144477887925a60bac9708fc90ce2214c45588cb07d64b547c2929b1fe64b943308fef1fea202c39e92e703aa1a6c306841ca5cf0fac390861b083b10742aa87aca5cb4b3c91752d580b24b3c042885111de21e496982eb25c23f2496a8ff30cca48ba971c67104121d5c34d52e1832219a40e852d380b24b3c04288531156232c96992dca5bf19c48e452dda4523f2296dc80b1fe94b6629f92d788023f7a969c671032e4b4a96ac671032e0c74969c20903c94b3e0168029259d4b460428131005a4b3e7a292cd8a7e3f7a965c13f1f094b2617585550f654b1e46492b3039d4b1645588cb24514b0e1f586650aae1082960c27d23794afe10e8094a57b0f4c0ba526187964982123c255048e0e1a95dd1a11fe14ae68c088c4a56f074c952d2a510f5)) (q (ReplayFast.packedGroup 6 0x3fcc18a92d083ff01f43e381fea56b1f047f9867b0ae60c7495a52db83e64b6a971c49d09994b7620e821d07ca0d82965c499099946be4a18037235d4b0e33992c2a33301a48cc521ba4361a3a957c04109024a5a91ec6ad222d4666096800d011520de32d88369e431f2c7f44e698ce61ab43134941832e0c748cc48ed840e107242ed2af0d1d1c262db8582883b01f4734870903d207f47e9841d00b223b47f2441d9cd201f438481fd1fa607a40fa8fc9083a45fc96e441d80fa39a47f284490e1207d47e4819703fa3f4c0f49325062201d40ef841d118e24c442e807d1cd21c240fa8fc903d201d40cb81fd1fa60c440ef827b1e42098c07480d291a3126427341e5832e07940f1830504e922e60cb89408e1339a403e870908aa3f7c22e8fe90a7e39a403e870908aa3f7c1f8845d1fd211247f2843511a215c403b84330cf222e2468ce691e8a04c47c248b991a23fca384c8b9247a1c247f48e6900fa1efc7f98579259522e691e85550e123fa4734807d1fca0fac32d8059084223144a188b90f8a3fc40a58f4500fa151c9718fdea5af08148bf523da5ae1c247f48e6900fa1efc3e28ff31fe23fd43b192ef1f92197402b813f1f0a0c548d0923d0cf23fbc7f292c71e4201bc8d6814b1e8949be1f5926ea5df19ec18991a0a5af1c248e08fe8a5ab4ac43d647099cd21c2496b857125b94b3e0c88269039d1c26734807d0e124bbc7f94709a5ae4b3c7c280770e1239a418a92d4a5ef14f47ef440187d21002978c3e925c718bc97141d18322074296dc1910cba4bda96bce691fca0164384807d0cb60fac96b8555084223244778879264a15cc7f987b91fe23fd41f292db1f9206440e882eb260a0d7294ec6b125394b5e96b8ff31cd201f4977c7b91fe2050c2a08f44a5b708141888360a5af3f943849325062a1ec496d8709062a1ec41e98e6900b201f432d8d871fde204c1f28361040a3f249638f2100de4b568d69302a58f06440ea8269258d4b3e09b8e68a587202c3d652bb81c60212926c075032e0c74926441d84fa107295ac07d0f8e4aea951c65b083d4a36946807ca383470403e517f832e45fa946c7bf1fe5036606c8022a4df156421051c18f963f4a476c0572382065c7e448e587d218bc20045af8b5e239449c88eca383015c02a8fc91f0a45fe188917e9fdb02742de4feb8f823fca4b3c06f02ed250633d92fa921f1abc2de49038c8e1ab43f886f091ff214c487868e91a314f43dc8ff090fb1c7c8e541ff8a823fc203ecfeb00fa10d495181ff1cd2088c96b41ff9fd601f421a81ff03d24b5a0ffd2a31fd6250403e81ff1f0a01dc94688fe83ff21f40ff92a31fd6250403e82f91fe6234447fcfe908a64be2468c87d05d64a8c7f589410cde01f421a856f0f661834977487d83fe015c7f589410cde01f421a887d25264c1c350869f1fe23f7c314860d0c7e0fa42298fed1fd207fc0c892a31fd625043378d870e821d5c7f789030cc61a9c7f981d10ebe21ec30388ab120921f6951821f1fd51c5e03b928c8cbf14c42de45458a8a49ba231c3f300ee15e421941ff92823fac337807d086a3f2403c92a3032e08340f28313082e1c5c32f832b03fe21f445a88d108c64a4c7f887bb1fe51c5e32f808300f9197e32f8e6925463fac4a0866f00fa10d410692931fe201e40cb81e506263fcc3dd91c08cbf250403c8feb0cde4a8c03e8435041a4a4c7f8819703ca0c4c7f9875f03c6098c98386a10d3e4bc47ef87230e2e18fc1f48fef1fda197c35387071236250c47f86070102259a959c22125654a8e95a8fe91fa64b0c95152b59fd6250495a806d10a23fcc7e9930f25873fac4a092b50cde01f421a822125254ade02584150a8a46e295ace6912824ad403b92dca56b3f4c7348feb128201f495a8ff10f7a3fcc4288fe908a63f7c98488bea56b250403e84351fd619bc32093090d314ace3a0869ca3830dd47f451b9893216f24a0d1c12371216e4a0885aa3833fac03e8435256546e67f2807d1fd63f4c8e08fe9088e39a411091b8a38301f421a8feb23824c7c73452ad807a02428e0cfe51fa601f421e8fdf0a7e4702954c70710f622ac48f51c182923d12451c81d0bf919964aa88a306e113462ea84d08c0714a4081407d9fd601f4332860300da39a403b8f8525864b52481c56f0f661eb418788128c0701dc03686031cd122fe33791c08ccb01f47f592ff0cca01a47c283750d4b04ec7f446659cd24aa47f5807d25fe39a49868fc91fca4c9410f806f00a2005c00480150026050c7a285411fe24ad473492cf0cd206441f58d8705d60c3418a83071fe61d7c95b835307c2045c1c3853b0cca4ab40b588bf048e23bc48188790c0e074c3528263046d4ade10f866903224adc790826304d23fbc3a082a2a64b4b7473453238ec61eb2986d30d1cd14c4698881d4a61b01d496e52ff8e123f4c97f8fe9263e021c8dc52ff89164c7a96cc22101291c263848e68a55b199496c46018c02107a775c3c502e1024e17792e080fb3fac03e8e69012611dc98d866f07e611dc2198fd325fe3e147e984770aa604cc7a24553807a0232049c07d1cd23fac7f283eb261a088c1ba809301163fa4241800d004a00ec7ef8eeb26464b7c9568fc900ca19a421088c5128622e42a983fd08023fc425184ab0c523fb43a6869b0c26) (q (ReplayFast.packedGroup 6 0x14ec32f526f80c649ba8ddc67b2375236e96a84ec91b30e1c12680d38d62034a300c033094e142446d88d9230247e43005345855a0b7a9a1c54705c14d062db84eaa67f184c37840d3813608da02dc05b01a5142e2f5850aa67b12948f4533b8e82482a99cc3cd070d4cde1f2874505454cd62e887f491bf0c1c096485980c24b6a058c5070162216446f47678ece4b0a999c5cd0a954cc620f872910b94cbe9809290a65b47e47f9532b8946031a994c62b0e561a3a993c10d02054a460199290a64b1d8c961531f80824c663218414a61f0ab4170530d8cda1a7a984c3a302d14c1601b92a6a6070f2c0b852f985de4b1204ec09d01894bde1578102a5df1cf434c420f841e01ac04752e18cda4c8a0b3c5dd02cd4b7e9498550a5734ae421052dd8b6e132a96ac20700d64792968c64925954b363ab86a0a58f01b48e352b7894e47f2300c60123f94ad60349312a56745c494e52aba53a18bc01b890925434604200529f914e142a94ec62f0d1d4a6e33a8432a39347248a85291894e47a2914d2291fe54a363248414a4f30f24190527381f24c4a930c5d302cd48de13480d110ea073a916c4a109d148a6465887b039d483639e86a0a3cb09f48f0c67703c5477e320854ea3b717342fe51d587a605da8e8c67d0865471e337843290e3199c43851af87e24ada8d2c67b246d079610281e4a33701bc948511f8fae447a493c7d7124d45b633992d4a2af19849635149873649e28a0c197233544fe3f185bca2670e6c8a041ff87e207fa7efc03b235d255603391ae929319ac959494387e24a8249cc06523c924c61f5929a812701940494929831e471a2d2c7d70b4924463ee91de896712cc8eb47fb8bca1fea482c643241924062ee91568fdf1f5c3f741a7831e069a0d0c18f034106960c781a482bf05640af43fb87d20fea1fec3e907f9100e1f4840291f70cb489941d38322074a0e5c191039510861f58420839f06440e741cd8322073247cc3cf229120163ec8804900f1f6440348038fb2200a477c7d7227d23763eb916c8fd71f5c3f5442387d6108a3f6c7d70fd920263ec8808916b11447ef48a1916a2282430c8b510c1235e47d88f8919f23ec46b48ab91f6233a42fc8fb10bd20fe455883e90b322ac42c48539156214a003c8ef000d232647788c891ab24a446a48cd9252233244ac939112920f64a4883c91a7252446946ab92aa1aaa44bc955112d229e49888dc90ab250c42a46ab92221aaa303c9050c0d2296480860686e3229c1b8483d914a0dc2003c83d000d20fe41f800683ab017c0ea51878b2e49228a8c06525c10c9e1f983268c0b111c30241e7832e079a898c19524e518de3f0922c834718dc0d14ff380ca48a27f8c7dd23a13f960fc91e09fa71f7c8ea486f80ee21ba3b5c7e10ed508de0cc8236901b1f7c40648118fbe2042409c7df1025078e0cb81e283c3065c0f041c1832a07020dfc195037d06ee0ca81ba837b06540de41df832e077a35bc7e30d6d1fe63ee87f88fef1f743fb47f58fba1fd2219c3f308650ade0cd82b6837306540dc47fd8fba1ff27e4c39d226110561f88414928301d44a044638cf2118a790c07525bd23b60cc929c907701c495546a5879a476a065c7df019514be03c9186883b0fc48d2420b8bb645420ffc4bf082901f620e86a500d220ec045807d041614bc0ff841d0d0201042cc848c83ff20ec2978fe503fe01947e4841d0d4a01a4045800d025a0c44790483b8a5e3f940ff806511da3f22105c52f1fca07fc0328fc9083a1a949308fd3041620ea7f5c5250af53fa6103883a9e4349847e94d87840e023a297c41d0d4a01f46c38feb1e423fa47a285710b3e3fcc2e687c10f723f4c7f8852f0b7a1384034821d01220034096830d02ed46de10e883a9fd7107423a8f211fd13e16105917e9e431a9403e87cb0f7e1f147e98ff31fe215e48db46a58d4a3f4c20e8f8500fa3fac0318f211fc947060358197040e09ec0f14fef8b6613aa7f5c1ff083a1a947e9807d1e433c847f58fe89e434704352d28d083a3c847f486a504163e140318fef1fc94a3620e8f211fd21a9410581ff1fdf11d404a4f21883a1a9445c928c8d4b3e147e48f211fde1a928d7c21d011544ee10e808e9feb11444724fef80c210740ff8475257d3c8603e8fd31e423e147e48fd300fa01840ff841d1fd73d147f54fdf806e23927a2c47507e615bc19341ff883a01f47f281ff1e8a111421d8fe91fbe14f49578ff10f8e08747e94f4583fe01f494f8fd31e8a3fa43df8ff31fea0c5496e4f45a53e3f4c0ff841d043a3fd41f2836306c20c1c18692d11e8a4abc7ef92f71fca0fac6c3913b0e8a3fbc0ea91af11894a9635686f0a53f07fc03e8fe50cb60d4419e92611f924a94970526180fa1f2c95a8fe883ff3e140ff9318861f0dec1b9926083ff3f9403e830f1fd24b340ff430f883a01f43e5929f1fa64bbc7fa41ff883a00f47c28fe526063f240ff8fd3043a4be47f98ff507ca0d841b182ad061e10746c3808b2276019c3a284eca607107401e92ff80d6081c04544c58c92131289dc2a322760a9289ec3c922794bde03e862d0c5e4bdc7f852fb83d20252966c43b259922e6035820b117121ee455887aa5df087497752f980fa1ee48f28ff51fe207a416c92ef87ca0d8a968c41d00fa01a42a08ff10f72) (ReplayFast.packedGroup 6 0x433c7f988c5230210041fe86290c7a129c7ff8f17007e4d5612881bca6a3477c03492db107e095479c808f236e00fc01d90691ffe3c5c0f580e51589477e7df8fdf1efe477c09a90f8a5ff477c87c935125fd4d3e034808aa5ff477c87c935504aa3ce47ef8f7f107e477c96d92ff1ffe4d3c87c52ff8cba43e402e80350c624bfc7f2892920d208e49ad8907225a073c1318269053e44343a29114a6b71a3c39192fb05494bfe32e886910d644b448481cf0d1e098c39187cb054641a497dc3e522294b6e8ef935b21f1477e41f8fdf1efe477c24084750916428c8679107006e18bc99751df812a4afc834883f1fbe3dfc1108213220e3ffc7f28631006a21b48d1935f12931004851483f84aa3ce402e8fdf1efe10d44a490e9107e4afc83491df214600dc97d8fff0c7a07ac15f81a510d244b404a8221220e197496d843b039e3efc867826910de19d488652fb9fbe3dfc21a92bf20d200fc10992972659477e21a883f257e41a49af92d9220d20fe4a490e9086a095479c805d1fbe3dfc87c883f220e111432e8451219e428c0368041011e07a410e821320d23ffc7f28869225a073c13484d9221920fe87c894921d210d47ef82210eb220fc8518439219e19bc8ef869c907f25248748759044210d412a8f3900ba06447ef8f7f0082190c9b381ff0d3a01b40348f170caa433c7df8097005e0fac07b8559107e232c2114949886a095427892fb21f2115c22591072146190c98f894925d14bee21a92fb25fe441c99bd2cd22294bfe21a8441089a433c851806d0082024297dc221043a441c834844d26be428a7efd2fb21f23f7c867806d08ea154a7efc03d25fe40c47ef8553257e01a483481391f7d3f7e97d90f90902428c2459107090e43a412a8f3900be196c21a841f118a46049488f17119621ec01e8fdf010e01a47df92db20d24cdc0f78fff04a20b540dc533780be196c20f88cb10f6073c8ab8263221a4cdc88a4fdfa5f643e424090a30916441c24390e904aa3ce402f865b086a107c462918125223c5c465887b10d618bc01e808b1fbe07a4109906922a23ffc199803903494bee01e92fb1f7e01a49ad808aa6d321ac0d2535b844208749aa9106a6af01b423b808ea5f70954937c11902e50956033825503d249bc8518041011549be12a81e900ce022c937903125f610d412a8025007e3ffc31e81ef26da441a997d301080149be937906904aa07a4033827b03be0c441858174a4df09549378fff00ce09540f4932b807e022a97dd2fb04a949be0fc81eb220e20ec818425584aa0884883932b214649bc226843b26b54cb60998fbea4df4cac851825504263ffc1109107265e08748348207206249bc9ab803d21d23dfc7f28869265a4da2995c255043a41a4110910726be4caa9add36921d10956033825526b6428c0208481011d4d6e12a936b012a10d423a848b090e433c88390e90cb64d5a12ac06726b63dfc12a9107107640c49b390a3006e4dac01f8fff0c7a025421a936d88ee100498090cea6d7019c047843524dd4d9e0208483011d095687c806704aa3c5c203906926d63efc9b390a30082023c23e846b21d2433c2c080f30ab22b229b3d35b1efe095478b802f265e114431788b524de4aac460803f0e4609e488a93671ffd4dae9ad8f7f04aa3c5c017932f00ce46dc21a808b008200fc8518fff0c5e22d495588c10e4609e488a9367a3ea0f949aec23905494d6e033803d01154cbe32a865d238240c2937c067011602341108207220e40c412a8f1724de4cae9ae90f8a4df121c23a90e9265e433a203c7cb21f1095612a90e926b64cac2038207043a084c8188fff0cba49bc851844d26cd49be834926f08ae43e49afc53d26b31f1c888526f8c62197483480670d1e2424483886b265a3f948678f7f08d6154a203d32b04aa43a49ad80990076019c0478435080e3ffc318935921460fc4240846b21f2433c32d868f120e47e4996926f20623efc0cb827b2566077a9acc4071ffe019c01d808f086a4cac12a90e926b64d649b390310caa4702203c0670076023c21a932b04aa43a404c8251018e06f430484072382428c9ac9030a52b17740b442558076019c94a8254a657019c01d929583d2022a12ac09900ce1374886865700764d7c047821326563ffc9b590a307e207fc25f8611252a48cc011825524a14dae9b3843b26d3136c8675367807218c43478909230221ac8fe91f5094608e494a535f8076121c87c806726bd4cae103903126ca10d423e932b21454d9601d936380ce02329adc03b00ce1ca4886911504fe4b54818936326b602329b1c1e903e64d8699b9068a6b7019c01d935b2146120487c935f81164d7610e9354a6b7019c394910d25aa40c427290cf08824d64995c099007618bc9ad90e908e2121c86790f9265a1f143e58869116e444483482171ffe00e48fa91fd04724caa9adc62f0e52443410e821320d23ffc2728039219e4b14996833310d206929acc65d01164d5e01f803d00763ffc7bf8f172522197c460872904f2443488a8fe504fe41a410e9336a6ab1f2c8345353807210029a8c1ef03e63ffc834934f842e4d363e29110a6970c44070852ea69319740fa81cea32f226417f43dd906a20ac1ee881485070a0c33b9196a3c30a0c8f05347879605d2959c11f0045197e95992908a77)))) (q (q (ReplayFast.packedGroup 6 0x4e240d08f1708de087c10490692062198c13a91af1e72025c0719236a35f00bc76d91af219e136c874844f08b2428c87c853f0e2e4cb47bf51af805e3b6c223843d270109d6886846f041240c40178edb03423c5c0139389015e46bc87482751e72136c86780ef24314ade31e91fca433443433180af005e486476d42758cc6009c0718274a35f443423782092062198c10f9069042a3ffc0178edb03423c5c0139389015e383407893910a164e4c042813d1e72433c4268fbf00e6460443591c7256e15dc27090a30b7a190c8d78f7f057e069431d854322214cde31d81a488df11bc99b4855857e2f92237c8551ffe4e4423790e8a72310d40178edb03423c5c0139389015e44340788085109a460495b939921454ade31e92b688df10d42374855805e3b6c0d08f1710aa4e443379394a72319149c890e90eb21a749c890e910aa11be0178edb03423c5c2379395a19e03bc8868661005e3b6c0d08f17004e02bc9175391a722428c0178edb03423c5c05784f101e2129c2688ac6a723215432281a11e2e02bc886802f1db64e449ca90e901e22b149ccc469219e4e5e3309392a72b1d6423d869ca72321540d08f17015e00bc76d86550cde433c9c990e908f64e429c9c02701e248ba9c8c02f1db603bc562538f8eb21a829c6c49b0d6d4e1e337869ca6ff0ab41915311a622433a0d0c1a126fe4e1a9c5c4350d414e260178edb00ae014c818883b1e714e1e3ac802f1db64dcc9c2c15121f14e0e867802f1db6136c0748f38a703428c87c853f02923dfa0d0c1a126ff087c91041a1834248829bdc64308fe1a7a910d069005e053c76d41a1a5f606849bd9030834300bc76d90e910aa48841288fff005608e4057910d00ae198c942802f1db6015c015884d109621ac89681a103a20ae4175835a804b00bc76d8025005606f47ff537da5324a1607a8084a4430a943ab9114a2ff190c851450b8cc6015c075827584d2021491081ce815f44340178edb015e45fc883928504ea3c5c022850aa6f73c849bcd3671f7d09d68bf9107001200bc76d8275206207b47ff804926ef050c7bf5375829643e29b9c4850d414d7e01780ef1db54c4626d8f38a37b00bc76d813102963efc38b90f884eb00bc76d883b237a3ce41318053012e038c98890cf005e3b6c13a802f1db63c8438b906902aa43e28bfc00903d200bc76d81f503fa07ec81890691ffe0134024804521463dfc78b845522fe433c02c935f1f7e0c440ef826304f63ce404b80e326214d7e01781311db545fe0178edb03fa41a40fa903103d245fc8e1c1311f7d02be0f4910d005e3b6c706935f1e2e02bc8e18fff250a441c0fa81fd089240c48349373219d4a160f48855886a00bc76d86a110aa1d64867844321d1470e0178edb03d207ec0f69107206219c40f290cf10ab00bc76d93072386428c22790e883cb00bc76d8443087a43a48518759250902be0178edb015e441c0f2850b9ffe07b40fb903120d23c8413ac1371f7d07960f4802f1db6383432281bf037a0e9c0f28fbf0a1640c40f89069048a09d2285c0750a1509d60f28fbf1c1a0b341c383db061a0d820f2c02f1db604f4098906905aa3dfa057c02f1db601fc01381e91c1a07d40fe81fb206241a47ff81e5002a01e403a8071219e3efc79c8131012e07547bf88c505aa21540dc81170472056c05741e5a6e2079430481bf037a0b341228275070e0c2c0ef537380f219f40f29371849e0b4c0dc536f8cfa078a9b6c1bf037a0b4c9b5c245070d4d7e0178edb26be3ffc0f6903103f6441c0fb90691e4220ec0b95367805e04dc76d535f83d200bc76d936b20d24d7c81881f526cd4dae0f4802f1db607f49b3d10704a24bba9afc1e91c1a096e12d8251037a4a04304860b059a079413a801303c208dc185838684b70b4c12d535b80ce05ca42ec85d083d45c68fe91710d1d4d4601b82bf03494d3603082ef03a14cbe31690a30a7a4442985c64f037d4bfe30481bca5df19140de52dba69a43e2947c639006e4cba921c2230121096e12d81b89feb136c87448c78cd64bba41fc63d23ea45d4200450b8ce2191498581e3037e44f40de42558ca206fa058d243100900be0178435107e40c402dc207012900be41f903125aa4434103806b04aa3ce402d90cf00be075446288c723024a3c45380b11e2e025c01790e901ce034413191bd03c6441c30487292522142485184a300821054240850b21f100be41f9031040e00bc87c8fdf890e0252017c83f206201ac10391df21463f7c7bf80b11e2e00bc12a8f3925aa443402d90cf03aa23148c08ff50802441c314867109121d6434e51df808211f404740b184aa3ce441f903125aa443402d90cf03aa23148c0820700d63f7c7bf803b011e02c4244848708fa441c87c88b52145236e32881bc8a1703b428540b180b6095441f88db2061016e41f9031040e01ac7ef8f7f04aa3ce433e932103c6098c0588f170076023c235847508ee11c485190f9220e43a445a88b710b61f2c83483111f7e03b402d40b1907e40c410380b108e20252058c25521d220fc818806b016217ac87c847523a215c40b940b19fbe3dfc0ae82551e7243a4073883f206200bc04b80a500d602c425390a308d647449389187176920fe96d883f1fbe3dfc97f910723be01a49b390a3006e4d44244847721d2) (q (ReplayFast.packedGroup 6 0xa479c8053043e1d040f280cf26e6021407590e892931cfc87440cf80061d049c580030e8221348c0802f1db600a406786290c86252210cc0030c8a086499d48ff805e03a476d476590f210d494c80848c17012490c44078eca0ada0d0c02f1db611240d090ce8617012432782dd037d0c16014922e8343000c01781a11db5096e11b8386815f000c33b802f1db6383413e80af03d2078c0f080130012096c3a0910703fa07ec8348fff06160c149b88387048a0a76359823684b7000c13e867703d207840178edb04b6182c39083cd10220a7488386451ffe07dc9b0429d800609f433b81e903c600240f0802f1db638340fe81fb20d23ffc18283e526e24dac14e425b800609f433b81e903c600240f0802f1db6383412d910703fa07ec8348fff06160c149b6425b83d2033e9058002815f000c13e86771e7202bc88392c104121d0403c81e1219e0754067884d10d6482c0018741005e3b6c314860b0c8a19043908fff22220f3401591f5034a0b04408823920d20f9414e41d5805e3b6c21a843d22fe1a72057c0031e7200bc76d80af019e116c22490e909b2433a067c02f1db6014c95d8f17019e3ffc0159358819f000c13e8677005e3b6c7068201008a078c12d807520d204f47df40af800609f433b802f1db63ce4029884b23f2033c7ff8201015d068622d816389b243a2067c02f1db63ce4029802b109a21ac067906908de44447f28f7f0a82101a067c02f1db6212c8fc800304fa19dc10280af83c601e486784492545000e0178edb221a02bc0018f17019e4d9c7df911502c640c40d08f3925760754425906923f24b5c9a541a1a44e0684883910d015e033c7fa8fff0c62195c88a868f0e5243a447f92fea44f443405781a1220e033c7fa8fff222a18c432b868f0e5243a40178edb00a601649885115a6ce3efc06780031e2e44340d091070cae02bc0178edb121a4a6495d8f3900de4cbc0178edb015e000c78b80cf121a4a649134163805e3b6c88680af00ae033c0018f170342441c7fa8fff0c62009c32b868f0e46445497f884d109621ac8968929034a08e40b15227804e489a0eac1a1220e3fd47ff863126ce3efc06780031e2e4434057802f1db6014c95d8875109643a48fc81d5219e1f2c33e886f21f14aee013805325753fd6067802f1db6000c78b80270342441c9a4884d23023fd4472c8e521453fd688681a1220e3fd439490e925b643e488a85f526ce3efc7068479083a12ec25a856d0b3d3fd696d90f926924a644868ff4a5b74b6c9a4534b83aa433a9a4d3671f7e033c0018f17221a06848838657015e00bc76d92ff00a24cbe02b80592062433c99790e90e52197c85193850ae2119c8e8532f8cfa00bc76d886f27094bfe067802f1db6000c78b8027015e489a96dd2ff25b6428a97fc84d2302033c0178edb00063c5c01381a111ca441a96dc1a1220e194402687cb0f8a41a488891c384220b5c0df4ff5819e44340d091070cae02bc347929d265d23fe42591f9019e44340d091070cae136c20f90ce90eb009c32b80f10e5223fc04240cfa6f2000c78b81a1220e00bc76d845b21d21124867845d21f24d7c886886f0cfa136c8188f3900ae09a404b80cf004915a62b485bc80070684883802f1db6000c22d844908ba115487490cf21f2428c9c486090a7e21bc8e18f7e82c744340d091070cae02bc0178edb26920744131833305420f9483440038342441c0b18fff0c62000c8868657015e00bc76d8ff510ea2134425929910d644b44868929034a1a3c11c82b90e460d2488a906907ca0a849c083629feb4b6c867802f1db6015402b80531f7e40c479c814f269641a243ac003015e00bc76d8085005e3b6c43a80f521d121d696d938282c7000c96d90cf015e00bc76d804502c63dfc7fa8f3900a621d40a580850262052487c80eb1f7e41a4874821110de094497f48759fea21d479c4ff5808a4b6c86783f3032a01cc04c802302c63dfc0178edb1c1a094492b926b0bba4bf408091c282c700bc76d804525b6433c1f9819527263ce40398099004603e47df8055000602bc7fa8085109e229c07e92db219e0684883910d1c1a136c97e90e902c61ca428484a324653fd69c88ff4a72700bc76d8053000602bc43a935981d2021243ac02f1db6014c02281a1220e4434425912d26b240c4012c2692691000e96d90cf0342441c886802f1db638340008003005600b40148fff21463dfc328938921d24e449c98f3904a20094100903104d2034443a9348a72713842a25391805e03d476d538988ca07fa96dd2db00863dfc01781431db54e061028263269240c296dc02f1db644340d091070cae02bc9c08f3925b603a491753598342441c7068251040206f412d864f26b241a296dc41725b613b29c0d10d005e3b6c02c81a1220e195c20f938121d202640178edb00b202bc465885325b602140a781370286061c0c4815120d23efc7bf90f900de03e488a85f507ca291c5258022a5b70684883802f1db600ac01680291ffe428c7bf865103fe11e42a392daa70300bc76d8059221a068488380af266218a43188fff04a206f4910c21124414cde26b85bca663195c998532d8c7a47f48fa84a30472495a91bc64308f607fe02381fea433086432291af85aa06fa237c2c1266d09d63208698834302bc886802f1db6) (ReplayFast.packedGroup 6 0x1349e154198e9a19c4a0c425f8c96097c0de44c78cda131a9c3c74d0c7e4e1a9e1c2532785470e32791c28d3b19143ac82150d39509656a80ad1605107e21e841ea6e71d6410f9372a8470334274542183da0212a0fc0750622077a0dfd1c3037e0b542a6541d8c5607d4347541b8b960e743f6536f80f24dba9cbc443272d506631f869ca8171924020847d2815505e1f984e6a82b19c434d518fa31e1bcaa09c63f0dea184c34c53e180924f82a08c0590841503e324940aa81b192423c940b897a1052a04c7f10a91501e8a888791192108aa02c2f117c1500e3278550a803010401e854aa7ff12ac22a91fca7fb15bc191491187e613ba36fc5d7075624420ddc2d703751b4e36986df0c4d4fee32486470a914fe644d88b0a7ef176405080990b7a0de40b553f5a2de010c9ec53f38242049c01153f18a4a16642a553e185ba4f829f7c6dd0da2189a3bdc77b0f02189a9f6c3cb025205d28f1c3b10bbe1f74371851109321ff48f184c888531a44214848c8e131c2427752e98a224ba29f5c3c507a620ca9f4c9b3030625e29f3d0851d6e10f485753e58ad213a29f1c3b10ff14e6e2ef939aa7b3177c9ec4fcf9cde3ff40fa8fcea7c3193c0e045a58b82253c2d253df8a2e20b29eec81d0e2b1c541e88812a7b7174440c85fca7b30ec40b446e18ba21b829ebc0a5020a49829c4c82927114f062e893c083c319ec0f053d58b8623729e9c2292291040e2958102a7a3222443f53cf8a1e17e29e6c3a523054f2e03881dea79308a436480ad04814f1e23191d106414f161e3881b07cd0b2e1c9819f068e0b2a9e1c64b03794f064139182a563185495853bf8b8e1fb29dec5410bf54eee1cf83e6a7731e449dbd2011f914ed63e79107100d4ece41085fca76301d40ef53af8c9606ea135c1c504d54eb62e99286a2bf173494347ef8fde457c0af53ab8a3a173c4514ff58b9a3fd29d4c959129641a42d087eca74f0e8c91c53a5a23a1cba9d1c7011009221e1d183e6908f221c423815ea743193c32587fca73f0b240a387ce8487090c44182caa73b08a412047ef8d96171c3f7539b8762460a9ccc5c70b494e5624c84c891072254441539387b2497e1b582c88dc3208c94341dd83ba497a36ac6e10daa189a9c8c3b926231794988538b8772201a9c4c5170bfd4e163b99348a3c33e1c2b044b1a3c21cc42d584b112454e0e154833325f54e06380911ea6f306a415782dea6ef178c8345219875e48629bac1a905bd4dc63808808a6db0ab417153678f2e23ea9b0d14b0fd5075e0eb831ea6bf1b141ec91370fd9233e46784aca6b31a2c3e8534b903217ea9a4c2a925f70e5c97d52198ba2486299dc67703c14cbe28b85f88c070acc301521990464862988c791100d4bfe4a288dca5f70b2444a894b0fd54b6e3458734a5af45bc2ef825923054b1e0d482e0a58314942be52bb885a189a953c1c505f94a160828168a45f1c048f04e0d8c1a3832913c4fd223d4886447889ca4331b948c1494f929e235c2f651e192a62022258c8d3096146f64149286a2ff19cc3d65169a2d20b228bbc9572247446c46e5115822605a2888c6cb17a544363e791079086256287cc10521d3174c98450cf8f3a201a851c11d05fd41a61de8793100d40c615486649fff17342fd4ff58b2e17ea7dfc84312953e1e474895c919f233c4a74f7f8c9e06ea79cc94b10861f4a76dc54d0a9239e6025928c9ca3191c3c38e0d8c361bc2425c049037111de0418ec287ff19140dd43058ba645da10cc5d302d507560ea821900ca018c728421983aa39e40308e5683ab015402b80591f0d058e322803f037902be23b92c6805f190c1ff402980de448a001c0af000600bc76d8e0d09c6058c0168029214615147bf416383aa000c05784e5219e00bc76d84dd21d2110c18281632509075600180af09ca433c0178edb09ba43a4221821903aa212c8fc8ff3041240c278bc669039d0c1600180af005e3b6c02c83048433086478b8ffe850701c41414f17a442075210cc02f1db6441c78b90cf0892196c0158163015e000c26e82189e2f02bc272800283ab02bc00184e503a90dc6138888f06e1075600180af09ba07548674219929243a20ead0e904323ffc00180af034240c433481d5005e3b6c0158163129303d491741d5815e000c0178edb09ca433c2249107000619ac0178edb088625240ea48ff8e7e1a72182c4e5219d08660178edb0432053c8344219805e3b6c10c82d526ed086697d836282c702bc001802f1db607a40d0903103da058c7ff41a180e247820b1c1e9000600bc76d81f5220e033e322933a815f00bc76d80af2062033c0b181ed060a01247ff4163834200bc76d81631e72014c10c90a3005a02144269181254e444420082192146033c31e862f1ffe441c10a830a82c7000c0178edb0432428c21e90cf089e058a10cc0cf043214fc87c48e58cca21fc1204305819e02bc818802f1db607b40f881f51ffe41a490c9106843300bc0a88eda819f3dfc0178edb019e052483441e587be0e1a067c02f1db63dfc0679374834323fc79c40cf805e3b6c79c80e9005e3b6c0988f39019e441c0178edb0052014c057903103ea0684042865d060a433c001884d23023efc03b85712536119c47240cf805e3b6c0a590f9237a433c057903104323ffc0f680030cd6))) (q (ReplayFast.packedGroup 6 0x4514a68555d8e02382295dc4eb09da127c95d555ba28a177453a555985be193c171555780ee04b2aaac4a1018d075e1e581d6a8d70ab4a35555385c20e1c0ce8227047d526e170864b293508de11b838681a7034c1c355518bae1b8c3fe554f8b9202a4258554d8fba50faaa5c8252a41202640487eca8970efc444944a85fb0eec88c889705fa1992a97c3c72a5d5526114823caa8f1c4c24c851128ee118c27354eb855a53aaaa2c82507cd44a638083bf22524dc295bc4a5256d550e1df95418e0209c2a9fc499093954f6344873490131684404553b825205e2a9cc6790f5d54de1dd83bf195154d633d87aeaa67191c320875c9ccb39dc73281f91cfd54c62dc85b50a9554be40f94c085db19ac176552d85b24f62258c4fd077e1c04258552b874e4f6416c9526aa53177c9ec82d90ff9549e2ef916f04b21ff2a62c7dd288e032c33994c4aa4b1e4c3e7552387764e8aa90c3c507cd547e33b8720aa3b204c408871928e5546e41286de814702d40515519a4c605caa8bc5b52839328e3c88ca2aa2b10ec7535513855a0c7aa41c0692905544609a8e4e92cf259c0ba550f874e043c05d8164aa1b022ca84803d02c9542e4a29119219d542601d808aaa0f498c0b855058b6613baa7fc3a729fd540e24c84ee85db19b440a40b185da02c2a80c42509cd539e01d808ca8a3539c74142cd874e0b3412882d528a153fe0da864105c153f66e08e0703f23652a66d4cd1e01203e34d920b0cda203aa7dc66d0f5d532e37e94caa9f314043448732a9ef0efc98854dd8e021b1427e911f0e620da4490817711125372167c2cf070d0996157838681630eec1788265016153d6034812ca56319cc95887aea9e7226c18054f1801a04b2a77c0810b2a3a2a0ebc12503ad53b62f29370a9d704a419154e9823205d2a3ac5d928e91c2603a8708a9cf39d40f78ed4a9cb04743ce8300a9c75384096514187a64502a70c2af01f20b7aa5dd4bb194d537e1b78270a9bb033413854db87221faaa6cc7a91029535e3898814a9ab16b440354d386f60abca68d26302ed533e2eb87fca7471e4c9d142fd85fa2012a66c0e31d29532e3c48814a9930e1c6c394c78d6651eaa62d145239d530e35c87f1047e067417054bd8bae0eaca5e547f8f1251faa60c713102552fe3718ff0a97b1e0c3fe54bb983a071463354b9808e152aa5bc5b10b6e133aa5ac19b292952ce2559038850b1c7c14254b186f60b7a119c7e304660e1aa25d44b04d952be033808ea8af1b1c114823ea4c7037493152e9a5d2126406e945685fb0dbc13382fca95b446c3f640d981b60362a55c11305bd52a603a81e2a2fb45f436754a78212043c01154a58baa51f2a51d3f302e945068a0807180e205daa50c38106ee0b82488c3f51221527e0ba914702595276158876aa9370b8417180490379280e5018a050c4d52663638c40a92f171c2e58bbe850b0f44a3b822f01c251641438941050952561578022a8e71e9ca39449d8baa132211bc49b093a08daa47c169291e05aaa49c04525dd5246022926aa91f010c063548d82d605a40219256a91746b4173548985620e1aa0bc60d0c121eca9b5c3f5282d0b361d382cd26d5521e00d812ca90b44bc0d2548380ce361aa40c36f04d951fe08c82fea8fb1014264547b813e08daa3cc2cd070d51de1e98814a8eb044c0b654738f42189aa34c5d528d1518e2ec9462a8e3189c20285270a914e36119938ca8df0c540ba52cb8a1a4b2aa36c0cd02ed51ae1e58386a6ab01149aa5469880a4e52a33c3a92229450e36284fd22864efaa1cc5b709914efe36293bea8571c343888626a83b0ea40b4522f877e48ba43ac45b10e9180621b8600860710ec181533188824cc2a0cc7512855503e32e941c8cbf113432f5371877e4dc2968c49925a14b5e31d9438883f016420f52c7875e4b5a46fc3a7258d009602b8024907f00e441f47db81fe237a355c7db0d55433e1de90cea56f00e495b53e38ce6503a9e2c20928313c5e0328f168377193c0dd534b874a4f12017c66f005d4b9e22992e6a22b176488a51bb8ba24d2a89cc573237524c60318930880f0e4489c42d185a2101a46dc04d11b54f061d293c08437177c9f141638436058a98fc483263d474603c91d0a26301348984e69878e3f4c7348810a8cb05ac9fa80c6a8c705a40b5809923215186088816ca19f1794867545f879a2042a2ec4990a1e13aaa2dc5cf0a3a17daa2cc3cf01c205e2a2bc4e70b7a15d633c857508654b4696884caa8ab207c7e95453906a4622a28c5b502d9513e69885bca60704a4981544d8b9e143c2fb544ba232202440285ad05ea1992a24c8290bf9511e1e98810a88b1c4c065524f80e2493aa21c6ef1fe1510692a8df09b0f0f4c0bc44c380d6361a25bc4b7098616f2181c65b005a18bc2c792b908010c06181836b0601079e0f38174880f03ec203543f8baa12648d54cd58b2a164c2c78cd4a87b1fc4a1dc5f5105550e616281a4a6630194998543784220b8a950c0392541486e90d81cea86b143493f51758c7a45d2914c065245145d601c9174a2af01948ab5433807218f48fa522b803248aa8bad1fd22ea47d2914c66924514d4631e9350a86318bc8fe540f8d5a202c39c872088cb1194a07542f88ca50b625e841c84bf011412f542b8fe250a61f2882ca84f) (q (ReplayFast.packedGroup 6 0x22a68c5880319da308c62387d9053e32941ab83590e020efc1148c1b185e1e4ca9182a90726257c4548e1525623872611cc231005311e1d2952098470e941e2817b07ce2f34195952d04364e6c96393d922de034c642876d0d72311c08280a52be6090e1c98242942f578c97f48039006285c0c38cca942f308c643880323a631940608c6723161b142e384fd194254dc3808a16990f308c40191d318ca030463383cb2316321c650c18718b5321ead894dc98cf061c65c4c65a316200c1504c239006061c6644c1da26e480a545d18b0541200e5458c23190e200c1448c67077e1c0419583c5052630746508ca729763384633836f18ca09b2670c3bf18a1328619593ed19de163ca7687910d1629ca50bc4b1244e1cc407283692249200e5458c8718460a241498803194254dc1e283a1142d29ce88387d0942f29cc50c8a1719c129ce06094dd14e629d4670d46124a25342650d53718ff0f141958c1b194a30a438081c518a20dbc1368c63911e256ca914c5182ea05dc08c80cd05f62f7e910826e90070f1419593ed06a63284060880318a231fc1df94dc90070e5c5ef88032bf2318a401c701077e53746708773100532866178ca50e021dcc0bd8bc51007163c2f287911005321e61183a12a4131b6893826e97bf2f7c9c08c1098cb223c4ad95b898ab08a49364c23984657ea614c17b16c1308e1e28a8b184631246148c87185e0e6c1d19521051a0d5c6288ca118d931261ac93ba985f05ec5ca4c2395161f6463283a32a420a3410e832b06ae54dc6118c4918ce329cadc839304521c04154895b12be22a44478d1f01d209c2611c3a3072e30bc6118c550d8e0aa43b993a9112a176494282c8985f0e5c1e294dd185e1dcc9d14ca18e021f643638229289621fc490939d01e61cc2617cc2f194208a43b98cf3a2f202948994c659516338c6798c1b222a0cac632918b194944565458ced19c61b1c1468ca5066209ca679cce3151633b436383c506ae0a3465283bf045209cc15d888b2b5909ce139916b20d533b60bd8b7499c705ec5e74ca582f62e1a632c397183605ec5ba95f72bb5306e0bd8ba0951757fc144939f07420f140bd83e7179a2a2c88a8c84951733cc0608ce30b8e0f14abe8c65077e0e846769259151a2a2c05d80b52ada528c6328c1b194a07140ba817712ce4f2c3ed8d09048d33b667993ed19da569c46e55ffabf64e7e1498c4719e657f41d1839b2a420a34195835706b231946528c8505521dccaf18793112224cc9cf55fd82f62f32afdd18b053d57e63459142a8c317641d680bb28c157deaf18944abeb0f140ba55f39836067c62355f19efe4ebc3fb55db8d8e576aaf7c38b059157b63638406abd7096415054d58722489a17ed1190fb2535417e55e987221fb2af3c63b23e957960239256abc70e5caddd1192b7616b483455e18bb246aaaefd58d29cd483e33c920e90071f3c8838802abbb08a41c9883cabb71dcc3f455d9a58e0a829d1c793274556f619882c892a7332462d870112a6548a069d39b04360ec43ee83c52a4245bc9ec835705a20a3414980d2ab030f041ab83e6a933220441e82bd047d0aee363839b22360aeca2bc5a70fd945ae8b586ad2b790aee114839b0fae220441e82bb28ad3396a4c8ce518921b246795499ab021b14a4c5581ab02311aaebd1550bba240424c91472abd510e1d79442abab0ebc1c355d389ba4752ae8c71328ed573e32586f0a98b0f4c3ef9155298a460a891c5a12245573619882fea98b1b64a625031877640c2ae5c59f0a99572631394730e362052ae3c2b506415716238808cab87175c8c155c18dca2094ad755bb855256ea8b9c397277d02e63ee85db093216f48a2820b0dde14a429980b922e556fe01d80c4817302fc05c95712a0d56f63048720a483047492055bb8fb21e4c17e55b999ee319c653952319e556de35c8730a9b31d8c3d74775879a53623b8c7710eea181aadac66f0c4d56ce2eb91ceab630edc1df8cccab5f175c9e653a3ab4a4e8aad6c70128da09c2a9bd53718aa0ef463455ab874a0f9aa56c5a1295956a613f82a0a98f0a04a63493792960d2449b5241877a1e7492090ce8e2b207c38a518f8c8e463a139c70120dd09be139836d04dd569e8ac9310ab4b0aa44ab89591126226c42182c905fe04d43e755a38c121e1aad0c0ff056d09560268254ab3f19043c3559d8b964bea9c0c4fd27014c2e022930aab370fdc1f88548ab33011402182de99530eaca9683e6994756646518ca8ab331e4c3cb8cf0ab2f206c8c45437a86e0b9aa78d58d29e2031aacac7932219564e31881a4ab230e34120558f85c60124170558d80260024063558b8f6241caac4c01f0022030aac3c03b0985561619e9584aaef55dc01f82deab0b0d3c64955838f223b8aac0c6cb19c555fe2d18560aa0713aca81850d08c555f603f8c1a8c37186c30987b283bb10148c64125824a0772abdc6470de52286450893e836f06dc1725579893e46aa899c39b0d8e44cc93bd2770fd155de16f9559037955d632586f2aae7184c3795571824a4acaa44c7e1291155be2ea91aaaa5b54b410d556d82ea01a4a84556b8bbe4e6ca6286ad019555a62ed8ff10dae5312ab3c76f11f95596a41808ca5d351dc3ef92e8a1471e5c85155638a4a15442a68599098955867c3855eaabf) (ReplayFast.packedGroup 6 0x3afc0748f32a99316ec27554bb80ee10ca009c0130012030aa59c67d0c4d52561a78ac2a9173a1421d8e86a90f40f421e9048a9034a9c963ce9b258e3b0a88ad1150aa151e62db85b30a9951d68c5829aa8970eac3fe437b86f60dcc17053bb8036003406353af8312062c4be53a98bbe1ff29c0ce6527014e961f993a38b76139a9cfc5c30b8a2ada9cec3a928e94e06a5e882e855f14a415753398b8a1704557463782fe2592158c2b10c6d4c9ea538168a5ff164460652a7a54e424421e90baa5f74a9c74d92c788763aa2953c44908aa41da942c64b0df149b62ef916f0132519292cc6410c8a0b828f7c2d92aa146865d88cbf01522caa5cfc793173d459e2ed84c8a26f177426451278a9615343c2841483cf19ec92681e6a22b10741725107882a003c313477d8932127498384e6855f0abc99346378efa18da7ebc6430a9114e629c91ee9f9b15cc2cf4f7fa8ee0f4c23181749ccb207c70ed46719413856a5990529a3f42b486b84491d6933de1bd837305cd33d615782e699e70f343d095c699df12ac61d4ced80da339e01f808e99c700fca5742d385a651e2670c7df055a4ce2653cca719c633840f781fb1cc9338e65381fd03e63992670ce6703ea3f0a653cca719c207ac0fb8e6499c340240f68e8c994f3f5c7e681f11cd932966528ca703de07ec73e4ca79cd607d47e54ca59fee3b0c0f690269943179c0c591d302fe2aaa644c5252356134c2be4c87abca152a63fc3a918d34554a4a838698cf07148024c658866139a628c5b709dd0d2e1a583351581307e2c987d091670e341c88ae491530cf458746a58026521a184c4f52a790c1e1dc88b3262109b61e98308816302c418391891fa61c6438d8c1f04d90cbeabf88dc84db090c5658af5160e0f1c40887891fa61bf455986a5162e0cbc15483bb038a4a9c44c889d2236223c136822915c20e844c9898f0b5a45345a646a5878e20443c486a5053e0e841218acb160e0d1c5a18ab31326263c2c788a90b5a2d32183c243160e090c5a780b104862b2c6328c51060e0a2457a8701048603049638b3b169a1b142e3868b0ee64e943f34c65816257ea628c2431695312e114826c9107236c9d7928109a116b62eb91d90ff10d167bf9070860f02c41218acb160e0d1412180b1169e0c1c8c58243160e2c5c15483bd078a2b2c5a58af50e0207146284307a316090c1e280b1169e0a7c1d085ad060e2d322d6c24315ea0efc5838ab3020e0f145a585cb0ee6453497d894506de2224ad640b18162090c2d68b17160e0ccc60f8b0715663f4c38c871b0b5a2c5c4c9898f078e20444418b4d074a56ca441c5cb05521dcc08392fa8b5b1a945a18357160e0f1c40887890b1e221c1a48ab311524d2c5a642bba6e245649df42738ee65672058c243169e0a3457a83bf16962c1c1e280b106560d5c58b817505521e4c8b3952281630f141218293051a2c1cad5824315c22bd41148b4f077e2d2c38083930fb22d3436382730576255c445937129da550413685ad16860334058953b162d0596940884b02c90b1e44182c6985f0f1c6244c298c9e1e1a546c7630f0e18248d0495386ae0d6415b480f85020e1a1b8d46706b90b36154822906e109361e987df07624554ab54243859a090ca2380cb0dfa0f4c12687df101e0eb48aa956b23aa05d4060895318525614617950f18ce498c5488a8d29aa292a617c28106ba091c78084dd01e64162614c3d302ea1f7c1d694470632091c92c4953875a03fc07c824702c9203e166895285030c641404803a99a3c8a166c243288e032c33983d3049a1f7c1d191552a4247544b381752ad6307c1ac950d10060304166950f0e32035c614860f2ab62a4454689e7101e1bc4362807f0d163b3a614c31527e6534c8d0948a983f511c1d1952107a605d418a91d501961f7c1408387298e0a4c1af424d849a474a60dcc1b01e603d47114c1b9df203bc744494793860604523424d848609341d083c707ce0a241959447019647540ba87890dfa033408c8315128e306c652826f838a09bc9108300928f0a4c61448a98ee64eda126c243049a251a184c7df22aa55a2126c243078e0c241d287df288e032c9a591d502ea0934a638803070e3124140c0ff11510936140824c92a7090c4a3d189054122a63b482b68613474c12183091007462414f430999c633b4afe8243078e3124617830923123292184c0cb0dfa08a4363839b128d0a063ef8309062a0e1c1408d86849b1f7c18483152991090e40188a9258e22a4401824d189645bc05293d9020a4e6c35c821b0eda0ec40c38ccd2a42034c195952d183e090c64448a9849a22a40c38ccc9153093467a8cf7100622a40608ce70526307c3459143072e519c64448a9a316200c1e2824d19ea312c67b8c69053e08a46248c8922921dcc6798ce6900709340bd8bd0849b061c632880318fe4e6c8b7824d016a1ae49ec821b11523324a218cb909fa0ebc5238a4b0fba321c64982d1070e0f3c4a94c87a7ea0f2cab8817498ff462c4548803199231941d7944319722eac62d954f0d72570a632c8a91515311e0cf8bfa9847071419d9481254d22a640188a9258e22a414488031846311c65283bf052631fc40183a5078a22a4183cc470fba56bc1248387060e05d2454c8031152462c6324243833e090a632c0d3053d))))) (q (q (q (ReplayFast.packedGroup 6 0x8546da93e100ae1f8c2dd85b5032a0fc4328920f1b5e20dcabe86731b7206541f885b50fc616ec328920f1b5e01341098d0b042a36d49f081e9281a4ffc6dd540d8cba18b43e293310d1e36cc6d88725281a36da9ffc13f0a7a36ca9f0c455089236b46d786792af94ca61098d6f1a1635b410a8db526521ee46dd93e10262355a994c2151ade36d46cb81e91ada4a2c89689070cba084c685825327fe36dc22d9328ac131f843ee87b9185236ea9ffc2151ade36d46cb81e91ada4a2c43991810426342c12982511b6e34a49ff8dad2c1255a622e95691b6558263158d971ada4a2c89689070f121974b04868f2bca58563928db8a7ff009c31593feac1f12ac8fe4d6f842a35bcb0792f10f8235baabac7e30fba55d2af2c6752afa5792b09cdd71b8e37dc33a957cac1f085410987c11a2958063f187dd0e461c9468b957584a655d26b8c4d91a3135be10a838306fe0c7c10987e10fbe35bc6b895391a3935c6adc86791ae156e61f987e30fc21f7c0ca86270c9e4bc4b0087b70ade1f843ef85b90f5e15fa978c13d1aed35ee2b787b69adf0e0c1bf831f042635bc6bd4d7d889211546e14d7b8fc21f7c6bd87af1a3935ee09e87e10fbe1ebc6be4d6f842635bc684813d1ad535be1098d6f0ce634746b8c13d1af935be10981d5042a0e0c1bf831f0fbe19fcadc82ef1a0a35dc3d88d71089219542dc85550afa108446291810f8e35ec29e92f11add56e632a8215042607a42dc81d110f22324adc85550afa583c6b8813d1a1d583e10984212c1e11246bb95410266584629f8d60ac1f084c68a8d05087604cc686853f1a0558366f984491a25582e6e9843d1a4158266cb8d6d1b5e24e46df5607ac0a344c6eb843d1b8d5816b028d0d088e370ab02c43908a6343aa7dc7e10fbe53eaaffd5ff1b8e11346f256039b6611146d7555baab636fcb00c7c71c31556e3e0955a90ef247443b55ff88a2115c6e255fd9bde57ee3e08db0abf31f046d655f79b821f0470f55f3aad6553aaf2c4d91b89578eaf18441089a370aaf1cdd508763712aa7d54f1b65571eae3843b088a371aae3cdd708a2370aadcc7df0f6156ce1bf8174ab631f2c6eb55ad9b5e01946cb55ab8bf24952ad3c37f02ed56763e087bf1b65466e23a8571233555fea2187b0aafb1f8c3f0819507e21944313556d8f82384aab5c7cb0f7e36faab4c53d2ab71ee46dd554f8f8237eaaa0cdd91b9210f468a55378c5e18b46e745e9874a17a2101c06b007e080c04754a3a9462d443658b3ca9471b243638b3ea5bb175496e8550a9370b54940521b8cba486aa49c5cf250d46a624c91a8a8e300b431a84008dd318f4374530b85ae4c2aa10c06925594fee9fd94211d65510e17591509f030afc1608f80a843420422990c2a7f74fec766843d21354fee21c84471d494e7e0159420a673094446d520784a2524a497c669125d069e01c81a6a24317542674ff1895608ec6134e698b6e16cc2a4493da95e13ba374d20708051b5e1e294a28bd3209c3fc45c58b9a165c8904591a7f61bc43f1890e88ef0aa492044738a2617e2136d20129b5004e2e2801303162aaa009c5c512c225949cf93390b7e0e9437480131572206c9e687f90ef239a2009c013273e553499c420b874a2094a5f40138b8a2ac42c38013267216842f385110a1a2ad45568689041609b49b88aa5051a2a8404a859f08ed09b62e2939f2672004c2888ab50a1a2ab434487910b0e0e942f485bf12b2256c42188450f9a1db43fe86b90e69082e2e2939f2672004c2888ab50a1a2ab434487910b0e16fc1d285e90b421a84105895910861f343b687fd0d720a34239420b8b8a16849b8828d1549004e2f485c5273e1f7499c85bf03162aac0098aa32886082c377881b104a4e5455c8ab5080a14f455685910d12435ca1f92e115621e4486d40138b8a4ce49cf818b15560e942f485a11fe2004c36b8ab9103609b236bc7dd0d721b8c55a943f156208e41d287ff245e1e44552828d154254dc34586df0f06438c3d883e5055a526a239d22f1549004e2e29339273e3fc40c58aab0bd21f742df943f1562161c36b80130a5a12da009c5c526724e7c11c8ff10dc616fc0c58aab074a1ba48f3801308e61a648e3866b11a111ce2df85c526724e7c2f4818b15563fc43718ab51562161c36b86b9074a1ba42e085a1086a24f4245847310361fc455c8791245e2a94a3890b7211a3afc876863907f600b402c88b7118247e44298ff3010a408c0f49414a8e317140c58aab273e16fc99c83a50dd219b4146869a8daf1b5c37183a50dd225844b290dd10361fc455c879121b619b4a3886989fe34e7c2e2818b15560e942f487dd267216fc9ca8ff10ffa101429e881b104a50fc5568ab9156a2ac42c887910d12436c97090d6aa770cb41ec493d8b8a4ce42f4939f28861b7ca9b8aa7069224f2a9bcaa715462a84441819f00f924f62f49059273e0e942df87f90eda17142d185a106ae2aa42c990dd0b322ac43cb811d0f9e1584474893caa5b0d0c18346e98dd21dfc3fe55278f221592a8bc3af2a4d50f63a7943c8607016418154978746548296bc5c3292d00d601a92d6a9bb00ac03e532d80724cb2959c06f256521c60328870a78f01dc9e342d385aa545c16954d58ae252eaa68d34305bd533629e82e29c6b03d40768e349e67) (ReplayFast.packedGroup 6 0x5940de81090c1e259c0115637a3a658d66508b2502fa2aca909d2131a2211246ea5613a85e1072673c37f19ce5806033806902f150362dd84eea7fb37646e484371bcd339e21a802719cd247e22b843f1bb11a1e21a8027123e33b4343491f923e58ac21a93fd1b921074a06942f804e16ec2da942726721332a06d3fd2c56247c6e483f3032a16d43f185bb0ca2483c702940d1be650bc3dd8e02a85f009c185814b1ac150369fe962b123e3724328957d0cea009c1bc819507e616d43f185bb241e09541c1853f0a7a0b8c1eec7dd07ba381a9fec91f08b61174452c3f30fc616ec2da87dd032a229437e92ed0ca2483c9fe87c10f7250340d78ded1bf20f7470d53fd87e606542da87e30b761944907802704aa0de43ee83831bf637bc29f853d05c6387c1eec5f50eb60f72976c7e10fbe371c4f892ed1ba127c63e087b91b5a06bc6e748a5882e584caf283f30fc616ec2da81951b9a1944907853d1c261ee470846cf8d4e1c943674687ac563454343891f1a1a0fcc0ca85b50fc616ec328920f1a3a58ac68a88a52c023442452c8a5123e3434abe83f3032a16d43f185bb0ca2483c68e94b31a1210d432a80272c5634543ef93fd122644b4346800503a21e4c4f848a5832a247c6868651296634240c8957d0cea34641f985b50fc616ec9078d1d0caa10d4026962b1a2a5804688942f27fa345c48a86a7114a1d7c68d91c32c671f04685560188ae344c29e87b91a354ff6abe86751a321074251802711b608e4b158d15285e345cb0092e4923f06543f087e307e658cc31386750caa16d42dd920f29664ff422684550c5e0fa421a962d1a22342468e8d1909b63404134805d03225804aba8d170d4e1c1c48d891f262a21ec3af81cf1a3607cc0d78d0aac674ff4226845108aa10d4013962f19da3442b18c7c71b6158be327864b0c5e0fa426d962f00a201dc03c806d1a0a34246898d171a36340432e84d91a321a9c13496312c3e3472b18c1910ebe0be4303887b03a558be30484330c9e58b46898d1b0ade1ee468e562d804e33b29fed62b086a009c9fe8ced1a2958ae0ca86451ac94ff62278de709b6569a978d2f11b6935ee3f087df0cf235ea100d32127fa4742013c201004d1d0e3a18de2ac135824b14cdbb0f8a36cab13cdb51b5a355c39592aaac4b00b499e54b38fc61f841f994b2a99b14fca6656238ae658863f087df0cf61eb2013c211004d5876b0e8d9f035e369cb0f87b91b51587e3f087df25d958761f987e30b7616d40ca87bf1b52483c32787c51b4d54e63f087df2a71584621d9304a7c306bc68d53279a22115c68952ed8cf215bc3d648378c5e20da935cddf1adf1f146eb4c2988aa371241bc45525d90b763dc8e12835f1f843ee81ae842b1f843ee8de10f72377c0d7c2d71851009e10a8837035e35bc3f187e10fbe065401382dd07e6189c3278e0324d615e43d6526b8f7a381216ec215106e009cabe8da1042607a46ec954105ba455e3f087df0f5a1ebc2aa82eb2391009e9f08837042a368402b81af1ade07a43ef86550c2e182416e86790ce658743d882eb03a221e494c91571a66009c0778dd9042607a40429541088e0524b088df2a2af38046ec821303d2011412881c124d6352c8ab8435088655040ff8de6a4d7094402283790b6a06540378099264e49aab0ec5732c3705546f942dd906e08549f081af1c0a1f843ee87bd1c0630a416e81491ac158663c88e1eab6b1d546f151c9a39224ba9f0c8370426085468a53298ae61eb26b2c7e30fc20fccada4837835e35bc1098d6527c2342441b8d0ca2bb01141289256906f084c41b8d0f0f96344c2b893290fc21f7c8ae48378cba084c0f4843b0f82347441b87cb253a1f1c68996011a3634842b993251a3120de21d8065106d585e2248059106d55d63a99574ac2b1f8c2dd85b51ba2370cab4c3f3241d4f860a781ae9acb06bc9f08d652ad258263e5959d8f8e37e2ab4c54727ff05540a48d5e9acb4f840d7853d0a7e1f1c0a48d64a7c306bc9f0853d04261f1c68d53e184261f2c68953298f82347242ec7c1000506be6b782131a16365c0d78dad2afa21746d793290cde19d46df8db51b724ffcabe86751b7219bc6da93e1120e242c89688a7004a350cab481511b6555a6abe866f1b6a19440268379070614fc233841509b614f42518db105c6116c284913101e20944694540d8f72567429e8dbaa7c355f43378db52ad24f8242ec85d042a36d242ec1af1b5a55f41098d0b1b2e015c224885d106e4f86a078db72aea1d446e0485d8e4655d46db87250e5636e46e08db10ce636fc181c7dd0fbe50ecace41af9b2e06bc6d782151b6a18bc1098d0b087a19a402b81e910ba084c68583031b661f743ef87232aea36dc3958dc1287636c20d7c7e30fc206541f981af1b6a1914ada41af9b2e35bc1098d0b265236fc33383f303d211540d786751b724f8494e93ff8e461c94aba8db6a7c311540168057120e24348969299004a02146a180f509b636c20d7c7e30fc2065431381af2c114ca63f087df0af2457633c87ac9adf084c0f487e106fe1f7c1c1831f042a35bc6858d971b6a35b432e93291b7e4f849ff8dad22ba50346d78679027e1edc2b78db2a2bb1f843ef929d0e4655d48ae96151b6d503632e8057120e44b48fc9151023a10829ffc2131a16)) (q (ReplayFast.packedGroup 6 0x5944322802726aa4ae2b28c6450d0e009c3f187e10fba1f7c0ca84a51806278460b85990b3a189c607866d0d221e444158e1ea883009c6b3830b0b7216d42a483032b961a1c0ca94411bce1914b288de92cae12ac9aa8d2eacaf1f8c3f087dd0fbe300c4f0859d0c4e37c4ad6c691105551060138d6706160c0c6f685b90b6a1524ae586872b5a37a4a208d2f2c8f4a0cb2354418956300c2ce94411be21f1c1f28db0a507094494156518c8a1f8c3ee95370de1591e18195cb082e1a1c01387dd26aa0944322848f1816300c3658bd8ac1f00ccb0755ad804e0c2c6f687e30fba192c37891af1b6254dc3e38de6aa6f1d246f8543d8de21cdc9d152b9804e4f0c69b52358f8e34ca89cc4172745359e1818d5d246a572c34380270b6a16e42a895310c9e359c89c8d60a46b009c25284a71ac6097c6924d678fbe300c60b8599181e4b843c88d66a2731f8c3ee865b2272349432f87230e561bc46b15139804e4d527efc66d22ad107e3e2841e86070c0c2c28ce7060616147e4c5b50b72152220fc7cb1b750c0e91a8303083e3f243e38db29f93107c18192350f9b598c3e64b5d8fba1f7c3ad882a8f9b1f1c6e046e7804e0dfcad6441f8dce48d46f98db5004e053c7ef8d14860748d418186e70d0e009c1bf87df0706107c6e48df31b6a380c702830b1ac200dc89c8dff0c6a100445b91f90f9a2d746d081f1125e34542aa965096bb0524b2b47cd883e1b9c6f98e030fba193c18191391bfe009c1858dc90b760de42da93551a66133c0b684ab182a2d743e68fbf1f9144e63ef943d1c0d107e3ef841f0c5e18aca9b8dc71b9650f46e9441f804e0dfc95c8909120e46048fc96472272373c20f96591a35107e32d841ea27347e491a83030d0e009c0ca864f061644e4b348dd11b5a3564b35848702923432b35d1f90fc61f844ed86270cf63fcc6cc56698d0e100400092a297bb009c2dd85b50b7255d45ee52b9ac8e196c91a8687004e0dfc95c830b22721a3c391943b1b8235a40a495adacb2348289cc0270616196c91a83030d0e599c6df8dad1aae00dc20088b723f256b489c96211ada15540318420ab5b196c20b8687004e0dfc3ef83832b5a365c21081f50aaa342cb28c7b12ca20c7ab33c02706fe07f40f996572cb23422b2bc0270616593c68e8d03227204cc68252b98d0e36ecb3581fd03e6346cb2b8da6a46b0c0c3738687004e48d40d792b91c06386432d95372cbe369cb3389072cd259ae34787232876386ab34c1f51fbe346ab33d65f1b4e019432d87df225a47e421085550f620bac8a881f51a36121c95f52b9a46a0c0c95c96659c3e598e3ad943aacc31c8ca1d8e1eac9f009c1bf9658a57348d4b2792b8acbf1f843ef867b06261ebab27c75b2c9d596e2aa946f0f61593e0d785b50b72593c2a852b9a46a1b9c34387e10fbe50ecb27965b0cb659843d687af0aaa15cc189965f1b3235546b5930500c64ae2b30d235287619ec6d592350d0e1b9ca1d964f2cb6597e91a81af2876019434392a32c9b23148c0964cacb737246b09305116e47e4b2d867b1fe63682b2dc7e10fbe1eb43d78555062624bc6d0564f8dce1a1c01387e10fbe46bc16a884b0c521824325835f0f5a0c4c2aa8fdf2c9e372468a8dff1b4200b449788c5230209448fe84ab1a65593e6908dab03ea455a947d64f0d1d48d618184170d0e009c3f087df0b72371c6fd81af1bf24a3c6af91af0c121eb491a87aea51f105c3f085b90fbe46949478d9eac7b16d42dc855097bb37d49aa8bdc860758f4373965b060559763cc9314acb71d6c7035659aca205d2b1ec3030dce1d6cb1e5657890e080ab25c7b92876592ab2ac32103e247da5f9cda10f120dfc1c18db5064207c41788bf2aa3f1f8c3ef827d2a3d594eaba8d16aca300fc2439296ac9f3484b20c1f51b5558f63c49639035e57da181d6412c920c0cb1e564d9c36374cb088d68a35f01248d7564b835e37e2b24c7b92c8f339c6fc56458a1e20aab21cdb703fa345ab20c6e71be650ec7034303835e1e2418195f6ac7b1b9cb1e563fa876383ab1ed43b2c73381cb03c7b91c3550ee3ee87df28751b9e37384850b7216d46738548a5e707c49794ce7804e0c2ca98499f933e1b144c44bdd8956513a373c027271d1b5e6068c090e022f72343c4350d0e339c36b86e7083a581cb1c963b2922582ab1dd63b088610f46e2563b9a2210dc686563999ce10d4373841d0d0e1b5cb038d0f1b86113c6ea877da922378a373c6d7086a009cb1c88db2afa19ac350874b0dce48dc3be5639ac1a1b5aa48c5f5292123fe33588feac1b572c01385bb0b6a55d490384cea9231f743ef9490ab97009c2dd85b50996097c26454918eaa20aa3a5c0270b7616d4a4888db09961d2c26754918b7616d4373875909991b5e36b8ce70d0e550468a8dd9088e58348e1c53f0286358236bc68719ce35f421a841d24261b5c8e18d0f088a344c2fa8d20a387112422e8dd70bea378a6becd7d1a1e10ec68646d78d0e339c9098435004e16ec1bc837f0b6a16e40ca9639292205dc28880d72c760f9c1298251099e0fc402682550dae470c16a95caac771f743ef882aa9231a1c6739213004e16ec1bf85b511b658ecaba84cf292205dab1dc02706f216d40b4811302c958e6013837906fe16d40ca963702d203040b58901016e) (q (ReplayFast.packedGroup 6 0x583c45d879910ae36740fa81f31a2236c41fe8d49012e039405941bb8c5e1a1c01385bb0c9e1aec9aa8de91a5e12acb0788bb122a06ec11c86cf1bd61e646ce81f503e618020ddc64f004e06f40dd803f1b6207f468846019a22085c6d842d38606105c9d180cf06061914013920b0e7a37c2067c02713c6033c4f1840105a61294253860104be0c0cae584170d0e009c2dd86bb0e8a1e646ff8d371b4609449aa915d03e64a043278d4d1b6e0b54b2683fa8c030c0cae584170b7627746038d3685a7278c20083032b960b4c30089dd1bfe18d4343951f1b421e6c8ae8c0f1a65180616983032b96105c34380270c023344247803f12aa019c045460193c60b4ca8f83032b96277412f84170b761cac6d181f503e6345c6db83fd09d10b4e30089e304be0c0cae58417004e16ec3cc8c11182a0b4c8ae8d2703ea07cc67f83fd1a510b4e013838506fe350469181f304a2350c94082d30191305620b85bb2845304620b85bb1a66301e022825124ae13a2300c72313c6100418184170d0e009c2dd8c070e8a1e643008dff1b4218d4607d3012c1d18062dd8027082e0c0c4f187990802180494888b7230247e448486870fc21f7c6d5892f0aaa303c8bf95f6981f1004317865b0d0e35441fe928e980f0c0c5fad5cb0d75180602f80e70c0127763f187dd2b9d100618195cb082e1f8c3ee84011b9219144ee943d1b9527762008dc90606371420b87e30b761f7c4ee87230e4e37344f9c66b0e4209fc27449dd93ba278e20b8303274527762008dc90c8a0c0c6e295cb0fc61f840ca866b0c4e277469584a90e8229ea4eec0270802481c6e4495586061e6e20b85bb09d1100620095a68d7f12a407385088d771f8c3ee864b1a75100612f8303082e009c35d8dad03e6100235dc25f0606105c01383fd1a1a07d4200cd9903424e8a1fec03f12a90fee02f92a284bf0fec01383fd1a56097c6e583032b96591a1fec3fb07fa372401386bb1ab201241818dc52b96105c9e18dcb09521cac6098dd30e8a4e8a1fec3fb0606572c3f187dd0c8a0ff46e584010de11aee18183fb2b96105c3f187dd0d76372c32586f127461ce46e946bb86060fec6e295cb0d0e009c3ee86bb1816300c36584a917b2094469546bb87f60ff46e4865b0d0e0c0c6e28417091e1aec304864f0d7e37443cd91571b311e6e6e78dc9020a22e43e396268d7f0fec1fe8dc90c56196c34383031b8a1cac34789072b96105c01385bb0fba1f7c35f91391b321e660d084e88d770ff41fd8dc90d7627c46e846bfa3f244b41f5819122a224bc3cd879d11fa308435f8c168d770fec1fe8dc90c560c0c6e287e30fc2065435d86270cf619cc6cc93311b991aee18183fb1b8a572c01386bb13c10ff61fd83032b961a1c01387e30fc21f740ca86450f3210041fe8dd10cda189c4f689e10d8a27a23ccc4170fc61f844ed86270f1719ac9d143fd832a009c18183fb0c8a3714ae5841707fa1aee25493551a55100620b8dd30e7a4e8a1fec7890fc61f843ee87df0b72278460786270af6166cad68dd287f70c0cae583eb0d0e009c3f187e10fba1f7c0ca83fb006e0ff431a87990c8a10042528c03182a27844ee8c1723fa189c45b86550cd619b43488c130e4e1aec709878b11f910063cc864507fa18d41fd8037020a0c0c343802713c654c420081af116e36c48fc81491a2200fc2459297261a35cc4988dee93c70414b1e479987f604142da85b928060ff431a83fb006e0c0cae583eb0d0e009c3f187e10fba1f7c0ca89e313e6379c2528c1513c2277460b91fd18261aec31388b70e4e19548968e0111fa488c3398da11c0a1e648a849f393c60ff418195cb004e27cc252872b182527ce32d83fd0c6a0fec01b83032b960fac34380270fc61f843ee87df032a4d544f98d2f0e4a12acb078deb182a27844ee8c17116e1aec31388fd0ce61e2c6f749e387f61a1c39189e30e460ff431a83fb006e0c0cae584170d0e009c3f081951bce129460189e123fa123c45d803f122a06f411c92e5285638024f9c6350cb61a3c4849181267a583c69743fd87f60c0cae586870fc61f741fe8de90c961bc439195371bce278e32d92aa87fb0fec082953107f6041418195cb0d0e16d42dc85510c9e06bc1fe81950fc216ec3f180270d0e105c32789e30b32165c4ed8c03180e189c27c8c090e22139a4f1c1af0c9e105c01387e30b761f841bf87df070630443c489f313c630643c98bf10642488c27349f38f121f8c3f0837f0fbe0e0c3c8879713e62fd419092232745303e60b8791181d304632787e30fba304469dc2530df130463ef8dff25c2000a1fec7e30fba1f7c32d92ab0e461ca43788e0f1b6e382441587c1230e4c9400143fb8606572c34380270b6a1f7c2dc8d6706161524a2083fb0066129c60189e1182e0ff42cc859d116e46046078c11225a24243c89235257234ec32d865f0a062b1a95cc7e30fc21f740ca86450c4e19b434886f1000548d634392352ca234ee3ef8e052c421ec4a218da087f751040138d67061616e42da85490606572c20b86872572595c69d84a518060fec2479181121248d49418d32a46b196c395929c9a77009c69d91af05aa192c42582511a6d34ee013830b1a764ae4b2c825f246a34a2b2ccdb70f8e37fa69dc0271c16097c69d56578c5e18e470152b98092) (ReplayFast.packedGroup 6 0x8e46e1864501c613c4ae58687004e1f8c2dd87df032a1aec9aa8ddb1a5a18d4252960f117624540dd87230e4e27cc6ee41bb8fc61f849728ddd0cd61d0453d86268123038c01986870122370c6878dd905a6376c252872b037634b494888bb114e03cc28441bb81c613c4ae580272505024607184f12b96024412f81bb0d76345a169c0e309e22fd20ddc2d307e6038c27895cb0fc2065467383fd0f8a1efc7058e1913ba06ec33c86d487fb0fcc3f185bb0b6a06546fa8df90c961ee49078dfa85a700fc013837f08ea4a5c0ba425f8122038c27895cb01671aec6ff40918166097c1bf809105a63732181d1e505bb09eca64409181c6129401f802705ba02446fb80e309e2572c2da85f90bd62cec07680f31a9e457469c409180da11d404842dd86fe0b4e272817684bf02cc1f987e30fc2065468a8d190cea189c32782159a361ee43e28d1d2c3e344a059c0e30d0e009c353872701663454686862b0cae129410a8cff0cbe4a4445b88bb122a229c366825f1a020b4c684827b26dd0b4e68683e9032207cc47e8d0b0ede4f8212fc7270d7d085607186fd09e2572c8ae94c8816758b4059864f0b7216d423a8548816702cc01f8027037a0944019819505a600fc01381bd04720fcc0ca85b50fc616ec907862b00da038c25286cf122e468c948933d1a7a00dc3df96491a4a11d495640b3807e038c39386a70d0e009c6e48635094a08540de9355047202cc6994215804e193c7e4847519d9038e019825f042a038c16e8dd90606345216ec0270c8a58ac687848911fe212c6ee40e3842a097c1fe80330d0e009c16e8dc31bb20fa431a864501c6182c0d78d5b1bbe4c1445b83131bc61d5434d43138caa19ac33686711bba37846cd86a70ebe064447e40e3806636bc3be8dd701c619b43e18de081c700cc1898daf0c8a0ff401387e30fc21f740ca862701c627b4ada89e90d8a14344f040e3804e06543f087e30c8a189c0198dc303e2366cb06883b26aa351c69684ab01c62622189c687004e1a746d7837f070619b43388de12caa366a16ec21504be58ac16e84011b6a07c46d0867d062658ac0aa8db48803097cb1582151c0e0f763ee87df0eb650a216ec2dd042a58ac12f8401035e3f24b0f83dc880358ac6da961b2c561a1c013837f0fbe0e0c23692f1181a15c42318c05278e38143ce8bec862737cc43792f085bb136412f42158066085416e8dc32bca373216ec21504be0b7401983130802343c6d7964f2b610c4e1898401860635c2189c1af0066343c6ef964f1add0b7610a825f00660b746ee83130c0206bc2008fc88c0300cc6ee807b0d021a1c0138daf03fa18042488743181118066ee84018e8650ec6f1431380661c8c6f183131b5e0554a1d8dd6862700cc0d7943b24d50b7610a825f07fa1a1c0138401035e136470882dd0e46385ca1d87c51bed0b7616e8da50c02503a16ed32106260b72243c1f500ae486a200c21504be121c26c846d0d021a1c013837f070636e40fe840110de080418f8d7917da0bccadc4487842a097c26c8df70f9636e2200c6792ad9085612f8401042a121c32b83fd0e4a18ac34380270fba1e6c42b91810f9a22d42c2846d12aa07f46058c090eb62294016960f28621b2c5ec82511a7d22d61fe862b00661a1c0ca88b503fa1a3c483912d13c6373c32794b32c2a4bcc6cc49e38d0e00b4a1881551bf2193c5ee48b5804e36b46d98dbb116a0c2c6ab47cd84be0ff410a84010e4a195c243879b10ae46043e687c71b5a4b9c6d947cd84be10043e6495587fa18ac343837f1b5a00b4b0794311a52128c8ae817690af195c39286a70c561a1c013890912361a3ca0781fd13c6365a3cdc3fd0c561a1c685879b12121a3c3e387c10f96346cb338d128f3734341fe862b0d0e009c8c0960f19fe4d543e5879a88030854243865707fa1c94353862b0d0e009c42b8909120e46048968919035e27c42008d0d1a36583c9828cff12aa340a4f8c02713c74bac9b74401835e46041fe862b0d0e009c20080251b32369cb0793051a4e35544aac2512935100632b840103ea015c0e882eb23020ff4343893d2a7251c46e84857835e0fcc1fe86870fc616ec2da8195127a25543e28857241e587cb2f8d9f281e1e6c97649559a363864a07965f1b4d24f60d786812c721efc3ad964a90af59946fd4215890e0ff4392862b00661a1c6e18d0f10ae24f48c08909281e366cb2f8214927b1a1c013960f1a5a094498592811bbe0b549828d5a90af053c6d7448780660c0c42584871bae215c3e58dae90af00cc10b87c51bbd212e01f86fd004e16ec49e4303804e0c0a3cdcd1308da58ba300c909230251c2200c4db1a810ff601983fd2aea376a1fed62b07fa55d46ff43fdaaea10041fe44719c161ee4b0f8002880355d4b318e0e87fb37d43e28ce71c150c0e2388cec85a727c4b0a425f80663754b158de7019e00cc6ea962b1bce0fcc3f185bb0b6a0654327920f035e57f20ddc7e30fba4a12067cded0f721f146f7961f1bc900ce18195cb04be100406782d31bce105c0dd8ded0d7600cc013963d10960b54b1840338472100418180cf05a6379c31786871bd200cc6f586a70e4a094469784ab016745f4b074033819e0c0c01982511a5d00ce06783031bd208e420082d31bce18bc12f84170d0e009c2dd80330956)))) (q (q (ReplayFast.packedGroup 6 0x6fe3ee87df1b821d6cb2241b9804e00cc46d942d012a01ecabe86550d0e58ac335866d0ce21d640dc8d0b1b5e36dc6d98db91b7e365c1f586a70c0a06444628dbb0c661d7c98a41b987060dfc336867106421f7c0dd81bf03722fb436b833505122fda0ddc5b90af6342468e8d0f1a260bc42ab8c98837319c433681f11b3e1f0c6d441639c0636d4071c7c91be501ee03d8027006609541bc8383299901ee02680332afa009c12a82d700f619ec07192150066598cabe807b0cf6387c49e80e3806655f403d867101c501ee03d80270066095416b816301c606e423c96630376025469041bb806601ec0b180e30b0a0134abe83f90376229433f41bb804e00cc12a82d700f6058c07181b92cc636ac0b180e30e8e009c01984790d0e07d4604893d2cc106e6026921482c700cc23f93732c25038e01380330ca246bc0268de71ac2593c0a18d1480f700cc026957d0cda01ec6f396631c0d01ee0138033284e55f4339867900f6598c6d58e17032200cc23c841d004e095416b957d0caa236c11c80e3006611e401386870fba302c0fa86e681c7128c6f18e1b1c1e0fac31686a70d9e559c489407b804e00cc99c804d04aa236c3ee87df2c2616740dc882b1be1013601984f1009a01ec240961280f700ccabe807b0cf213c418940b39bea02463e58db680f701ec048956b00f6553c048c04d0066194401385b50b72085c0dd407b809a00cc0598483004e01eca138dfe809b009c019809100f60134a138dda809b038c27880332c26119c02640e3812201ec019865107e2009c3f185bb0b6a0654a138ddb1b6e58ac90780e2812301ec019957d004e4ce4a138d171a6e02446db81631c124e5cb2181f11bfe19c46d141639b6e19ac33980e390ba37fa048c0270066509c03d8651235e050c6b1407b89e200ccabe807b2c561e2a03dc03309e2584c2da86fb006613c403d961304be0b4c02680912afa1f743ef882b01c619cc0b142d38fba1f7c240882b1a41097e013803304aa4ce4278939d2c26236c14b825f0b3a58da12fc0270066236c14b809109e21ae42dd85b505a61e6412f42d389e200cc048957d05a60c4e33993a2860716d4ad542d380660244abe865107e21f840ca942b0cfd058eafb8e06812300cc278961300f619441f887e30b7616d40ca920f08ce11ac689804d2ad6345203dc6b909e200ccabe802711b616d403d81630122584c14b8691092619d412fd5ab0eb907f66998d3d0f8234a2048c16300f613c4019957d2c2601340488727037e124c33a81ae837f19ac3368e131bee1f0c6dc409182c600cc278804d004e584c048957d0ca20fc40ca81bf2c5619ac07141bf80f61f8c2dd85b5092652cc9078bf31c09024627880910d02058c03d84f1006655f42138492809b00cc328804d004e16d42dc81be837746bc2a6416389e200ccabe80270fba1f7c059847f02c619dc0dd9339285e1674415825f03fa5904703425f8e56381a0fecc13095234fa0ddc03302c619441f887e1032a50aa0dcd39d052e58da0d7c72b0e4e38020b1c0330166119c071c4f1274502ce2788091ac2600ce01380e309e200cc048936f00f20c0a048c0b3006658ac04880e30d0e058c6e48da1005a18d4252805723fa22ec46088a710a606bc04281f11b6a1f743ef85070a12179c3918e0707ca20c20d7c0332c56024407184f12b9603ac0788d4b22ba34ca0b1c0b30122038c27895cb0d0e009c3f187df0e5618ac0b18d9903ea503c243890704c644b40d784a91a564d548ae86091a8a00946e687210e8a374a0d7c0332c56024403d80e309e2572c3438027180612542c292ec82c7038c059872b00660244343962523022424a07816303fa58746cb41638d0e024405980e30e5658948c08909281e129427895cb004e304c94e86571b561d146d240b3806658ac1f9809101c613c4ae58687004e1f8c3f0819501660b4c6e58dff005a129c69b804502c6382433a86270c9e382c0d78da303ea015c8ae82511a9a06e40758085109a460498287c71ac60b546db41af85a600cc0b18e09004e01e48f2416385a6038c01981631b46009c9b786fd09e20b720b1c2d301c602cc6e584a71a6e00ccb158dff012200b427895cb0d0e07d4285915d1a9902ce07184f12b9602cc35d8dca816700ccb1580e309e2572c0598091005a01ec019962b01c613c40b184952b96009c3ef91e9116e44b40d78c1705a606bc01980910376368c32e805703a20bac3c98d7b000506ee01981952966193c23841af8066024407184f12b9607f435d8db7035e11c20b1c0332c56024407184f12b961a1c01385bb18061aec6ff81f51b464dbc03c91e504f613aa019c0e309e2572c01981630d76376a0b1c0331b86058c6ec862f01c613c4048807b091e0fa4ae58687004e16ec3ee84a52c4a334c52c8c03116e07f40fa8daf1b3606bc3cc8ddf1bba1a9c32b956682c702440198dc3005a038c27895cb0d0e009c0ca864502c6376c31a84a523fa22ec48a825f04720c4c6ee81bb0e46482a189c72725c9097e0198dc301c6058c6ed84a5012200b4343863523fa22dc896864507d2009c3f187e1032a0ffc97780110c4e19b433883131bc2366c6ef92f305ae36ba0ddc7e30fc219ac3138a7b0e7a378a0b1c0332c56038c27895cb13ba1d246f14091812200ccb158d0f02c6) (q (ReplayFast.packedGroup 6 0x4dac2878513228a12342a9949726e61bba285d1592731007e00f81bd0e96174c2f492870e8a17a213cc2790a151d2e2f4801f037a1b9c395c82922bd1b9e373872b136d1d0e2ce80908dcf061c0be8964803f4ebc37385e90022007c3a18297018d1d0e98e86368e77150416f46e78bd20fd41f886e70a221272373c73b0bd1125624a8a99141a1b2454045e98bd21b9c31b81bd0b9a0b5a2f4c5e90dcd1cb610d854127b11cae0bd897c8ddf35f4aa046e78c3a185c8c587208d7f1bbc8b34637831218da34ec1491e7d1a461c893be8c43112474c45e98bb20b5a23ace6529810b261a983e6837b1b9c52585e9138e1a7431081bd0d7e207c5498a9107ea0fc4a3385d92b36289c2c2877306920e5c164894b11ba1fa42d085c70d7211d453a9137146a146c9f6859e85931a7454886e7149617a44e39467144e0e5c1a487730bb21884acd8585037a1afc40f8a930d22225442182c90f9e0aa43c88a3527da2a12310c60f0c421beea3387868d7f17a44e385d90d3a06f416b882a8d3b1b9c52585e9138e189401080110fba177c1e2955e837b1b9c52585e9138e06f48b7869d0d7d06f63738a4b0032004454886bf0532264c4f3808b00fe185c3738a4b0bd2271c14880190532078c00882970c1e06f44f38a05132628641fa83f127a6514453a874d0eb244da374c7870ee6444a373c18713251b5610d87510ff91b3e2ef83b1273652fc366c6e528c9193e32794871d191afe12189928d772094328c6e527990fde3ee83f507ee1942348c5e9138e264c2ec86908d3b004400f820b104a031c372939a8d2304140c381690746292a343c3b102d9182e1cf860a8ca3175c2de464fa916112422a90368c7320cc121463586760714807463387224d82317c7dd0bbe4512305c2ad06a60b8a300c2ad06a617ae1e0831e8a87150c0bf85e982f6264a2a1c9c703122592245c68b183d09e68a2959b07e2374c0138d95007218e41f98de306f21f7c1c186170042006431083f70aa2150c15c82e1022617a421a859926a61eb445b88c11c3e47e413c8931034a35fcb1c812d0622122c6d581ed1a4117a63ef86170c4217ac53885e90b2e1eb4b0c8a608bd70fcc6f183f11ba60064008843b2c16490c70345e9937605fc53245438a8617a42cc8533144517a63ef8a2f0c2e18843d696191449150e0138d9507e2374c31c83f31bc61f7c30b8021003218841608dc10a8610d42cc93530f5a22dc70f91f9126235fc09683111fe636aa2a1c7dd0a661dcc536453387e6378c1f8801900220234b05450b87ea0fdc70d85bc8a1353a42b044c1a39a17b2048c5cd0bf2145c04886170c1e130434c45078e425572260c5132491123652e8a690c3a183c1fa83f714da1bc43628e0f0b7911fe06086f281231234048847e891b0fcc1f88513091911fe12f8983030e28f2048c25f0c2e183c00c801108fe02444148299052e0a442ff81bd03c6147c4ed808f194d02467ff809108cf173c9e74091a492119c413847f0a26024224ac49514f61b2c50444958d8a1b1c50040918c3a183c378825f14d229b452e86c51bea02446ff447fa4920f9424a851304be004428b8a6924b617ec2e885d30b9e11fc53692331376297436280a91e31125612f8513130511fe30e860f098211fa241c5d30bf5097e0088435003202341f883f30906122421a86170c1e1a641f883f30906097c244875527f51226953844708ba114c83c448384be120c283875509121252283c3f107e64fea244c3f307e2122423dc439088a3a7212fc25f08f512f601c86e8892b0fcc1f892c68907183c30b843509060fc41f992fb0d323b0a241c60f0c2e10d41f984950872120a24ac3f107e610d430b860f1d2e3a6c22286991d39122674b848788a23aaa241c4510d323aaa23fc5d10de111ee1f983f108f63a6c75484371d6911ee1f983f108f6110c227907688f70fcc1f89083087a42b223ad59520d111c61e7817688db1e44001446787ea0fdc2f985bc880344bc237425f84be0fcc1f88400884f1154a8a440188023a5c21f8e988803112c21c8ea684bf114c12f43ff855a0e9c9ba43138b96233ca0d430b908a1cb216bc7df2289097e1f983f108b2111c83a402d88b618bc01691fd243a014a12ac489271d021630486130de9014e02980eb08b602120dfc6310d1d058e1cd86c70b861fb2071c3a328c501ee25e85430a661d3c3f88590809b17442f440338cf2250a013c07b009a038c6f280332afa009c12a81bf1b620b5c6f687c50f76058a0dfc7c30f96058e6f7866d1bcd038e013803304aa194407182d702c60c4c0df841d03fe2d7410b874b0d4106fe01980e302c6009c12a82d7061611f412f803308f60c4c0b18b5d037d0ff62ac8d7e8627009c019825501c60c2c16b81630a1e107423d847d04be1f2c169c14f1a29097e6ab814b1a15085e6e081bf8f96381a0b1c1630a1e06fa0b1c07b02c506fe01380e3061601ec019825505ae36cc20e847d27fe344a0b1cb5d1bf9038e013803300f6038c32891af0b6a16e42a640e380f600cc0b1847b01c658a46da40e38066058c23d807b037201ec07141b98f8e107c6fc40e381c6380a0b1c03300f610740dc8163037e57cc013809500f6097c690875b042d097e0aa959c842f00ccabe867b0ce6009c3438d092ca634640f987251811) (ReplayFast.packedGroup 6 0x112491586431c0d18163f087df2a6913a63028e1f09d254e46f144e98c0a387c6d58dc1004e36542618d2103ee1f8c2dd87df082e19a43a988791e2e4d341318d7f00de35441348e170ce61c843a384e88ea736ac33486051c3e37040138d95098634840fb802b0fc21f7c8d181551bfa1d4c70d846f10d244b478b934d1afe01bc2b98d510f6e09a43398e168ea714f4a7d8dd3106e381a302cdab00a237040138d95098634840fb802b05e2230c439887910d623242378e1b0ea601dc6f1860525891d4e6e084c31a421d3609e8d7e8c0b3484302960b0a7a37f23a5c7e106fe1f7c1c18321063e19b4994473b804e1f841bc87dd07061cecacf47438e7649a2317c0271b2a0b0415f8e1b0a8235a230bc011032e1f8c3f084450872381c6e986710c86189a307c0271b2a10fc22284391be2381c6e99237281634fc0d18e0e8987370431782211c0e1d0c307862f0442381c2618dab0c2e37040138d9506fe0e0c2a98d691fca21a489688591afe47cc00680411ba610ec6f18f450ae20c84096460f8c5e088470384c31b56183c30b8dc1004e365403680691bc635fc21d84450126374c6fe887310d63f94377c53f1ad118be1bf96010c1e37040138d9506f216d41c193170c5e023a261c60f1b82009c6ca83790b6a0e0cac38207098618be69f803d1ad20b7c0b682bf02ba2d5a307c60f1b82009c6ca83850b760de42da838303d2083ca7e81eb1ad20b7c6d582bf2b0e01ac9e28d3f23be383c13084cf1fe2374a30bc60f1b82009c6ca862f03d253f40f58dab2b0e01ac9e291df0c2d18be6e080271b2a0de41c1862f1b56081c261803d1ad20b7c42a462f8c1e18bc7038221271d18be6e0862f0e85197e01e91f28c5f009c6ca8dc10fc20de43ee87df070618bc6b482df1fca21a489688590f8e35fc70d95f70ae649a431bc6090f5918be6e0803d0aa647cc0368d7f25f2378a307cdc1004e18bc31b94fd1c0e57dc0088df10fc61f843778dab032e561c96a867b0c4e34fc3078e170c92195c394865f1ba51bbe37787438f9637f2377c0271b2a18c47a28de32662385c373c67322ad18de008862f1b82009c6ca87e30fc216d42dc82210dce36ac0f589d90dde18dc70f866d0c4e19047eb46379b56370431b8de30dde3f7c70f46ef86fe0e0c3c4832123ed1b9eac393c50c1d18de6e0837f07061c5c7a28d7f0646387c1798bec8c5f37c46e080271b2a16ec1bf85b5070618bc6d581eb0c6e08843738dd3089610dc6fe8de30e2e3d149c38d7f0646387c70784c905e612945f746e79be218bc31b82211b82009c6ca8dab03d601043738dfd087e4d5c6f146e78c8637040138d9506f20dfc1c1853f0a7a4abc98682df1f0235fc1918e1f05e62f8231bce070882115c6f18dfd1e8a57da317cdf106fe0e0c96a82070c5e381c2208457089a378c6fe8dd3255e0802317c5bb107613aa107c0271b2a18bc6e094fd03ee07ac6908dab007a083a317c1e9004e365404a8d2103f607b470386259b563c84ad9461d83d2009c6ca9373012a381c0fd8d208c2f374c70780271b2a0e142dd83790b6a34fc13084cf047633ba307ce0f1be2009c6ca83850b760de42da84cd1a7e0984254823b187517a607e914706e605a2299cd870af213b2260c5250b2e152223fc71325d10fde3ee838687e70f1c40a42d7873a02b43f741bd8dee192426540918fba1f7c416401fa3e238fc0978e5280330d241a78be280230fcc0de83f70ba6024400c8011003e45143a1808d05ae260a00fc3f3037a0fdc2e98091030e45142ce83f3037a024400f80190022023451e82d785ae17d429943f7803e1b9a1f9c01f275d0fc66bf855d1c3d0b5e1f983f10bd1097e2da85fc80430f34409401f87ee11fc0de801f0bb218da00fc6170c5e130430e860f0de2097c4b88999133e0f1400f86250042004416b89a50e023824aaf425f8512097a317c25f08fe06f406086368c2f11fc0c481bc8b0f0d4c8d845438bc64dc2260c29704bd12562609376890b206c7e9425f84be11fc2a143f58fb60e1a12fc5d904be451213cc8dd0b0e253a12fc01f07e64e8c3ee87df08fe121413c825f037a0fd4278850d13fa29b45388a690bc61b1c917918b14250fd63ee87df08fe121430e860f0de612541fa44858a2a144413c825f0fba29b44fe861d0c1e1be452e86cb0eb90fd64158e0e84f316d430b862f07ea1214a48875904ea09e21fac74b0c5e16d43ee83f507e21d343a984cf0dde56223a9c61d0c1e1d4c37946ef86f216d423f81bd07e600641f881690aa61bbc0c489828e9b1d34317874b0fba1874307851b0de658fa3a6c62f0e9614341fa83f10e9616d435c84cf2b120de400c874d0aa605a23a6c3f10e9618bc3ee83f30dde27f453686c70a2229a23a5c74b0c5e1f7430e860f07e600441f886f90e9a1d743ac82990a2a52bc3778a5d13fa1b2c536475d8eb6383a3a6c61d0fba183c37c84952c7d1d2e00f89108c5f007c9d2447f803e0fcc1fa809108fe17d4273447f803e02441f983f508fe17bc273448d8882116c74b447f88fe145c24645e9ac763754687844f1b8511fe23f80910c2e006400882790b3a09d404685e9137605ec4c145e987e60fc43779144891b007c9b5447f8c3a183c943848d0c5e11fc378448da7824a1c1d181690122007c1f9801907e2))) (q (ReplayFast.packedGroup 6 0x76e9578d2108860c720e7ce1f039e018c03c8e07005a378c03881db1afe0bcc6fe83f104463484b0581310ddd0fc6038802d1bc601e47038063039e387c0ed82f31bfa0dfc1c1879317e20ca43388375a6f6083a179cd7f1c3e0dfc1c184470c2e34846d5832904460be45f841db80c601e4703802d1bc601c47908dab0f264544439886b03b637f4223860f1a41076e03180791c0e00b46f1807103b6083e1ba960a83b7009c1078d94839f018c03c8e07005a378c03880271b2a15540e78dab041a387c2ab879d03b637f48a8822310e6582c435820f8a7a14fc70d80351ad108363f087df0cda1eb20edc0791c0e1a840168de300c615542ab8dfd0b3e145c6f893a3086e19ac9bd8dd2839f1554790962107e1018e03c8e0700e21f7c0318555039e36ac10696212c3230320e7c07100f2381c10f801100f2381c0e78e170cd6018c2aa802d1bc6009c6ca87e30fc21f7c4ec8c0d0c4e18a43218dd3254221cc8a882eb0f3a1edc70f41cf80f2381c0168de30dfa03c4179922881e301e4703821f00e1018e03c8e07005a378c03880f1041e385c3308063119621ec0ed8dab00ca073c10f82f384c616ec3ef86d70eb2139a0edc5b903b5018e49784211b56018c7908d7e841f004407880791c0e00b46f18071004e36543f187e10b7219ac10f89d90c4e18a43218dd3254223144978dab03b73c84b2f858281e301e47038071043e301203cc0791bfa0bcc03880271b2a03c40f781fb1b5622e469040f1805a378c03c8dfd088a01c43ef965f1b56455c30480f10f620bac18a83fd239103c60168de301e2385c03c8dfd088a009c6ca865b00e216e42aa857d125e46dc0ed802b1a4103c60168de300f237f43f087df0b7203c46d591a500f20bcc6fe40f185e6009c6ca81ef088a1b9a03cc07909d2348203cc07101e2597c6d58079005a378c32d80271b2a0dfc3ef802b0892455c30486731c2e076cb2d941083b7009c6ca87e30fba2314464886b121a24a40df82390e461c943798e0e81e301e40168de300e216e470f84e91a4211240788d7f0b06157449c8c05040a36aa078c02d1bc613a46908449004e36540158e1f00f2196c318868107d6063c3ee87df01e236acb0b81bf2c72083c39182eb03b645448e48e0f10e621ec3c8878d10d6181c66f86c11251083e0168de30892009c6ca802b0cb618c43ef820f0c0a1e5c261941123f647d2302d1c90f22327a261c2390d0258e422480271b2a00ac32d863107d6063c3ee87970f1e504446288c910d64c5448681a50d8206fc15c8e0f0e46463a107c7dd0fbe337c3c98c9c83b7009c6ca87e30fba55ec11c853d107e374a078c02d1bc601c43ef8311040a1124606879317d901e603880271b2a07ec261402d80e2009c6ca85bb0b7201e401680f11c0e07bc0fd8dab1a424b548e88f850cfa47042bf861d09d503c6016820f03d216d42dc866f252615442da85b926f61532016c07103b637f401680f11c0e19bc38b853f26f635fc6b482230262348210bc64d296503c60ed8dfd005a01e470f853d2c0d00b61bf802d09b605da016cdf109d2348410b8dd300f2387c3f187dd01e234fc01686051806129470782590df24e1c31746059be2085c2748d2101e234fc01680271b2a374c31e803900f2387c3f185bb0b6a1f7425184c904b24e1c703865922e21ee4391957b1c3500b62748d21042e009c6ca8dd30c7a00e403c8e1f00e2081410f8dab1c0e199c30284a3005a45c46a8872909ca385a302c0791c3e01c41028dab0cce087c70382171ba61f8c3ee8605094a383c12c86f90c5f191cb1c4605804e365431e80390fba45d4669917104721c8c36386f71c1d03c66f88dd30b7616d405280f1094e132c59644e9a57e01c210bcdd300e2085c703845509874afc69042179ba6076c6fe8071042e3484227831da6e637c210bc66f00e216d42dc806d04464ab496f41db83b6374c03c8e1f00e21efc703821708a64c6c6904217802201e470f87bf1c0e19bc03887e30fc2085c313821f13b1085e32087bb1c35076e03c81db0cde085a179c7bf1c3d085e10b8e1e83b701e470f81db042f1efc70341db8022161403887e30fc2190c3139107289a076c45f93070a22088c6f884591a41076e2c98a6282574c1c949854880f3118cad9407180e2370403c94fb1c3e1ef43e18e1b0e7637f203ccdc1004e1f841bc87dd0fbe0e0c70382170f8e57dc6fe8e1b0f5e18243a1407180f204ac6f191d100e2381c10b95f70ade37f2038c079032e04ac6f194b30cfa01c46e080271b2a130c69081f700560dfc1c186410c86386c6e9846f10da468c9738dfd10a25354191412b802201e40cb87e30fc204ac70386710c4e0824179412b9b82130c690874d00f20c74afb407985d637040138d95098634840fb802b06fe1f7c1c18dab06420c7c2318de322a221cc435846f02aa386c6fe862f0ae6069497086311c0d01c66e080271b2a130c69081f700560dfc3ef838300f20bac0ed80711b560c7c09580771bc64544439886b08de055470d8dfd25c218bcac98e0680e30dfc03842f39b82009c6ca84c31a4207dc1bc83830c82190c92c8e1b2c160b045f241db86fe0e0c1908075064501e66e080271b2a130c69081f70fc61f842dc84e900f201d46f18d7f0c0a387c2c182f30aba2fc464c81db2c16) (q (ReplayFast.packedGroup 6 0x151c6a189091a5236b48c0886b00864cb202cc0b30b7616d40dc87cb0a8e37946e384c900b1073601687dd0fbe20ac01886810002009c0dd822500a630240e387dd18161f8c2da85f90a1e300c36280b30de239e43238fc8838f00c43408001004e06ec1128053038d06fe32e81bf120e47e4896863100ba08540e88db905e20bbc1fd8e131af2118c6ee4053804e07340298d82839b009c0fc81f31b01071e1bc838305be2f940e38054837700c4000802706f216d43ee83830b7206ecad9865f05be06f4af941c78fc216d43ee85b90f0e19342a541bda4ce152a0ddc0012c1200c2029c1f903de365a018c02d00621d5c02980f584421a82067cdb3058237e203cc38306fe0c846d98d9f00f237ea038c071019e309c3628c2a819f1b2c3638c8080e3320c61686c91915014e018802d0eae000402980710d41024668e80271a0e342c1bf83831a120c8403cc1eb280901c60388d131a161d5c01387e106f20dfc3ee8383041201e468d959f04ea0b7c336866f0a8e0c84b0281ba80f3344c3e48d0a80e3342c966873b0412346c3a594fb0f7a3472029c031005a1d5c00087e30fba4b340f4820900e25244048874b0e760a4ca7d805300f236ec6d38e191bda382c17880f516322c6c3638ad680f31cec03c80cf029e36fa067c02b0f7a365c6d880f5026e35b438b88711b5d01e60138d831b221ef46c94071800205440a78db280b312946014055804e01546c18d910586354a02ad21105820b146ab40538c7e1d243794031800236d4169800100623fa40138d8b1b6a36840f591f3001a00f40208d611b924d44434912d23f2014ca7a80551c0a230c032805d0f8637646a5919b1be501562aa84630ae637646f98439125d014e6da80271b1636840f5837f07060bac190915108c63762018c0011aee04e46da40058b7616d42dc944f08a234aa000c02d07ba00b401387df00e20004318862b039e50646c64001800200b403c81db019e01c402a8053000a0bac013805900622424483886b23f20f940e381bd1b25071e01387df2a721ec42aa892f1b0a06f6015919f034900c632e87dd0fbe00c202cc071005a01e40ed80cf0002015402980050cba1f743ef8059121200c6018868e80b3071c0de8071005a01e40ed80cf0002015402980050cba064402c9314838f01e406780710002015402987df0f2629ba0dec07900e2000402a878f00a50166016807903b6033c038800100aa014c00282f505ee0cac3ea87dd0fbe1e4c66f8c0d07ca32d41c883d9115a22bc88d8059187e0a1c14a8c6119ba08b437f8cfd0cc9016611586c128ae1992002c2eb00aa009c3ee87df1b0236746d2818f0c6200ac39481cd0cae0f940df800500b224244858d9b10d6229ca9c89291b5208e43c793150d4e368c3a886f71062128c2f3850480ab009c0fa81fb1b01014e0008071019e00b403c81db004e1f743ef80531b1e36941f2865d00ae0744896882d120e1c8c0df4053800201c4067802d004e1f743ef865700a6015c0e881c7225a01f448383e50e52503c41687511b19014e03886570002033c03c802d004e1f8c2dd85b50fba36046ce802b0e5206fc484890d10d64a6449480530472073402a8d6b041e349c0d181bd1b45083e00880791a8200b41f28d9d0002033c1bc85b5013203d4588897f163e55c489a804302d107360138d810056195c39481bf26fa24320e3c65703a244b448387dd0fbe06fc018c72328510006008820f00e2033c016807903b60cac01387d51a22342468c8d0719f60f940c8865d0e5218c40f781bf266224244838d0f230221ac8968919042a34040398031014a026416e8005000201840d289291a0a0e4c11c84631a3a071c0e6826705e6098c15081290ea210cc68b8619256e4acc0238d0c85e71f543ef8c9f191a200438183d9262a22b43b08664838f0e4c0028191038e0bdc15482f32cba1c12179c6a90d4e239216ec0271a0e07bc32e81bf121221ac01880991216229c483912d1a22074417595391a3a4a2c68283e50b6a1f743ef882d24aa179c2fc85050ae2128c1b0829529e100c60138d070fc616ec2da87dd19fe00c40d189291a2e08e40dec751037a1bca10ac26900ba486a107c37f236e05d2038c0711bce00b403c8da1019e0f940138d8b0122495439185e7257e345407a8057273e4a7c42740cf80e2033c6f3820f257e345422791c31b91083e6f38df30896116448f8dc91a2a01b4020913a819f00b406783e50605033e95f80cf0a7a0836106845b089a3432106cc291a21033e909821508b6033a0edc3e50e8a02420e7c0270c6218b46c8412ba64e116c22e8de480f301e41bf817706fe0a0c188817481e3578c9fe4079840a4e8c16e936e80e301c433785b50b7201e410f812a80f31c5cad94071805a087c350873d0eaa4e8a031c66900ca501a016c02d00f2381c03880271b2a13a469081ed0c4900b603180791c0e00b46f180710fbe16e407881cf03b637f4223843f1a4237c4111931f098e1a8497f851d0af6162c67841db80e201e4703821f00f2381c038802d1bc6018c0e786430fbe16e49868e1f03b635fc2c1855d1831073e6e98437087237c49b98dfc81e3018c03c8e07005a378c03885b9039e19b4a7d820d062a15f40788374839f018c03c8e07005a378c03885b9039e15ec2c180f1041e) (ReplayFast.packedGroup 6 0x4552210c5cf08411b4e0a28e388da31b440a3815102a638fa368c6d11d16051472346d1829e050c7a546c18d821b4409b81431e7d1b463608e47025e396a360c14702a204ec71c46b7829e04dc7c646ad929a254444288492b220db41ec46a992f205f44b0468f830e05ec4d9467d832e066c93c4667879e0a82332c9cd0d8e26a22f5c197033617aa32ec65d0cca3d842278f568ccb10f42218f588cbb390c72084371c89196e007801d243252fc0634659935202ac4de46578a2617da326c7dd07624552318c00f003a030c94a80c68c5f1844311862f0fba1bea317c611001e066400b819b003a083c1c383b124d118b64fa8773141518ae3a894c08c4f0aa4ae646258da2204c1b9837d230616cc35b461d8372471230bc0ab01522dea307cb4f0f262c5a303c60720ba1eec83346078f7a1f0c87b4605a9462b7457186c515c916e62dc8e591f16052479e45b98b72391409e8f488b7304cc0988e888b5b11ec74b4505884a50d2274c3c512ce57d492d87dd074a4f0441383e711da0fd2263c3d323aa06ec24c914689870f3c17a44b3871654b2019c0331021108628785fc883f0e8c2e9821907ba05a21fec17712ce04aa1fdc7a50f3e00c21f8d4f5001a47ca1eed5f505a6496a1c2c3c52bad0dd6212857c863b1264a814311a3aa0c0e26e80ca85ef20841e3881085eb05dc008817485e71744408803310250bc63b9834304d90b7638d871900610976125825d070d0b4e04c804300210b360bb837302d50b0e2e883b102d208649fa817702ea026400840338ce6460c356803284fb38d479942758fbe0f4c8a34267881202f4265422b8eaa1a82014c7b319c21eb2008c0110051085e00894b4842b0044634420f802231fa106c0110b59080600894a683ff0044ab841f5802257220f1c0112a31076e00892ba839f0044a1541cd8022541a0e3c01129a506fe008951c8377004493140d9802203620dcc01128e504ae008946281e300449f940e380224fba067c0110da502ce008877a812300448c8407b80224aca02dc0112461016600891d880ab004425940338022473a018c0110c4d008e0088022805b20ac1214005808201b42358433287e1052000c02d000200c4002803300b2598c0298681004e16ec1bc837f0fbe0e0c02d807b08c653542b883210cea13ac8cd8225041a14fc16f853d00aa2f840488be917ce116c3ce8dee80f7016c1bf8383063e35ec03d853d016637bc2268dd0816702cc22695fa816714f4afc407b80b60dfc1c1831f1af6556a02dc38324261a04078853d00820dfc8f9831f2ab61f7c03d805b012901ee8c387b080b71f743ef882b0532495202cc033000a00c43408001005a009c2dd87e106f20dfc2da838302ee05d402c822526ca197c0b5805b00f20a64146829300f60c849f692c32cc6139a03dc02707060de416f87e30fba01ec5dc8b91173a2edc5b7805506621b1cabd8db680f70dfc0bb80cd0faa1f743ef815902f62cd45998aef166e2b6c5808b11073a1c041df82cc80f344d458f817b1749016e23183212335016600080310066014c4ec837f12ce05dc02c8bf700b62d6c0bd8ac480b700440714059830e2b12019c05b000201ec03c8059005a00c400280332b66588caad4033804e0e0c1bc82df00661f841bf87dd2cc61e1c30480b303d252a40ba40b3804e0dfc4b381e70166360c3e08d92816702cc6d88d1102923572059c0b31b5e343c0a48d5a816702ccb198d1c8167196c015894880f70004018800500b215041bf896703ce556a03cc02d000200c4002803300b6598c9094059805a0004002803304fa09eca064033870647442b7837f0cfa5354191852f04021f743ef828d051e20b2002c03100021f8c02c8197000a57ccb04803300f1001602c8031000200146d980792be6118c6ba813d00b6344a002c0590062000400280798fc21f7c2dc91a52be500160188001004e00143e58d82800b01640028031000200b40cb94b300b61f2c3148dad1a1600e40fd807900f61d443ad87451b6e36c46dc84a50cae45c203dc03900f218a43ee8cdb2a3e36e432b87c5253a45c46dd89090c8e21ac6db86cb286501e6391951f1b721c943e28db70c8e36ea002c00100620164002876d2c1100160cb80051b66580c6dd8451296619346d640058f9601ec03c8197004e36246fc81f9016657fcae3867d296613643238df71bea195c39286a7019e246c43581a32b0e0012067c06b0e0e098c10381e2816700440cb87e30fc21934313867b2be501ee0cb845d089211546fc8dd7042e371a03cc1971a26346c22284511a1e085c686405980621a04000802d004e0e141bc838300a606ec1128059025602cc0678079037e341c6898d1b08a23434326854700f607fc16f8d031a2e33fc13081b8837f009c1c285bb06f216d41c185b908ba11546c48df91b8e19342a3807b03fe0b7c6af8df504c2513c0dcc2bf04762f5a067cdb308ba342a059cd0908ba367a03cc02707060de43b682e10d020894029837f00f2341c68982c1088a02446878463063e34141778be080f3009c1c183790eda0b84029845d089236246eb802b019e11bc03c886908c644b442c8d7480b300c43408001004e06ec1128053005a071c0e687230ea21d6c3a280b30c5601646d98d831a16365c6d88db9083e06fc02b940f10ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x475495e827f062a472a107c99507aa1aa4a33820e83330d6c4ca818507ee06640cd81950d5252ac35489790c22188c4b987870dce083c1a18dbb0f15083e4b9899b0c5657b42e3865b12d506661ad8995030a266c1fb89790c3e18440078199002e00741b983790bd61bcc4b582a10d8e1aa4107897307ae25d41da840687af25cc4bc899b0cfa101c1eb862f0dce419a2f5c3f7075a1aa21fbc35b132a06141fb83e307be17ac4b9850712d218cc144896d0d9a1f2c4d046cd8c3e18640cb87ff0e421c048aa8651907e36e40f58da48c6726544cd861f0c221bcc4b586c7033e212c8aa4507932a06144cd861f0c321844146829312da1bcc4b586c70f96455428389a08bd70f7c1f18995030a266c30f86190c22065c0078199002e00742f586f312d61b1c3e582151342212c6db8da303d625a4146850712d917ae1ef83e3132a187c30c800f0332005c00e8293051225b43e589a10e421c042f58db9042917ae4b689690336065416f89950c3e18643ff87010e4218cc0e281eb03e225d473888510bd518ce0cb800f0332005c00e8da504290fde1fb839f2a410fde1ad8995030a266c30f861107ee25a414986f312d61b1c30886230f0e1b9c88943f792e60d6c4ca86190c2207a434d868b068e41921adc18506b60a6414b896912d60fdc3198973033e25cc3088623032a1e1c37383471fb518ce1fb835b053225a40cb800f002e065431987570116329a319c35b073e54841fbc35b052e25ac14c8969052225b40cb83db07c20f941fb819f12e60d4c4ba81c51b5645521fbc83b22a90d6e0c2835b12da0a3c4b489790e9a25e41a6899b07224f744d083070ec2262a1adc18513360fdc14a896b12f20e4430c80170f9a0d3c90188af22364e644c28421093214441ad87610a321d14632462b933625cc373857f868618ca1fbc1850d5225e41db8263133625a414d80c1130a171c4cd834d0c66519c373435b89324af41e9862b0e32551a130c199032a0eb41304185830a1b3414c86cd0dc21f3219fc5250b2e15fa0c2c3f706b625a40078195003a1b3436b89790ca20ebc1d583b112d6030c4b98961067e067c7748185015a263c4c288230dc519463ee915506b61b5c4bc83f712d20f3c39d83cb12da25d40e28975134218640cb8623069a1ebc3c9900e87ef06640cd8651074a0f6c1fb46518d9a1b841ad89790ca21e6c4b046518d9a007432893d90daa0b641b148b9879e1efa45ac4131cd1229e2ed87fc914b166c2fc431b8f224c442c78a72862f0c6c18b838682070acc08148758a4e46a23a1d3d90e8615048dd48718b861dcc90088dc90df4e54207955e90db0d243b98f390fd121761d893a890b3105425dc4bb096a485a42bc00d001204b242acf4b02623a2a429c5e52a4d1c662ea871884bb009c12e42678bba099a16bc5c905ad11ee223847a884f11342134477866211da32bc5cd0cad189640b862490a300f49a7464d8b2e3faa161c64d0585161e1e08586898317342604255844209520d3c63d034d213e3209268909b1b6c9c6484b804e363241fc0271b1d20ee0138d9490630e4ca4c4801866656923fac967293d1fbe1dd8c2281730f2c05c47ed8d4a53c223fc51108fd1fa61c995da83eb0f340fa47d5867a428a3b5c3af2989071e0cd81c6837f0f340df4033874a0f1c01942b5856a1daa1bac5250b320dd2019c81b00661212179c81905e51f363a689790312291a3e5c19903361f7c1e383868f7f1f74aea43d187a20e1a3cdc185131d1b361ad86d70d521b5c1ad897922de0ec432689950c3e186431183cf07960f4c4b689750e42268438087af066e1e4c83695eb0f7d196e060898486b71e6c32683cb0cb61b5c3e68a470f3619343e58a1d0d9a255c1e783d3141e29542a18a4d23c60d6a3e5d4670f351b3644986cd0eda196c3e6879b0c9a1f543e593eb27351f2e32d86d70f9a291c3cd864d0d721f2a3eac6d714620aa43cd93d9020a0d6c06089f7072656f21adc2b90dae28c432d8a470f360ec42ef8197003a28fca4784fb05161b9414a8a0f27361d6c4eb835b0666319a366c79b0762177c00e87fd0faa554436647d58f36177c1d887fd0d72196c36b87cd148e19343e5ca4d0a060f3c1e987ca8f9b196c3a642fd8f260bf2196c32d055257ba0c6c947031a4fa2328c82504160e942ef8651291d1f2e52a8a0f149a178c91747c38b6e137c2bd46d58762177c36a465b830e196a3dfd52906b91eee2cd84728cb7196c413881914aa208c3cd864d0c3e186431183cb079e28c43d787210f6e1e4c19e906d06ba54ac150465b8f360ec43dd865b22dd1eee3cd86d70c9a0f3caec477b85b20d7232cc77b0cb11b8e2e886e30a3a516c268853d0fe91ede5268a0f0e0229523d9c5e5245d1e6e34786d78fba1b5a32dc8230cb51e669ec85d1277a086a3c7c9ab13921c044e8478b876645523bec517230d1dee05380a913fd1dbe0be87548ec3461c9ef8ff48ebb2074a224755830e25823a9c59b0bfd1d360c3818b131d1d2e2c787970f9d1d267668fb702623dda3a1c81904351cee3ef83d322a91a1e2ef86868e5314b425c46578b3a195a38cc51b28f91c1e36289fe8ccb060c33247058e0a2a543648a7c8e0b1b2c3638a768df720a4a4946f98ee62732377ca290ee62a52373c99b0ee625ca36bc3c5074a) (ReplayFast.packedGroup 6 0x26c49f689c086070c0c8ea44618cb60b0c1e984610dab061c4d146cda7ea4f648b783b10fba56349dd83f7291e073493984a12355118632d82c3079e083c3548461030e25ba230c2c30796083c23046a989ea13f44c044618e020fa41f586a9146625dc34480810e661184455892a8d53519c38083372a46256c4af884510921ccc90186890716288232dc65b030e267232dc20f07d20fb436285c707224efc32d894d11aa1aa4256430390320c0c9ed46a989ea2602189c3e907da0c4a347c58f0cb119f62e983ad2326199616981688cb70e442e386328817102c9f84659877219461f783eb0f224c442f295608c670fa41f684fd0d8a233c9df463183fe274a317c5d30bf918b62e888270bf918ae41385d10bf6166c274462392f601544d1461f8762091a2b3c3ef07d61e442b3461d8a3e229230cc5cf232918462e585c7137d17ae362941a86271b1418945e9904217ea2dac59d08e5156e1cf92248a0f1b9440b939a899b0eec13544cb80e6471a264c5d10ff9131e0f588c2898750fc98f446983b605d221ac38d07b1107e2e1917726ed0ff624c85dd032e0fec1bf837902ea00440b443fb8bd216f21c2c3a307090fde1d8926c87bb143c93f43db8ab6155c7c441f183e23a2c0f68fd483e307ac0f88e6a83ef3f2c0fb900686170c2c4a643d79242248c88c911b10110f0e28788d086b73e247c885571f19003e007886e8067003c01942d3801e0b4a190c00f0c390b7600782dc860b003c1fd42f5801e131a179c00f0985098600782f4848f003c179420d801e0f72100c00f07f907fe007841e8023003c00841fd801e35920fdc00f041907d6007820083c7003cab441db801e07fa0e7c00f03e9073600781e28173003c05c41bf801e076a0ddc00f039d06e600781cc8337003caaf4199801e06fa0cbc00f0375036600780d8832b003c0dc412b801e04aa078c00f01e1038e00780e2819f003c06740b3801e02ca048c00f012101ee007807a80b3003c02c4055801e0152018c00f0061008e007802280c30184969418d877e44aa0c2c517249100be7329444803b3f3c00e902d03da3b3a00ec1fb03de3a0200bc2292a850016002846b0001003e00e802f002e0a5c0c283e307be1d4400791550b6a16ec0008719291d003e01781850eb61d443a28017103e0f7c1f1875707ca0a5c0cc8619001e188c00e80c322aa16d42dd8001099a540432c87ad03f906160cc8189005e005c14b861f0c321844311818522be280a0c2c017078a00bc14c818507464eb40ca4185805e005c14b800f003a030c0c28199053206341e291550b6a4a1c0cac3d713c9063614b82990c22188c0ca839f02f6270c4d389af08421e1c0cf86f90cb23bb200bc0170f99014e2e9818c802f005c0c38198802f065c1ad85d3005e066402985fd0eae174c451859d001e005c0468a390102165c51c8a550c32005c3118a4308661eb43c88ebf1da61104758419786b6174c017818d8bf21d6c24140538a2e00be0cc802f00a6061c5264053805e0664029817b1391014e017818507460f148aa94670c22188c51487870dde0d246dd83e51c3500be017818500a606640c38a5080a706640c2802f00a606245474053878a06140178053051a286c1498a0b0452184430f86f30332003c00e818d153a20843e583a30842030c32c87051e31063650d83bf0e02065c0cd925b019a550c447895b2a46201451b878906ae0c82029c02f03320614029817b1399014e01783a3060a014c1e2829f030a286c3e58a9d13d6066c1ed824680a70e8c2e9801d07860a248aa948f0a320002017c18d00a600bc0cc818504c206043aa83ad0e7620b2130c053005e06640c2861f0c22462c50783f7075a03043788a3f04c21b142e380a509621cec52a43f7805e0d6e3478198831b00bc0cc835b031a1dbc4d9839d231610d437e83f6886b032c3db83f7a44e108451f435b830a066401780530182184430f86f1030e18443118a3f0d8a519c3748a1c835f252c4a8889510924e4a0c1c3430722101c8f6836b22d1014e545802f8332061430f8611005e0f8c1d183a10de6462c02991d5019613740c182430a06199487541838b9a4eca029c3a1001e00741d180c3073e184430f86f30306014c12141838c22188c21087870cb23c6c78c86c70c59014e30f86190e4218443798665221e060c3c7402f830a187c30c8611078a462c3e591550e42000401786f3053e16ec2da8199001e05dc0ba805324ae523432c8d370d8e1c1a029c197001e005c0ca801d2596143406186312a02139c89b846b08d208941ab91ac805f0f148aa80010c3e18648c587cb0e4206640c2861104720a4c02989ef13aa1c040178e090de209642868d3901e637aa017c83f086a16ec362917513be373428684e71bd600bc0d74053a3160f148aa87cb052600042dd85b50c3e18643908185032e0fdc029865109960d6c362872709922a0c3808a14899316ec2da850d09ce13240178de68997187c3088197032a1bc412c850d0996139c017846b194d0fde1f283d687b71b341f283f686b7212c6d181eb1b6d083e289927a83330d6c0cc820f12f20f6c1f083e50a0e0f5c4b443f78c3218440cb8dab107607bc34d8e0687af065c00791551b5620ec0ba81ed269e3482107c19906b6061410783b5076e0ee44ba896d1342)) (q (ReplayFast.packedGroup 6 0x1e1e56f8b4503fe2ac4477894522321e6c5828773020e0b5c3c3479b968a0f141cf8c4907ce0a7c1a99189162a1f2c5a44385968605fc3cd4165968e2b7c1cd829115e608a40b281ff0df62ac459c86cb015a0904442894d283505965a387cd07c60f943a88b4305322b2456f859302fe0d44558838528ce1764582816526121dcc0cf85411fb50e166d9905d0d960e1459c47cd85322d1c5a18ac915be164c0bf8ab10746519c58281650ee6067c8008ffb0a824e9a03ad3cb03be01d477543ef8ba620849d983ef09051f2ea91878a8f87174c10c816900861ed2087c3a90432174ca0e810f0f6a52343f681728f6b0f2c3da84688f6f4f64169916e8d77177c35d47afa2b24dda123c3af048d1e6e1898ab08f1f0f143ee838507ee05da126c81704991e2e8c58af28f0f108459c477d904246223b7c11321d11d56144829315e62b24380868b0e5d1d363e191aa87db0f343d4863282b70fb40bf815b07da05ec4c846258e1618923a1c49f227d0c76206840f05ba188c0dc831d28ed1c9e41a824282c3058408886e705a604ac03992c082f303c40bc45058a1a52920eec5250a0a12640ee82d323b902de05b80bd00451c76320863f10b91bce217857c885710ac9ec440b8bb2049c078809108151bbe2ec88668857149408581110dce4fdc078802308564b02373c5250bb205cc0bb82cd01e20dfc7f646e3845206321fec0d707f91b563b6860a885312840484405a87e126428887e100021c640678599080a10a2366c59925111aa634385df2ac62172347c3d30cb70e8c100465987a61ea4a7546339022205438988348c6330749cc41098a56048408492f68c4718c48d443ed87da188c0c4818b062625ea2d7c7910b5d083e1d8820e8c6314a40cb40338bae00ca311c18912c50fb60ad83ed1389163604892708acf0ec42afc3cb04010fb60ad83ed132111861dc83410dc50fb60ad8313030e2922189c3a3041f0f141004185838a0c020b3d2bd22de4f6416991d482b7059c107815b14760c4c522858d07da26d40c28a5728ce1d0c50f8a5308c21bcc527446186921dcc1cb868910da1f4c4fc89350182446c9df8a4087db059c1f6815b830a056c1f589d302f6268a1f5c5cd104217f48eb83e989ba496a0adc18502b60fa4410863087d3174c2fd85d30e5a17f42e993090a7e1504a3383e907d60fbc5168a9f0ee6373c83e845f89a614ea1f7c5d326121f7c8eb84d50a7506160c283ef08be0c4cafa81ff023227042b3917b12b2462ca7b89ac87df06141898167041e0fbc1f58a3b148a26d42c585e50f22157c470893328ce287c23083b30586294c3b985af86921f3a230c1670626291410784611475117e18985e503fe27020c2c18502ce0fb60bd897a830b16bc2f2815b02b20c4c10795f502320fb42b385bf0b96239c46681850b0a13a4535899d08be13c42809449152d06162df85f90a1e06122d7c3130c450fb63ec83ef07da17942d785668c4705ec4c643138b2e0c4a308c5cf0a3a17e224dc49b00610c4e18981ff02ce25ec18985d30bf2145c0b384671482083c18985d3000217e4527861114a645bc9fa86cd016a03c4644461182ce462c50885d30b8e18cc9e98611071227e450f821902d2543c05a810901e20732308c3970c650c4e0b383130c220c4c0bd831308ce061410789b9137e4e244e586230d721b149e089ce8c4713dc1f483ed095a234c49183088c2305ec4da431388ce184432c8167041e261c4b186230d520c4c4ce46598cb2196c2ff8517132d196e4148821153519660b3897a8c23184432c9389132d19660b3877d149d19462e888270bf51846107898127da462c4bb896f0d12548c3c98595067a29ca0c2c5bf0bf6059c0c28827136a172452041858c22273c2e48a7e82cf19440c2871d0cb619440b384670b0a05f44e986591381196e2cb84668ca306143938651041e0004391816707aa119c2108499105a14ec9ec46518ca21f940b3865b0daa061434791870a3a1c9a347c68f0dcd196e0b383d5153620b43478ff5150d19463a686ef02ce196c28e875510462a7c1dc86508eab1474317474d830a29e453f873b90464eb20b3c167030a1c9e0c389868e3b26fc0c0898682cf083c390816707851c6e176869882cf083c390865b0e3a1a249d585cf0fbe0fa41f584670a1e12640be871b05ea059c2809075120a42ba0b3c9630a7602f40b34721a3aa13947bf471da7561bba32dc20f030a296c23385850cb6083c38e817d13711c76107818514b64eac53383d301820b0ca3389fb14d630f451087730d8e1fa41a181830d5a041405281668cb729bc32c865a8e0f03c40b945778932173ca2c80e128ba0f7438e94bb0aee1c1600085bc8dd310542604651a30e2a24230c58b0ca1061623086ef0dd2061237cc3ad232602d40b480bb05e51ba637c86e90da91be6383944508c21be438247078df2118440e870582fa272a22fc3e907d6020422f46f98de6165c2c284610946083c1f483eb069e0f4ca33817512ce05dc1618a2b0cfa2a5c37b8773140e171c13686cb0f1251dc94d90cd0a7a41ea379c81d27591ba62cb86e88ddf061c4cb46e98b0a1964373c18713191b8e8a593988daf0104036808c8cb7165c52f44618cb605f41078461137213d418189d3231626b438086890e66248488c952329da) (q (ReplayFast.packedGroup 6 0xaa408395bc85bb032ca23879f05b922e62d89438845f08bc45c490989321444273490781ae48b2482c04125191d0e1d785d70a4a1e7c3d286d90e8601643fe48ff87220e3c55b48fd8932139c96882dc87a31f7c11783d091530d3c45448e782ce20d2472c3ad02d1234675b8ebb0e4a3ae2466c34f1199233e0d08328919b0cf41a48c6a91931b1439845038a0613ec65d46ed867a2faa194c2ad06511b6e37686db00610b3e01382ce8c434f9c213862120e9231605a80bb01e1212e05a884a918301b4ae248bf843621743728832917702348f9935a91570f3c0bb817502420362445c033156d1fbe3c987ee85f7071417d441f883e2aa2438d3770f260ccc886477b868e1a2c79c42f382c205a2051c2f301460eb4084c0dd0255028ea3086e680b70424a8781cd032e049c078805b01450bce8c582f305263282179cca127da496c1e280cd279605d41798297031205fc5528aa115520d440e285930ef6511c2b9902a8ef70f945508ab50d16402480385990d410bce0c4829705e51d1e5508aa915721e4c9bb81c510710bce0bf8aa515422aa455c8ab5038a1c04636854284b7003c3088275104e043c39982f281f704c47aa401b803603ec12d473384ea177c30887dd078a4c249fa872fa48e066a308c72f04ea18443708a8a8c23003c39981870c211cce13a872f075e003c9ec81670f86061c3d8921910de03046618cb7198e316464884fd0e021e4ca91895b108a1cc439986b90d12217465687470ef6144c82b486f879e0b0a397c72f001d212e05d80228db31bac36c80308e5f043c397483f998e1e4c648483b98c6005a41cd4f312b120c619b9202863b1f7c8d4852910ea0f4c18e42f58bba1f7c17a48098a0254f2230cb9f1795093e122824f070d09d613a800f08c209d4181800f02f607fc5e4480588ce16741fd4275801e061c13a451f8a3e49ea37cc12d0fda03e4930451d8ba61be21fdc4990b9e000428e83fb02d2498405b80dd24c91dc60ca944682b7056c3b847d782b64c523e6c15b11f9001e0ad80068f97056c41c4755819a49ba1a6c3ad0f8509d613a834d0ea91e6e29691a88f171a243e8434d801e05ec181878b0df6003c3c58bbd052e2dcc9e9834c8f170c0c3c58303178e1e6c5e5925b019a462c5c287010f962dcc1cd86c70452005c0c694ad11151f2e233925b0a3212642e780010b7a188c29680bf23391e6e41084208f172f1c0078bbd24b603343c58bcb069a1e1e38087868f17496c06691d710421bf43c3918917091e1e36284fd223e1cc41b4836522491d5613a800f0c2305ec5d4451d893214ec23343d7903a530213ad18b060607fc0078c5904ea07fc2e983d7186a4f4c65b851d0c22126493d80010a7649840b480bd07fa49923a3c1ff067a0d246488c730e770ea43e143d783fe174c1d680c102d21f0c65b81051922171c19e9467270a31ca13ac30303fe316400781ff1986174c39d8c3527a632dc2108499105a09d43ef83d323aa066c4b380d707ad1cee0ff85d3075a03044338169196e029405a80bb0b8e1b1413084b107a6331a397c18719810c0e08783031982061c00745a7a2361f5caf491ff0b4e20c2333c3ad07a6080225ec3ad040111860c38cc48147128405143d7817a16321c2c19528ed0d368c58b84842b215c10a4303821e0c4c00782f382f62f12176c59304df0d244384029a91200a2087c189001f003c0878b49257a47543db8ab1060605fc5a1410f801e043c2748b2304de48645a283af0ffe05f455893d922de0b0c06095170f8609641e78b3924762c543d8877b15e60cd43c987012a46000c820895b094a211439990570a261a24597426f821e003c2748b2302fa2ac439d86670585043e5a18787021e2d0c14b829305122d145648af30d161c042a1895b108a1ccc39784f109f213fc35c8b3928d22cba087c00f1686062c591817f0f1e2ac2007c00f021e2c8c1378b4305da2d2495e91d50cfa0bca176c10f0ffe0bb441682ed021e2c8c1378b43001e0a543ad875715920d3493d8b2f012a05f4346808315623a341d687c306e10bb60878b2305da0bce0be8ab085db0bb45a2810f16462d1c1378b430722003c1d685d3232618bc0608169017602d42788b3905e6447c3808af285db043c591826f168605f49d68ab084df1e1c087c00f078a0e84149828915922bcc1c2925b2bea033408c826f1692475c17b88210dfa1e241f3832b021d09be1c2800f05260a5c5a28b4704de0f9417686c516722b245a2868b06a2146459786a1012a020c74642ed870a003c1448af3077e0a5c5a28701168e07fc558839d07ae1d52137c00f052e2d141448af30e022d1c1c2829307420f141f3832b15e60efc3ff81ff1562496c0668ac904de2c141a98b1527961ec43c981c5206909be8a68107128a09cc44494de82cb4024176869b0c7e19043218645201640348018fc30d8a1dcc25e410f862a09bc58a400f968e05945458b2315be1e1c5a1810f103a1d6c3a88b4907720e6c0be834f15620f64a3385d3115a22bc5829119223615fc9cc85a1167214648348001162a0f2c0ba811f001d043e56f839b02fa2ac4317851d0e8e2ce408780cb160a11845a4478783162c8a2bfc7730afd059656f8b4702ca2d141c2925b03fe033455888ef128a22243c58b4910421e1a3c5c0170f15) (ReplayFast.packedGroup 6 0x11dc9ec811318e10fd608783d10136062c0bf8567174d0f4604d810f041e16aa1afc3510915026e0c4810f031a026c2d58275162611dca338b02813706240878b3f0136043c2d581892316178c578937112ae446c0b187f715b9026e087809b03122cf217dd0cf023a1e7a04dc2fb03f6043c0c581891642209435d809a85f7062c17d810f060306245a042fb83f60beca3381fa85f7043c17d8301062631c2180c189021e0c02190c5890e890c062c48745167d0bee0c6873283f7043c2d540d386421c3c0fd409b8762177c3ee83c5292e034c65483f7291e45bc1af8eeb01364812137c11d0f2e189a119c3350601043e0c5810e83670e840d981b586a64d120d8c3a103660d4c987410f8312043c2f381b5046606c40b39636836306d4119810f07a6063400785e10b1206c459494d708ea1e241378afe84670c4c11985890bc20634087823102fe2adc55185a509f254bc55a4233831a003a118c3d312ce4af48ea87df074a12149a594c707e906d60da810f0cce32820dac10f031a08c40da9467036a0a5c1e3800f0b2617848ea92bd12ce1a9442b812d002208cc1ac874a836b0e841e38201052e0e841e3817f0b82003c5538aa9156a17842c4811d055213e495e89670bda04b447880ff112e0f443a381b505262a82118c10f052e0f1c0c6823106a60a4c9a582750b261784a33823382fe170455a8aa109f2196c2f64231821e0e841e38201021e0a5c0bf85c1031a003c5538ab50bc2162427c85ed11e6446c8b9888a836b0eec17d41b383521f7c1d3946b04620f341568233036a06cc0ca81db28ee233c6c3465b86a2196a339c34915fd196e47a884311ee2114345914f2996307a014c67300510f2611a83c8821f062c087865b10eb062459541b195b22c9c0d88b288fef0eb42af465b8312196c0c6810f0c221fdc425d46715fd1fde3c8858908ee09bc58785671651196e650810f821e196a3f0c7dd0bbe4fd439793d88cb70f1432d87a485f70ce417d47a5831205fc55c410f8626043a3cfc79d23c113ee06b81da821f06341e2810f09f61f741d2817f03121e7c27c8ab5104a259c0ba817707ce1f6c1c388ed2b5d1e7e2c485e30b8217b43cf88f089f713ec087817f03122a8c55b9399128a1e7e8c5911929ee1d1a27dc2970f3e13e427d817f15691e7e14b810f0b12178c2e085ed11e244640bf8189156a150c1448746821f0634087448b8f22122a3a2c79104dd16ae0bf8189155d06368c5818c87930f2491241b189f216920c6c1b1031a1f82256c77327050a0679c88dc831b06340d88313095a1d1a071c3c702ea048492d87df074a206c9a584851022531c3cf87a5070e0a044a980e3053d12b692d80cd078e05d408c93ed01461f7c0bf818915522a8c1dd833d0b2612b41d2881b090a204437e94c70f1249d41c3888d054e4592256c0a31546496c1e381750b822adc3659399129a2354422952f03ee2ad427c874525b60c242d287350dfa2a8455685ab0d0220540448425095a15cc1fc849087db0eec1f6418d831a06c43f0c17f03120c4c55743ed838a312a0c6c7e103620c4c1f681b102fe062492d80cd01462ad45518ab90e0208a42f1818c87db0fb43f0c1b106261d1e0bf818915490fb60d883ed074a20941e2820f02ea4fb41f3811905320cac0bf81890e8d0fb60d893ed014605fc0c4831315722aa455183ed156d1e1636491108e1b1b2c67c4677867206120dcc677295106de3c28115036d040e094810303711aa63ee95e10942175c3f1842d085e01643544617a4ba231a2ccc617157202b457345038e1a140a0eec59903b910ae2cc842a8f5f0eb442542db872a242a167c2db059d1d2e1d393788ab70f042ad4469879611a236bc7e110e911ae23586d68e73019ca8442fd87760bf2356c38d0d591b9619e874a8a6714cca3b4495875e1b943fe41b1831606c2071c8170c4a0eac48d80b30b621fdc36e80e3060a52720d8c49503620624590818927da028c5948ad916562c3c1f6c7af273106c624a81b101460a820d8c5e707da06c4a2245038e221ce224ac49509e706245904495a7da140c24a84f109e613ec0518ca1163e06c436783f7084a48b248dc3ab01661fe2281c4950a062c8427c8b268d530244354473980b21ce442e478187561e043fb44958316125248bc38d240518c61c886308e8b0e6c88f4495a7da06c40518189161e2c842c985c1092a2cac06594450d0f56a48ea44958bc61252329d3f50dcd0a6e62686c5189d07060e08049008a1a1a122cc710d9630920d8c0a30bce0a843a893811942028c150875b0e8a091427385b72496445c1ae891705361d5c3a885e707ee5234417837329ae493c18292bd03ee15cc0d88225007a01040de8652848b328448b84e101460a843a2875b048a578248bc0a305421d6c3a284eb1fde12840bb8373291e328248ac66f0af50b261de891482470f04164408b824650040454915877e2baa3f1c7e32af1244e7f785508d9b149436640fb81f63e4a488c0890812123a334c66908451f063e087c721d924363ee85d723551a8e30686a29097494442547098a4a5004046812380d201b496041038246040a0fbc1750242065a0f8c90d03e207da297c609267d077e29793cb2676077c0f08708921b07c473e42458b76540400041e5804e0e8412281e49217)))) (q (q (ReplayFast.packedGroup 6 0xba00bc5e7041e2adc2f3820f0436462c55a8aa5005e150c380895b111e005c5548477001e028c92d80cd0e21005e55a8aa50a86256c447801302260f1405c81771546033400b421b8bce2aac107c01302d62ca4107821a90e311dc58c421b9c3a2bfc438800f27da086a438ce1d15fe1b8e23b8567161d179e0c4801315720c4c595421b8026179c5948b0f1066086c2c9c5930dc5170e9ca809b081e170a3bdc3490d55170e000862282d705ac08944ffabc21cca243c3af2b85004e009848685db13748f3401389fe059c3bd80130bce0bb43c485c28ef706240c580131651170e1e9863289ff004c650419b8a1a1cca009d18b0066062445785c3005e2164087952f078e05fc8ea8499019a05ac55a887105da004c4a2878904ea2224a3b80a327da1bf438840138b1247542e187df10e2004c1a482ed0ee61dec4a585d509e213fc3c48aa11086451c55694770fa6066c2728681122122be0bf8313156d1dee9ea87730ef522963ee85d7191111863a38460911b1e443cb8c96856b0ad40e7479d87224d7a244c79d091107b601581ec8607163c18141bb8ffe06ea34dc39f0d3513e61a184f885f7179417d41838ee6060a41cc38b107109ae1dd826a849f009c12741038796040a23dc5d508f5216615c802e835f0e2c0d7447988f22162438c8dd154d181e3038002907f067c1a38fdc90730ed4a9d45e18d8e33aa2a5c4130a9509e6a5b918c8027004c2f08aa704f22ada2ccc59916811e3e5d890cf17351d1e3c8879717451c465518aa515520eec93a441f883e2ada371c76d10e1122641c90ce879f0f3caa94487a31600ba23dc5290cb10a6e14d8c4487ef1fe43a787fc83db015c0f6948503950f3e01382e0870352041fb848908f6121a07dc4432175033e07d80ce86ef0e041bb958e842b0f3c0bb88f9257a035413b946b04291afe3c493b68d3b1a7472d4123873e048a32cc7df237117b6345816484d708a4135402f805e17b40c48ae88bdb519c3a345dd8c2a568a282c7010dc50bd605480a7184d026e24c8504805f00bc29b809b005e062c0c48aff021e0e8c48082f4813700bc29b802f031617740c48b0d02d6026a2eec18915fd03ee07d8149027a3d0a0b5c3a302d514de0bf8189154d033e7318e950266393a017c0cf1c3a14dc01741858f2e0cec0c288a10fa114de05187df021e126429b810f07a61f7c2ea87f48a6f06cc20281b0881b0cec9ac440986b20b8a202c53723510c0e08e87970ac100be0678e1d005e475495e80d708120c0c2024409873e0d4c03d829f035b06b408a9344880b043c1afd1d5257a1f7c42b86228607103408741bb8f2220fa0b1c7971639033e0bf8163019e0c0c0dd87108607033c0b1810f0bb6082c1e287dd0bc60c0c0c48ab50b26150c4ad895d111e235c2ee84f109fe2ab424c8177228e03340cb801708121afc5514303819e058c0ddc10f01821e3a0b1c0cf0bce06ec08740cf9c3a22940b18303021e09d42c485e3078a1e44a7b851112b245ec0ba81190aca033c32c4303880a043a0b1c8a5021e179c415888d02c6028c149827529ee25644218189156a0d7c5504163821e179c0b1850d0605058ea7b89572236062455a8ab702c62a8a2eec5ed0312004a0b5c5dd261208340b548a5a8ce1c42446c3c50182312414f471183122ae211bc5bb046d1b5e1ac88da8a1b50fc00081dd8a1a07741ba4659882e2422206c7df287d06ee1d5888c819f1c4424c86d70376033c206849c855f047c157432987a64c0c3ba86590f5204a41948355034122363c186df2aa220ca445c82f2b15203e3ef83d30196511c8ea880f25791e8615483bb2bba465a197c7730f9e24cc49a88e122360cba24dc7a70f42033c24d44d1a4ee08fa24dc4d12366103424d45a78b4e22ba43bce8f02863d3a407d4c7101d205e75b8d1f088a3a9a3f7c04b08291fb689882248f3f4d04489478b869e0c1a3c0c1f527b11d563e6892d0eed1d361d594c289f30e4c27c891681a7205c069474b90ee1dda34dc353055a496434d94150cda161a3a2c801100d1c3e1cc93c88dd70d44373c68b06351aae2c786aa8dbb162c3c541c18762177c9d081c0885310a429d46ab8f224434a7b46038e02180ca914497a44206120dcc3cd23624dfc0dc8814845b125c37f86bd045a1aaa316d25b0b9a461c3dd84d7000246aa285c5130a15122e3ee85d10c5a122c32846bb8666285a359c5cd23ae13749d9450b884a492c45244718a164c421b4c5250b2e173447c847101aa22ac04894b90b190bf617e88ac85ff0cdca91895f1092256c447895911361e4c901836906ce550c3aa82fe8d3f138ca3b465ba7ae1ab2325c64b02e5121627e84848c971b9c3f64625833e1e44a378eee8963171c362878701ca12c2301c95b111e256444d87ee8b8318e447382428b5b132c27545ab8b9a15322d2c66d282e1a7a11ac377046a523a27cd5bb115913ce15682e68917135c2b64485a45e16842584475875e1bac32087fc87ef520424485ac80330d4400c43f58fbe1dd43d4874c87a3180c01140d3a7361b7431283b101a507ee446889b0ced043e08781fb031613ca0fdc31303f50c069fc88fa81671f7c1d5946b103612141a994470d661e9c0ca80b30f02192ca504113821e0c0404dc10f031a026c1e883f5031605fc65b8c8f174e) (q (ReplayFast.packedGroup 6 0x239c5b4862b0b5e2dec5b985e50f221b5c5b581231052163c5bb80270b5e2dec9b886d2804f239c2e682ad06a618ac2748b790b5e2dec5b985e52bea04641cf925b12ae256488d917b0ac2148c2d186b5004e0e0c00082e1041a151c2ce85190eda34c46e38b7109561f9a35ad46b0b7a09dc35a947a8daf239c5b4862b0b5e2dec5b985e524b657d403783bd219e256444d917b10861734181c2eb073e0c0c3ea86e5025a148c153876d021a0b9c17186d70aa118ae473925b0c5614de2e685250a6e461a369d18b16cd18ae47393ed16d616bc5bd862b0b362de430c8b710da620a45bb86f70f261b14001918b2562142a369c8e70a261d4a2d7c8e70da6208432b88e70da620841e985af06560f9c1cf834916d116be5b7859515462dbc47386d305ee1e248eb86fd0b5e2ddc34487d112762114a7c46d396da170e0c38aa28b5f0f4c1eb88e689a305ec1e7c31310b109968c5830884830e64423824081b309dc13280d887370a3403d830992920c4c16fc17b0e2101ee245807b051a0c4c5c5817b15f101ee03d8293051a0c4c5b3817b15a50b6e7728efd029a3c5203dc07b0da60a3416f865705b61f947fa827506122bbc386842118bd0c2616d87e51fea09d4363839b10120c242108af087371e444908923124a446488d8843262223bc9cc86dd07661084195888717050b7e2e691d707de30bc9d986fd0bf613c449385850b3a2df45c0868910d90b6e3638afb05be253442288090cae318203dc6d30d8e0a6414683df07ca20841f185cd00f60b6c16f894d108a20242da8c6085bf23bc3f48b8d28ce314a16dc28d05321b4c41086c70fca0a4c16d916b05bd0db628c850f08ce12648d9849d00021ca216fd25b09ba461c13a916d08d90b6e14682990da60f7c1f2882107c601ec3f2829305b609d4afa925b06260b7c0bd870d17050b7e2e685190a1e0f0ca5d89750b850b6e2e68525230e142c164c0010b7a135c92d407b8d8e2bec4bb89451296253488c889510862214afa925b06262a941e786fd00f62ba43b982c9001e4fb416d8aea85931dcc0e3c58f0b5d01ee06b8afb07361f940e3876d12f209d4988836d05921344156807b033a045416f49798b9a165c292850d01e2142c3848591022a21da1e7c9270ff613c48c3800e838f0ba40e383ce92ef23bc3f48aa528ce2ba24bac6092ae525ce2e793948e1b45241b684708da70c4c1468299171205ec57b469d9f5641440998f6c8bc3007c8f886d282ab178434e8155029a38e22f0ce531f1a052c79d429b85361c3436485e08e1b1c34674497196e21b1c5e1478596ee1e145e043938c0a4f0449c88f70d92251a1c1c383004e0b7a163c3930452067c163823c92df3ce43f3496d852e090a4b5ce2f01e63ae24b4c94f121611dc2f1477b8bc6242c4a487270ee61dea43bc877029e05147254965928e1c9c362893892c7519cb1b4961869e0d244aec901127a23e6a3391d291b321741d888d922dd07fe3ee83ab28d61ac4a5e402d805a2e5c47c81ff18ee061c584402d82f62c22009c0130059183e009860e8c73004c31c42438026090a4aac01319c9254e0099584929f004c58b494980262bd24a3c0131695250e0098bce927b004c592493980262cea498c013174124be0098c9a925b004c649492b80262f12494c0131981247e0098cca9237004c65c4913802632ba488c0131991242e0098b069203004c63a48f98026321247bc01315c123d60098c4091e7004c61b48f180262fea473c01316e9235e0098baa91ab004c5e848cf80262ed2457c013177d224e0098b9490eb004c559485980262d823d2c01315951c9e0098b4c8e23004c5c346e38026316a356c0131799188e0098cd68bcf004c66645e380262d3a2e0c01319b1164e0098b308b13004c63e45438d46458a29bc4d70e09122e27495f50916496a283c59d0a9d107e06a81da81330264adf40bd82ee4fdc13040458026332c20f80bd197a33148c58c5d248a174c2ce9467196631e41a485070016002408894610b1a011401d8b2909ee0204722807d05420b1445186ab199d141e0098ccb28ce31e420f8cc50ba6099c8ea82cd199e1ed423b8c9484cf037406b8197025616341d693ba817b49142e9849904ce00043cd853b23ce05a405e862324c9099e24c85d304ce0ff40b99265286a01dc9398168883f004c66585d30f7632cc9f6859728ce0d744668b290e1253ba1a5c67d25790cce31f92a486430d2c19c8b0e860302842a2421b80262e1c5d08bd1179e1aec5ca420f89c215a20d7c5d32839066e1a187e90d8e060c0ae86ac831b004c61b8ccb19724f4c62d418b802630dc6238c748313004c393417f8d8e1ab49eb81ae82d70c0441c4163aa161faa089c3332b75043e00985c081631e440b140a38026328a017c0130161005e00992190a0e3332009c18b02fe005c017918b002621643d2853703121f9405193ed064209d2017d18b062600bc087819b02260c8400b4113802621d2051caa70026107c55c40178312179c00b80a3156e005c08985e7002e2aac051c0a3002605aa051cb290146044e105810e81474f6408283b127ea178c00980a311561ccc08985890182554470e8ad90eda2bfc3c88349072602e62d78933126a4464449925f100d028e1d8802f0146003c0c693ed2aa2164c58740a38dc6) (ReplayFast.packedGroup 6 0xaa41988272822709ac0fd882500f6206c2f18027121604ac43a850d1272059418483950226180c43f87a50e1e0a4c47b426b825658d20fdc027121604ac43a8107072a0e94017820b12721724ae085d711ee1fe4056876d02be219444a82cb05321e920b2d3ed129d04ae1d88165024e04ac3294165862624f40b385e3004e242c1c5834128b225249f684f9129e22fc089876d112224cca9281470659009e0fd802702ca0f4c2bc88f902fa1f8443a4165804e05940fd80e3ab2e038a013c16505720a14189826b05ba462c16f850d02f6009c9e988ae84d707ec142831304d605941d488750e4e23dc477894d110a1b5c3878309a3162522142c26b02ca07ec194857928a623e44a7872711ee252419a86310dad09ae13581fa82cb07ec0b2826baa5e258a0b2c05b04d607ec0b287430d3e24320b2c1fb06520a148a0823907a658dc184829302ca25b43a984d107ca07141a882dd0bda494a16ec17b128505960fd963707a60a4c14283090652450411c894f00f61c9c3d281c506721a2c0b283e50a1a0b7481789650c7e40ca135d1d503f70ae44b183c5062609ac92d918b27da05d406681190e1a1d4c16f86ed0f4213440bd80270f2607ea3d0c2df0e1a05ec3c5c2990572009c41d86ac8ddb258c189826b23160b7c9f6875305261bb4268475382f624c2376c26b12c60c4c376870d82f62352376c603052e494a135c963078a178c92d918b27da05d40668949129e0464307826b0dda23da135c1fb0f4a0a6441d807a83f707ec13546ed85260a5c3d2860300f51b5e2868938831b061c0c644f9927a25244a785e311ee13e44854579927a474c0fbc93d02ce47541e981f7257a462c08786330e2615e448494610319169e1db82290b4e245a1ffc35507fd0c2e185941a834325040d088148da71a2c0c2c58f030919de32784411d85193e32580fb08ae10fc75540fb88b6116407d464b902e347c22e8447215d18862d885f889e70d3c376448d874e13ca0f7c1ef19490f6e1ed904a884f174423a432f865e1884213848c8c573904722844d1c91129e81f9053094e3bf22e1c59d083913a682b8eff094e41021c1c2e7055a0d820f7c14702a238f472481ef1c750cbe310832f089e10dc755432f9d3a110c83c4317862e4ec2171c07b05c632ec189817b17810b8e0c3807a85af14942e9921f0b2e0f4c92282cf89ae05da136cf8710a504869208367060d027e6de87a080f7251c03d8b51013e194459382cf00f62d4413683af02422d4c04f894728ce45bc9ec87c3005a058458c8477001d09b64a3807b16a2027c3288b2704da0f2c16182ce84db09b44a3809f08cd09b64a3807b16a2027c3288b27059e17441d893f522de52343254121813e251c03d91bb16a1027e4a3807b16a2165c2748b27001e05f455a83b128ce059c3e1802d10e22d4a03dc07b164e1f944a3826d013e00b41a187731fea003c0908b1906ba1e5c8398a8d20e1048613689471fea003c04f802d00f62c9c1a183cb024205d45a981190c550b3e0be8ab484db01ec59387e5105a475495e82cf163209b416b838300590b5e59e85c7023201ec593894711ba25142e6889726ce23ec00787890a4a1a7c90f426d80f62c9c1678b19066e1f9441692bd0232251c04f802d0ee6146459982d7001e1e5c2c5832f0b4209b216bc07b0fca20b44a382cf1632027c01685190e422ccc3b985cf164e0cdc2cb8525230e487c384864d06ba12d43278595109e417a04fc07b28ce027c55a42cf80f61f944168121a57a01ec593834f23aa251c0908ab50e7619f40168ae323162bdc1db8631080e2cf435c836c824301ec04fc17d164d01ee4a395f50626046455a85cb00f600b408383490ee6027c410934916a62c6431593ed001d027e03d802d0ee60d241898ab5020e172c04f93491631027e03d802d0ee60d241898ab5020e0f144a395f527da003c2c793b916a60bdc18a83e707422b8c16b85c280f701ec0908b1880f70ea45a9839f078a496cafa82ad06a64fb4007807b0eda4db4ac782e103b6027c167407b8f22163c1898ab5073a172c4a387eb276e25141a89119159a53dc03d412187522d4c4a385cd06262ad419e879305c6003c2cb81210b8a1db49db859508e62cca090c2e3001e57d4090925b022a065a171c947067a0ea45a983bd05d617341cf8313156a0e742e595f524b601bc2aa816324820c6c096876d054e03e408082e30a9a0d642ce91ea8b87108459e45af869218aa1d4c94705ee1e244108fd30dfa57d492d91890232048c61780cd15ee2c6456681c517be19da1c1c94702fa2ad4169c3a9043206bc8ea82d3257906ee0dd888d198d07fe0ff88e70706170c5b6865116f20e5cafa81190b5e2dec1a487730c562dcc9f68b6b077a1e4c3138801100e448c44c462b8bca1e442c7832e8b470ef417f438391ce0e0c2fa858503fe16bc5bd91870b3a2dcc5b785e508ee0d243c88b6b079605d408c832f16f2209c4118b6d16ee0ee4344831a87072a8c0c38b6d0b0a239cafa811903fe16bc5bd8ff516e613a41a485e50f220cbc5bc41ffa31607fc2d18b7883ff2d9c1c185af16f6009c5b683b916d2239c3ee83ab10462ddc17f8b6b079651ac0ff947b02ed168e013838316da16bc5bd88e70fca0e444168517230e1e2c5b94383804e2a2c8af88e6804f))) (q (ReplayFast.packedGroup 6 0x172c3ef83d105d60cf409488f704521b1c12081df0932175401387f482530f4411c81b8822f0f148ea80cd12920f4437e8117129e450419e83bb025223dc0dcc2930f4a07142f6412998aa23ba08bc39f07ce202c67081b90526531a017c8750036242c0838349005e1c9c2e5914d0ee609cc4a2934906de0dac44492bd23aa253c09480cd01c2003c4a4858f276e1e24a3b86fd04e100be00d881b005d006e18488750382253c0fd890b0692041c1ca85e301b61f641e883c502b2098c1df870126e2255c4ac895b2236210c447914d0e4e1f741d285d704964fb40078791038e1b74373831b0eda164c3d286810ffa0d5c145801b0092022411282930386312c47b401b822e49f415988410646089c35893e3107a006c15e825d1fb10a2e7a8916d1ea5092e43a81c1129e00bc0fdc5e301b60f44132937112ae22040fd882b024507ee1a9839f055a1f74a5e86df0f06156c1708227049623dc1cc874c83830b1c17583d10aaa1ec413285550bc6036c1de8793100e2564421889b05d60f1413187010c061e944b4833d0faa1b9408e839f06b241b46df82a70eda3e441c388df0d4a0a720c5c5d324c205a4a73806724c902ae49881c50e21027e95e806f23a9005e1e880ab03f6005cb1b893d129e0ed419a85df049a178c06d860f013e4e2c3b6895f092a212421a88f681b71794163409fa76a163c2ca800f0856164a00bc1fb01560f442058423013e061c14580170bbe12543b689530dc61aac1fb409f87a2061c4ae82b9038224b4198824d11e60ec41ae809f0dc60a3c0c588f11e3e01fc06d950d1ccd027e49685e70f260ae41ae83310fb2009c30887b1023a027a211c0ab23a5102e055840a882701748968112881703348ea802723a618440c385e7125a519c23b8900879f02a40ef88f483f702ac0fd891e81570f440558825079d02ae05583cf86260b7439342c7804e003a0b2c313112502ae1e8820b05220a5ca8d80ab129e252447b83131216077c43a82a90662041c14c82c70f4902aea8d8297074a0a44105817b06261d4c449871103fe032445780ab05320f3c03a816487ef009c30843d187a201ea1f6c3c71fa6204437e8789092e0fb2009c7e500250fce050853a87a305ec0c386ad062624421d4c3a5299d076e23b892c8123021c044809103b60f421bac93d0bb2474a07dc64b0c9e03ec33b8ea8865b00048d44305826e392a142c53b1ffd09ae30686368437177499141fb830e1c9a0efc1df127202b443a41df8156029c457405980b2042a0b6c10b0dd1044e33192ce8207009c1e1810306e6044c005816d2a0a13b40b981df0a2e144c62884ef07960f4c1e2816125ea150c03c85fb105a500408583810f06012c1ae86d083ef2bb40be8aa483bf0864462948e837b04bc7aa418d828604dc7a141799c9e04bc731416d820605bc96081618b2e009a093c7011e1d044e08984ef09421c1a089c103004e05bc0cb852b0b2e15f2085c4c100961712081c1032746009c084c5130001040e0139187004e05dc26b80eb8b9a46aa073c51724964a1a067c4f70a020b8a02fc1110216065c2ec81610599009e09585250bb2009c1d8890d0d52128402f80cf01ce044404880f102f21bcc9f585410a060fdc27640e782564f6401340cf8256009c1d8810880bf009c48684a10256044c3678242804f04ac2ec85250626044c013818903f61c14250805f085e138426984df01224c0c073853306ba05c441780cf06e6539c0b6405f82560c4c29285d9022606240fd870509421f8c07584d700be20bc1e98633060a361c0bc8fcd0222152a02fc12b0626009c29285d9022606240fd870501d6135c981835d09aa25842aa9445209a41bc791866100be108c465887b02061774a6c857b20e614f40ef904308761d648324103a0de41c409380811d2a02540f492cf040e4042075c12b062614942ec8113031207ec38284a10b761f8c01380e70b0603ac417818d26061e8c3d580dd09c600c404895330206104c8c2418d905e25841ae86a320b241349349071024e020422084371d2a41942619042824f16243b9862281d704ac1898113030e07da073c12b062614942ec8113031207ec38284a10fc614340138129024e0d7404880f128c2039c1e98633060a3f340de88b481cf25844179059031a3c8c07580e71d2a539c780418d81c206320fdc42506ea1454483840a83bf17043c9892e82574fb40fd83a9050a077ca9781fb0a1a04ac96b87e5004e098c10d41df8a1a07ec45781df04d60cc415482850256044c35686c522e613f44a2894d112e211419688d523161c441dd88c910121bf446783f328fe0dd2196c6ad22e62534422832d0753462c388432d89fa1c04464426b8ea6044a095c12b03f6250caa688ae83f705ec08940a9815202ac0ff412b822604ac0ef93ed05ba07ec070826b050b474c089426b8226090c40d83c502f61d4c16f870d02ea1ab41dd87930232548c91f862683f704ac089925b23aa18e20efc113004e077a095c113004e04ac0efc17b112504ae089817b0256235c4a1829727da044c0ff80ab09460324013893104ca209414c8263074a0f3c0ef8165abe207140cf8ee68257061c089c6d7004e242c095893d02261c9c1a083970b8e23744a888492316480c4a4412b82261c9c1898875004e242c08393ed129e) (q (ReplayFast.packedGroup 6 0x1f7403c8263079202cc092878104ca58da059c7dd00f244f41d5946b005e0d4c8e985df27b2043c8f7823480f30f2c156802f0fba01e41a991d327b20b6446c40798fba0eaca358227079600bc9f68079001a00249fa963705be02cc091815f0e1a096c1e885e522520334989817080f30f2c0bb84fb02e900be03c9467005d036e2b285a90ac501e603c80db0e4e00bc09485c7018224e2094c07901b61c9c4858773005e51842ec819d127a536c4a2911910ce1ebc04f85e302520ee498889491156184206dc079033a00bc49e890b071604ac4a781b90bc622fc30780db0eda05fa0dcc167005d04ae03c819d127a242c017834127da003c0dc87ff077222fc3b680d38bca1e442c793b480f3462c47b819d127a242c1a0894900f20f440698727005e067449e890b0682245c456911907a204ac0dcc1670bc504ae06d937081a71b1c2d340798e46067449e890b005e0d044a48917115a446403c80170e4e034c0944079833a24f4485834112920edc3f2857f080e18c42df86b91272026c286800f08fe1dea02fc05f025601e20d9c52d117105fe1de874481730d242c787910bca02e2095c12b00be06e40bd8592825704ac1f582408257017c0dc848b02f62cd409582750b1e57d408c925b0bca1e44000828b0b9a0e7c0bf89452232238486794f70ac206cc577852305121ad20bfc05f037205ec2458b350b9a46f403d941b0d7217ac1b68b2c8257017c316812a8037090c00d405f8626017a070c7e90ee624da02fc17f12260fec02f40df8932143c38f887d078613ac06f857480bf05fc02f80e1062632ac658875d196a145c8c586e1008a315c2e38b1f27a630c41a681b30d76519c637405f80be03860bf83131225017e189817f1956017c0708cb2847f14942c840e182fe092c0bf8b1f09624f4c65a8c310696475202fc3b1043202940bf80e1104e206465a8cab00be21bc62b8485163d017e070823f104e05fc35c885d0eda206465a83b10ba605a443782c30796315c90486ab00be184211fc31302fe32ac3628cb281c305fc3cc823f01c20dcc10c80a5062632ac65a8cb3163e1b14242824ba316315a070c3130f3208fc0bf8cab196a32cc58f8177019a03843c38c56847f174c1e985fd2ba6204a02fc59700bd05fe138823f04961d740bf424b847e0f5403c816704e20b4c0c38b010ee62cd20bfc3d5047e4754138807906960b4c1a78167030e01ec5808b3515b605fc3f4423fa26a09c414e886f049608fa14ec23f04e20ee412583b10dc21f0c0d9818715de0bfc03d424b849606cc9f683b907aa1844988834f04e2257c3e1884907120f62145c5af1601092e1ea807928ce092a13bc38b0f260cdc1dc8773100241a42d082f1028e4d22125c2710496061c5804271830e164a125c7ff07aa11dc3b08610848308fc0dc817b166d08fe59b8187062632d20fdc3b10f85079e55380a91725077e17a9424838718ac0e18f5908b63d720e1c455089e3db200fc01f027217820e0c76b0d0d06e646781b91772122c03c41b9a26a2e94467925b03721acc5dd41b9919e17340dc8bb30bca44d45d281c117220e7cafa925b00de0f1400080d917020efca7b81c312b22edc44d917b108620a414b8123060606ca06cc0d904ee51ac42b41c3a26a2e941e2925b019a07045c881b9176617940e183bf225208a43738b6f05262d6a0e1c39f119e0cac1a883e716b620a4149839b176e14140ff41c183822eec89a8ba52bea04640dc85af1765070689a8ba507d6233a0dcd135174a233c0dac53724b506ce58881b3191a0c4c0bd8b9c8367061c58841ad84ca1b8c0c38948833b0c4c017418587ca306a0afc3a52a8904a60ce85e2805f58dc00dc01b005e0a5c47b402f825221d4017890b0036057c2e588dd0ee625144a59119112a061440f85e3035a1e9408382ca835b06741468948830b242c3b982990472242c3d28347068a20fa0afc12900361c9c1d2954a825321d4017890b072a006c132829707ca0f8414c88f7101e1e942f1819f033a255c440911b2a9245340ef820b0e4d00be00d802f02521c54a2a881f0532252438587a502be253c8a0833b038a3d1c14b88f7025e0fb20afc39f055a0d4caac87708253006c14885e3129206744ac889b02520cac1a98359129e1e940e294e5058d04a62f18949033a255c88d802f073e006c1e2887507ce209414c872702be172c1ce86d50fd500be1cf83c502520f9c094802f030a006a0ced4f7058d061641287270bc60a444a4829705321d441df88f70f4a057c9f6800f08e20d4449c831b09321a3438c859282bf1e944a4894f0c1e01d431a80270f6104a601785e301b6041400d872310ea0d4c1ac82d5129e183c00b83bd100e172c1ce895710c6446c0af941b07ca1e944a78291052e252403a88f7038a08ec7e8402faa5e006e00d8033005d045e1cf81b4805f21d400d8117020a1c9c1ce802f073e0f4495e809f004e462c0078949025223dc11488ef0d8e2534442870f047e24e40ce847b036a04b2094d2bd02320a4c0d987a50da6253a08bc72723162524017801b07a24af408c811706a60d644a787a50d16061416341178036475495e802f073e21d408b94770f1204a44a7832919c2047c007858f032e0ddc3b693b706a206b43d241298036027c43a802f022e51dc0f383c51292) (ReplayFast.packedGroup 6 0x3a82145c36d07ed04ae253828b02550c163c281ff0d9225c2176c2ed028604bc72f42ed860a3d02014c029102109e686c90b129aa3eb2132c5f5028e3b0a121c243213643741b68ecc8487090c847834d1d49090e15e805f1d8109061a9839f055a496407186a122c608242c341b18c02118c2c3419d831a0d1c3e840abac6e038c0178243033a0f949a5894307be0f448c58013126245040d881ff0526216419e80ab0bd906c60ce80e3005e090c1f2934b1286462c38893d3115e009c95e809f002611ec096419d81c60f448c5871111aa06740ff8229004e24ac92d85e5019a44a20ced18b0362004c498829310b202ac19c8027033906c6071802f04860f7ca7441a1a0a202fe81c83232089026e1918e8680f316bc09780b880371dcc3554013802601e404d801301c60994131829f10b201e41a8801b27da24ac2c783d10d16206c4a1802f115e4b5c362914312de0e5c3b681b11125026e071801b23aa4af408f819707ca0f040d08cf304ca098c14f8499017e026c26e84e50baa23f204dc0e304ca098c14f80bf07ca33cc1e08815109a1e9c1c286db0822448203cc01301c609949f6892b07a2216446a83bf0dd5004e132835700f2004c1208293005e206c4a181ff04524f4c457881b12860f0492d83e302ea54bc1e886c7004e24ac2c787df07820c742ea809b11da156c1c3889306321dcca3b9133014a0bb204dd05d0136167a120c26300f2004c40d89430fbe00bc1ab83c10692224c1cf82ad0ab605d41498177023e07fc476947b032e4f4c24f958f2b3222bc20291bf0a7209e203cc02f01c6090a009c8d5004e24ac2f2802f01c60f44380937112b2256c8bd8843108a004c4a18079074a224c0e3858f0f221db412085d7115e1ff427e95b68027004c017443f87260c84862443d9d820ca485c420f80e6083a00dc3130035107e25a854485d30ba420f443b805e061cb1b837510cd10e60ba81190b5d10de76a83931d4910d67128e27064238aa219c4331e4e3cac1918f34886710cc79283931e5910ce190833b1e5110be2178f131e160c84783442f885e3c141918f08885f0cec1c98f0288373a8c1848eb0880f423485b83291d7d0fde75783091d790f6e3b487ac86b70d6c19d8321213d0d6e8798323213106060dd818108c10b761908ea2857351741f6944c82b7063c331805d0d4e21cc43d815b26d10a5e02e866304d24aa2148c17d28ce061c557423d830e00ba11bc6830f2a1f4211ac18715b9082e0be81fe833f0d4435082b501063a320b2ced121c20cd4863415f81063b0a079c35b01e6411c2ae906081e715641ed40e381c61cac01740ed8b5e2ba2071c0750df6038a061d0f903fd01d6189815f00ea0e5c15c80e304160a5c14c84d12a5e1c3411a819f0a22099411a8229077e1344441807d01e603b411e875310fe4fb488c931104e901d60b2839f01c60a5c148829900ea0f04156812306a608dc3ad875107ee127203ac075052e0c4c1e28175004e030a03ac16504ca038c148829922f2134416e83510ea601d40e2841b0eb6146c3ac84068837106c1f2902501e63bd220dd00501e63bc216ec49902461d6c3a891b281db08a407980ed047a4f44266415f81c6082c0af416582f60592071c0e30e560c4c20d829705ba09940bd93d303fd0b76395815f86260b72071c72b078a0a5c20d83130152032414c87230fca01e41d280e3104a057c00b95f127da05ec0ff889310b22354312892a88471ec413e441b8e560c4c0bd88ae88333f040978f8288171b241fe4407856a40ba1fec29d031a1cd21fdc0fb0a7a04a21fbc2ad11b64d0c9a243ed8c86231a1b2d31106ca1faa1f5c18d00f500a6014881287c3171c3ce43cf9fee3f9c1908fe0877709ac986405f88a6017a1cac45500bd0e4e228805e870313dc02f43778b2a017a1b7c50100bd0db6227805e86d7113402f434d88b2017a1a3c58b00bd0d16224805e8683111c02f433b888a017a19ac44300bd0cce220805e865f10fc02f4329887a017a191c43b00bd0c8621c805e861310dc02f43038836017a17fc41900bd0bd622e805e85e3116c02f42e188ae017a15ac68d00bd0636344805e82f306340bc42678d720e4a087c313021d08c61fe826682231cf430b40bd822202f20cac1e90641044e0ca82b481c7038c11840458626011202ec05d02250b7e39b83328497092ca2542d98096105429a832c85ab207440642cb825e05147c542c78c861fba15ec44b00bd0ace12d8611279a09d2153c243005d0206040805e819f017c1e780c90dee255429080cf1e19083e33781e7841e10ca0efc1df03cd05561a7867282830d3c5904135826a05042f040fd81fa0404360413582aa215409a813f1c7d0a7627a805e828304cc0a0813d1c8d0a2e2548e1484e314a42a841c380be070c8e3865c8497174403c42418fba0f142ed84990b7a148c284423582f607fa0edc0b1001d030e35288570185028e051888a83730d4427940838106017a07dc49301f6017a0cec8d512621224495417f920224a40ed85e682e30ee4069412b894e3bdc2528ef88253123c197805e81671f9405941258702017a059c7230ace005a03cc7e5005e01e400b87230166043c8e940b38fca005c39182430626206c3a9870d23160b7c30184d102f60f14149831328da1e2a03cc2ad0756))))) (q (q (q (ReplayFast.packedGroup 6 0x18fc3208693022200bc0938189034a206c734849d019e255427f834721b106964b0822104f9062601786930312175c23a418985260622093c6930d2a14842ea86930d2a148408880af0c8618fc32081270932133c000854f00860f1c397411182221a4c34a81a50baa14820d2c6930d2a044429080af0cb206942b5859e834b02bc0d283c7102a0fa408841a58d26049a088c6930222049e41a871d2c6d044608880af10361a4c321863f052654fc4aa41118522087c321863f0d2a18240939052815f0f4431f8291015e04443048695043e414c3218127a10e088475c832900be04f413c41118bea044405786430c7e1a5411083f709b6496a088c0af043e0a4432286430c7e19043498833105a092c38e8427022217d40e68606822301f482990e712e60b0406481df1e1902be10f82910c8a190c31f86410d261a5431480af052e01f41bd8973022220b4125871d084e0324093822104120a8413182350582077c0d28e291de60cdc0f64235a07208d477c41a5889e3092093d08b046a3c42088c3e30c7e190c34a86930c8202bc14b829106f625cc2f881a5000213244168293053604441cd812721d2010c1ef439b8d2618fc3208695052202bc1bd84c90c860a5c4b981a5053604440648126822318fc32086950d260a44057837b0992190c14b8973053620b40d2822107360a341338701022203bc75d4127905a0a341cd8111024d0dee320863f07510a5e2fa882b10660e9424740af87a202bc21388270d262a2a0e6c4c104d502be349882d07a2125c28785f3015e1a5432286430c82153c1bd829706ee1524294854f098200040e68009007a471c266814f058239aa0e6c1cd24b605bc39743df87be1cba1bdc6950002087c322864106f606dc3974497a4920f4631f86410d260ea2057c63f0c821a4c05783a990560ea441940af843e0a4432186410d2a0f4481c904f04fa0c84057904487a31a4c1e8882d05260f44349850f04ce05ec189830487a3143c10f86450c861a5438e8651084e032411083d1092e08d477d805f1c4508d6255823b0469125e7ea805f1ccd0f46742815120750a5e416829300e106960d2869307a21a5410f82910c860a5c2fa82211d1213dc38b81371f150a5e349807b0d2a087c1488643044209f414b80811d090a5e0f480811d160c8474384db09b238c474886a704120a5c73b427da072413c02f8e88834b1a4c14886450c86190434a822100f606941e8827d0102125c16081531d91125e73987c91cd509f600085f50be201f4160828b1d7a083c0748f30834b1a4c03d820904420f4434a8001043e0a4432286430c7e190431481e9005a092c416828d0482044435185010bea17c403e8319092e0694107871710d209f427d912d00c24bcc72c450187a214042f9802d06f60f4400084c11cd21fd2280d24907a1114e2298eba89eb40e4822822109e913ee80290210f7a408a24bc6450522087c32186410d2a07a424b887310d6088427c4497843e0a44321869503d2088424a849709ed125624a8e7a892f125c27e8ea72166015c979866303a2101c9a682eb09f63e8227ec49700ca024c8a888c305d6101ca0b85731cb20ca47cb44fb8ae6505a21ec43d211d13e603e8319051611bc27bd039208a13d61948e8889e713cc0a7904289e70ca40a7904c89df13bc77044d1a03a0ca474144cd89a21332277d0a90652434a200ce951dbe3b847528e7500ba00e420044ed9d1640ec194904689d713ac1a0805f210113ae75983211d4913462688ea106423aba272c329218513461a0805f20f9133684b90bf06523b22261d25b23aa4994264882c896b117c0bc44b389b605ca253c4d921f912960328668892f125c8418e99068241d224bc49700be0ca485644979d4e0c8475a447f88fe421a24ad01306524062229c4532111124e26f853a891f229c29044898be61c1223fd0b106523ae2140c3770ee60a02148c6930d2a0a4423f848585c60e0403d40af898202ba23fc6430d260a441e8863f09e225ca11ac23518650a4624287e50d2a0a741b784f10c8618fc3208681005e1224148847f04ea17349d9863f0d2618243068b410f5a1e44001829304cd11fe260802e85230a741b7802f09e20a4423f439182fa2aba148c39106ee0d3c8c58af1240622c442187d30ee60a4458144898d2a0dbc01784f10c8618fc4b944858d2a0a741b784f10c8618fc3208485005e01344b98b3e890b1a541b7802f0d2a0a741b784f10c8618fc23f89730c8618fc3208b3f0ba2092c99a881916062d0425984c1056511fe4b98b2088e311c418483351d3d11c683d836d1d590e0e1c1836288bb52f43c18eda88b738842548e4a88b339241998e4288af116422b836d06d63a3222cd0391d120e5482844579d0a0bc481e4455826e3ee2229c32906da42ca228cec5066a42f2227c02d0d9231c2145c28b216a3af4194908a889b437c1b68ece88970dac1ca8eb8889307fc3658ba6888f1fc476d44438886111c19d83451d89111e75682f521791116758839520fd110e76790ef06824312220cedd21a20ca48524411880a3b1474f83931d9d1016202909305ea4272202c39500be43ba1fbc3f71d5a3b141908e9e87ef0fdc849834120f50fde02f832921790ce61b6834d21250c7621f909c863301f4a6e80391d310a2e145907d066a) (ReplayFast.packedGroup 6 0xba014c0b515b202e456a839f0aaa00bc06183c71042475c92d94c70051037638d80cd80c21a82061cae7018601ec05a8ad9005e122c572831303fe172c1ce925b019a57d41e285e501722b541cf855501ba0ab4057851900020e1c06c822722522b4a06ec9670aaa2b5c42b86a5077a058c10b82610dd61db4a1b8aba818700bc2e680b5237a2b6205ac0b515aa519c10540b5816a2b94017820b018603740fd8ad6816b0e2c05a40dd876a09ba061c20b0716226c4ac939115ce059c57280b581722b641a1802f0ee6030c06e8ae70ba6163c95e875d07a6046403d817712ce065456b811f034624d449f911b10924efc9018add15a602dc05a41a3805e1f4c2da818c832b0ed43cb86e51142189a06ec0b904162b62061c77301722b641a18170817300bc05c848b15c902e61a4858f01ba00bc05c8ae707de0bdc35f81fe81730e5c1a4858f01724ee406140dd805e1db43b9804d15c901560ff802f01ba16640ca80ad00aa068a0cac1ff032a2b5405781a382fa2b620cac0dd0b3207fc2c7802f069205f43b98ad9024f1afc17b40dd83fe00bc0be8ad9015e077cafa848b023216bc056cb3f156e02b457240bb80d2049a059d06520860c8c82640918cbe05ca009c091002600ba048d18b012247540489637016609340d6802f047a247c05d891b27a61fdc47940bb81660244b1b95d101ba11ec28880b7093502ce0ca9636812300bc0488013862605ec0094091812200bc0c385e6812300bc8e9802f0c7202cc11e809106ee519c480882f123e1dcc9f686110b3e1e44880821b21fd024605d94671202068c0d2882f123e1dcc0d880911dc2009c10d95830c2106c601786390346258406b93030c22006c14786e2834b00bc05986388177519c01786390166240448f80bb0ee6009c30885af026202e20d1c02f00a6474a0cac10f005d06261d994e882df483403088c682b7099c37b8002819f17342ce853f0a5a14f488a40afa7da0ab41a9839f02b6033c057415b82de0d4c017812302b61674368415b86a60e7c9a282ad04260794abb40af805e048c410816f0c16056c1a9839f268a038c41382ad02fe0794057802e82df00bc091882701c60ab41a9839f02de09040bf80cf031202be37b8605015d06260bf824100020ab41e08353073e0a4c1c3824f2942150409292ad284201ac30040cf883a5342057c0af0bea033a0bfd1d1036105be01785cd0b6a00ba0adc0e30d360824970858681e31dbc01740bb87160e5c48f40b581aa163203fc47108fd016e1b1845680a70c4ca3a8313075a014c017843b030e02ec05a805b00fe0c4c8ea92bd06ea199203fc02708d205fa02dc31312c5014e0c483ad0f86016c189807f032a464c05a80bb0ba605a413083d306fe0df40ad851d06c2094402980f1010614fc74a875b0eae115a078c7c306260d8402980f1032a174c28a861d02de18bc0ed81370eae3e4418b8ca683130c4c28e82a280ff016c0c3807f232602d405d83ad0ba605a413083d30626056c28e87c306c206e4151825100a603c47498597037503c63d881e10d46166c9868ca680b7464c05a80bb075a174c0b4826107a60c4c0ad80c10a3a1f0c078818717f22f6c6008beb03122ffc2e384b117fa145c35d879317c607d402d80dd08450626189851d24320a8a078c3ad0f862b048c980b50176174c0b4826107a62b440c4800f01e208c40b9418988ee519c55f416f8ba60c4c30e83610f62076c749415b8e7221440b9413d82f6061c5d341278b9a023442b85970e1104462e792e2819f033c08890c50612437a088c36b064642c2067d09d20f60ccc84340af815e10fc18e833b20f502be84990ef064642f2032c36f07020b8a030c0cf00c202bc10f86450c86190434a81e9044208240328ea52152405c7f1802b08de21a489691f925e642ac093908109b613642318111214d049e304860d22a24b2425240658c821914321812709a213bc2798e751d6600e4237806510d244b48fc84c722a2129477182eb0aaa505a093c6410c8a190c26d84d9029e38dc2008e828223198c02e934d1e39033e34a8061015e087c32286430c7e190431481e920e23f74821906b007208841048e9520220ca482684db09b23c8c0ad906e80c30a44057863f0d2643ac153863f0c8625cc0578645052201f410f86950c5207a40678db1207213d401c8221041209f474490050e2e3e2c0988f49022221a4896806120ae15bc135941709260082088cdb1034647d477c823900860324ac69257018e174c8e384a127c9033e11082910c8602bc34a8ec1048610f438b813d1f6102be3228291019e04442fa8695043e190c32081e9015e105c093822109f221a489684fd04121252093c0af082e1a543218291043e033c08885f509e902be34a8291043e033c08885f5015e411438b8f8b026e0b2c7448f4900da154a057c6950522000406781110bea17c4057820f029e05147538f61007a4d8a057d1d5015d044611080cf022217cc34a8001043e190c304812703123a2c74283211d0e05bc09d8e528313054427686b702df469ca5d4127819e02bc410821f0d26049c0b788a902aa0ab4a7f416f8d2a1a4c10f80af019e044409386d10be6208400091d5257a05bc1a5872f036e061c0bd8349171d049e4108a8a82234924067c0af0d2a000410f82910c86)) (q (ReplayFast.packedGroup 6 0x5540c3817b0f222ec2227c2170d42087c338866d079646c20c0d1d5030e06ea079c66d042e1a8410f8671064a160430880f3119a19ac16e88a928ce51dc0c0443f8302076a16ec46f089e10fc336846704aa0b747584467887e11cc0fa8471263e0b1c233447388de19b4238931f1dc511c6335830488df0544227c66d089e3b2c33590c1087e0ca484c8305058e0934233c20b0da208ae10f822a889f095421fc2170cd610fc1828064887f085c33690db216e0d0407a8ebe842f1d5c3ac821686770cec7b94437886e416c190903c886f105c1918436887b10f48244269a04e43c41348f34887b40dc1c99046887719bc213c19b00c1074e3e5887303a5108e21382e10845109e213832f057a41e2213c427210910e67b18f5b06463dca19dc33b06420e4c7b2433b9eba0cec7ab4437a0760cec81b4427864242ba211c3e906760e4c83a4421839a454a200c061028224521f7c52507ad001696083170cf2001211fc24d047d0fa61f4908320ee0ccc84843e987d242b419190d687d30c241b590ba80272014009426584ca004a088c11100250f8e244801287bf130c00943dd8df2004a05dc0bb0025033e067801285730ae400943d7a666004a1e8c5e90025037e06f8012878716ac00942d585aa004a02cc05900250ef68de80128217042c009416d82da004a142c285002503ae07580128317062c00940e781ce004a1d9c48b00250eb62e1801285af0b5c00943a98e76004a1cdc621002506be0d780128723141c00943878a3e004a1bec7bb0025091e123801286f721bc0094375a65e004a1b4c3d700250d2e37d801286871df4009433f8c5e004a198c65100250c762bb8012862f0cfc00943058786004a17bc3dd00250bce30c801285cf1b8400942d3a3b6004a161c65700250b0617b8012854f1934009429d8842004a14dc4830025097e12f8012852f4924009429188e6004a026c04d00250a26a268012850751240094281a7b6004a13fc8a3002509f67fa801284ef46ec0094273a48a004a137d187002509ae28c801284cf49ec009424fa33a004a126c5cd0025092e411801284872074009423d9032004a11ac829002508c64138012844f2084009421b8a26004a10cc50f0025085e2ff8012841717ec00942018bf2004a0ffc5f7002507ee2fa801283eb17cc00941ed8be2004a0f2c5ef0025078e2e9801283c3174400941cd8b9e004a0e2c34d21dd06de2338012836b06d40db8ebf06d63b4a0dbc39506da438a0d8c0130a1e06c40db90e31c0a0d343cd90f2836f004c28782f505e2436c6f7879a8363004c1fc850f1d7e3b4c17081b0836b427c75182f1211906c668e8ea30f363b2a0d6c333068a3afa0a3c14702863b12084c10900250696182817b0c09068e2ce80128337145c009419580261674000414b8e92052ca888e628297052c09f8f42830705447d941258bfa004a087cf971f420c8c7d540aba34e49ca032c065030602e2051c4910249018635080610d3101d61cf82e6805f1dcc79c91ec804f471c0049318802f25648bd80da802700bc00980750155004e8e9819512c202ac3918013002e1f9447c835d004e028c95e871328ee027c09680f923aa0f4c10083ad021d0656009802712c202ac39180170fca23e41ae80a3257a215c66a859f01025594745410f91f202ac3918013002e1f94013941724d2186c1ae8961014617648c5810f00a61a5c28a85d922821c4c27385b728f2154424087ec821f13840f140ab82f6043c0554183853a12120b3c2f500be42820b1c4371d990506350806122c5049e07680e300f503b61ce80b9277e251488c80ed024e18b401741278ff6003a076c0b9073a4efc4a291190e461ffc38080ed024e003c0ed87b1219e056c1448aea824f1bf4017850b036a00ba076c70127da03b2086c349050103b600780af2bea462c08c80ec817b137426d81028173043458993ed001e02e4581802f017a2c84afa811909162cfc1898aaf06921dcc2d7858f024e2d02086c0b916060cc415480bd16420c4c5578107005e122c1398b3e817300bc05e8b21078a496c0578b1301722d040b391d7104201ec141827f185e2bc4563868b038a40bc32b80dc817302f4590802f015e2c4c1cf848b167e0c4c55785cb073a496cafa806f017217342aa8163025a1db4294810d19ea15342e18550817b060c58180bd0796065205ec0bd167e00bc1618390817b0f540cd861103062c0c0a08b41017a2c4c1e584388337060c58193ed032b02f4589418382fa519c55740bd82822d04017817d155e11dc2e9800f0a4a165c05e837305e6086205ec5d3097a05dc05e8c8724c105060be802f155e1d7495e82d300f6475433e8b0302822b720b3c75d005d05060a08167072105061e983d5005e0edc57893dd0282060c30f8390830701ec01794a3167e066c3f481830cb62aba0b3c1672bda2cfa0c4c79115a1034e826814f028a04e47598f6b0cbe3ea205ac3490ee6163c01780d31642171c46e894b10861b9405a87ce81a70d243b981951656034c0c485ae832b4eac01740b5838e1e245878b2b103a517a014c0c315b200a4007802f016a2b9c0be82d703fd02d60618ad9016a00a400793ed15ae05f40ff802f28ce0da456a8ad304ee168c572882300f502d601480b5001d030e0178029017318b400740b59fea) (q (ReplayFast.packedGroup 6 0x9762b8853f05d9096612482f105ea43646fa84d30a8a051c7ba425384a637a43cd425383f60a72124c681080a0bc484381fb214908fe7ce81371d3d085e10b833306d63d5a10bcf6506123d720d5c4591c8903ce0d58217047e03cc1b5833320fd08fe1bb8217047e06ac0fd90ab0646435211fc35b2181085e0e183770082085c04680691f6a4afc1bb813920c1085e0d582170a7e08fc0e1812f028a09241998fa72096087495742498082415c7d7821d252d08fe7b483331ee1031e12688e524e212e40634217838601048f981fb0a7e10620e1c1ab06ee11c40e181ac83df111419183451d4506b60d68eb105e242da0e1c1fb21aa07ec1a28ee283570ddc87990c903563b4c194909f028607ba0d5d0c90356438c184909f06ee43cc0e181ef8a7e3dea0e1c1c3025e3eea0e1c1ab21c60c2484f804123e506ae1bb90f303f6442a0b3d0ab21aa0ca47714163880e106c1b6833520fd04ee1a283331c89044e337806081af0934296805a817f19ac030407382c6059c87a83952135013e02790cb21020e54759404f809e0c8c1a28ea480b70f8c2de81950415013e76a832921410126275909b09ca3b32021c3b9063500ee00c805a806300ec946875100e600c40f681fb0002010ca6a857100ee4a6c29787f1010a09c43cf80d70045010e01d8073006247cc3a88065251a07ec094863f22c6018435084070a5e1fc41458129043e1ef427a403b8ea201cc01881fb007608c437b852f00c2535402181290c9248f437840438526025201dc03b00121d44039803103da07ec0008065009e39e4024804300fa063c04281290c7e458c0b7941300c21a84203845304721bbc32a852f03d20a043f8828b050e18ec3af813b03ee21a43e686ff0e0601ec0bd8bd4810b15c4939853125f9013e01d80090ea201cc01881ed03f600040d581ef009e021409484570ae205140e14085800200c40fd81ed00e61d4401d81ab010a07bc0278009001a0eb4324853d0a5a05842de88570d5e044c8c5931325fa138c05f82a2810b0214a6a81290c9214b448786f483df4f6447286f6809f00240f78217009e192429681610b7a215c3ed86af07961bd437882490f7d085e004800d075a04a4a6a85712aae02143ed83cb04b907be12c80c883571d4401d8073006207ec0b7941300c21a8438b81ab0a5e0a043f8821f017f00c40f688e50ea201940fd86b905ca096414381f70206096c05f8081183603d60a28e44817f01ec0aa87b308463be201dc75101ea00ec01e9271120a1d44039803103f602fca6a84630a5e1fc40328095027a08740f787c109d21ee482a40bf807a24143a8803103f64afc03281ef017e05141f441ef9eda051482841e7816a05f45538ab90b5e2ada0ecc74702fa223205acb29016a2bfa00dc18702f62e3c5d8801b175d0756550817d158506a61f48f6c832f0ccc7cd416da4e20fcc2c640738ea201ca0b4ce591caa0dac72e4073806207ec039923d02d214fc1d68649120a14f43788065046216e4187817482d305a437b8231151505a60b98073006207ec0b486a1012a04a20b4c253047207a40b4803100ce154c032807303f6088495f82ca82d300c40fd806500e648f4094863f22c605bc03086710de2101c273865503aa12543f885b70516160c09d825b10d244b43cb81d082770c64af3807c81e742dc8718323211901ce01881ed000201cc2978679086210b43f9806502e605d497e83cb046207ec14081ed01e614c421f8faf025e3dc2079c42902d101ce01881ed000205cc03981e6806304ec1ff803100c203cc297839b03c2111a048c10108cd00c601883ff0276000414b84d309b605cc075826500ee0404989403187fe04ec051821704ca0244018890318a102461ff81f5027615242a78031012104f609e80b882770e141f283ff0c9204ec2978e0d105a4a9411f89051cf21b040d483848277462c12683ff088e149c09d86d9054104ee0008e79251a1314482824d24e20ffc0f78297027609dc3f8864902da10f40cb91d10cf6076421f84719d9643cc1a290c0887b0184338819687ff1d3c14b41ef8c920ffc3f8816d03dd0ffe11f81ee870b39e448286d0835346d4a3b41978012003436086d108ce215c989831509ba0e1433f40f380c214bc3f8866f03ea07ec0798548806307ec079852900621bdc13b8231032d00c626e813b052614a40fd80f30146314429285270276065c11e852f087a153c3238e51006206a41d383ff0c36205410e94b0887b028c32f92bc832f028c41687f10a9e00f40cb40f38a5214940fd816f00c214bc628823100c203cc0308197070a215a21bc437087909960fa81fb281216420f7c34704b504ee04a81fb04ca04ec04a81fb285a39e436086d100a61a841f5918b283e07bc0bd818d16c5119e26d91a72625099635080a309b6462c92d82a28277025435081f503f600042388ec304ca04ec72484671cb911c609b81510286060c7b984679cf2028c055c07709b602aa0fbc1f702f6061c5bf4423a34205f40c38ab885971a7416583e99ec20c8c7ac42dd849a1c2210bc42307d1060616e82170cd619b4079838528ee0604227c82d053506063db82a70302076a1c2c0f3042e1a84110821f05ba19ac3098609089e119c1c2846f85360f2c3f0882c88cf0e149f686110da20d1c93e804b09da) (ReplayFast.packedGroup 6 0x246029818702f6068c0408055012a05845ac805b06a20ad438b80f4810b00240d1809502c204a41dd816280a703140b0800f0346014c042814f026e020c0488aa12bea0ecc92d83c5159e049c2d7834b00022afc1f5839f06360efc06c8abc810b058402a80090346025412680c70a6204f402d815124b6042c0378d15010a0b240944151834602540b08151077603d41a8949482a300240d180951da61a8438b819b02c5016eafa805a827b031c29880550012068c04a8161049a1a040a8817502e60dfc1e592fd0f62070a063c0550012068c04a8161027a031c0a8805b82ea0f2c1b081b900b5054634081a302a2118c0aec12903f6013a04dc09b1d0905463408d1d036a01740f740c78012068c04a8161018e04bc0a281470776398438b816303f6059a0a3c0f51cb904f602a81a3012a0584afa810b01c60fac063814501e9042e0d1824d077a1a8207aced31d1a035e18a87b0818b01540d1809502c209345688083056a014c55c817d16560ecc5aa85cb077a1a8406287b11da5031e0d1809502c239241dd8e4c80ab014c02a8161001e035c0be80c70f222caa06bc7911571031e02a8161001e068c12687910766003c0c480b1012a2d542e583bd018b0ad40cf8353021a2c3202ac16100aa01d630883b304e901563c881a302c201d415a818702f6015402981a3012a09345d880c505061a845ea836f1d6d03160d1809503f6066c3508ed480eb01d43c8817b00a62d9203ac73302f62d7a02ac081001e020c0c4400983460024000852d00aa02540b08075046a090c29f840f0842031c048846906c206e421f805b8f623a4a02ac00900ea08d40d180010a7e14b406780910a5a14fc0d18001019e0314296824d03460024000805b017214fc04a80750ea2002c20e82350a7a015422d84a901ae389c0a292fd1c4649941c1405580b614b429f800903460004067809500ea05843a8800b083a08d412d81fb0a7a01f40128e2906c60d8411d848d00a9035e02d80b90012068c04a80750ea2002c2548333259a38b202dc52d0a7e00240d18001019e01d411a805b070204f2067c24d24e223942de80472aa90316023809c80b7068c04a807500121d44005841d049608d40fd853f0a7a00941b1836128ce123402d40758346002400081fb0a7e14b429e809502c2093435080c5083a0194018807d019e009475b8ebd1c8a0fac0bd8187058a04bc2de8e5900a60f7c03784e30fb623445d680750059033e350808107d6009a062c52d03460cb204ec52d049a16f4394809c80130b4c0d180090a5a017e12682c8803f038c1f383a10dee069400540098a7e14b429e81a3049a0b4c00f841d0012035c1c1405b830e05ec2248bae803f0b4c0ca84ba80130b4c29f852d03460934067801901ea48e402d819b034614fc04a801f02c2135c02f800d00124c4a02fc1a30942135c35080950a7e017c062880307d503d629681a3049a035e1b982cf00b50246041808103a901fe7448e8706663a3202cc0590341017e7a68143025e3a3494b8f8e80b30164184836b2091016681e8333206d009e0a18f6c804b03d4744401d8286053c7a4400b804a000c00583350682436400e807f0a7e050c7b7402580160074001807f21620d34228853f02863d9a005c01d000601fc012800b1dba0fb4182400b803a000c03f80251d5a3ae419784510a7e4c64032804702c209341598e2f0012002c72582ed10ee09fc2c6896b02ba215c55c831508d90096001801d004a3ab475c83331d9d009601282f1066a4312012d0df068a42c2001c01d0006009422181fb22120d148684025804a00741fb81fb08810096321802500060b640a381511ee900960ca853f0c8611e4006800905da21dc06b8161025a0c341674003803a00942218ec51d5a000c33684268007093400182a70aae0aca012c1fb1db9007600e802507f2104401380591a2e0174269853b05d901760f2805c80b307941ca8dff00b2017603b809104c901661ca8454804f009400e844b089900963378427003a009c01280591d720af476281ed1db9016600e8027004a017c1b690d903da43aa013cd1706da37a2012c2010e2e083c0b9401d804a0924013801d039a086424c80590512042c8d5816f0b59016610c879b2a7d0076012801d004f37fc6e5864303f90076012805909a606fc075825d083a136c26c91d1004e0074129805c837f01640cd80250226427202cc0590492421c19c8025213a1c5c11f40598492009402c80eb004e093486f85bd069a14b48774059883a092401284e109be01648e8802721be00741a690ef0a7a14fc02ecffd1e6e440c81691051ef20174897803480b3127c26f84e10b660924012842d02c20164085c1c521bd01660ff8643263206fc02c810b0ec60ac43ab91608493009474f8ecf1a2e190c1248415049a00248e391ab02c2134c10042499a2e12648d4852d2ade132c15c4025804a3a7c68b82491d8a0b8475c82591db2097626991be84b309243e28ec484a7134c2a2424984ba345c340879b23a23a0468b841d0a7e39bc00e8e4b049a14f429692fd1db216f4719803509be21a42098ed6804b0bc4124808304b209748e88253083a14fc126853d0a5a09947b7813100490996269805a804b0bc417a84171bd2407c03e90e704f24bf401a86751e5e21a4872912d0049)))) (q (q (ReplayFast.packedGroup 6 0x14612685250115013e0cd8009052d00e601c808100a1012e12691a7054d01260448087004500d6292816101020ddc0c6812708023b0a001c003257e01241698035000601d4025803d118204e4059404b809601d2024c00300ea012404a8223009704e40de4049800600f405340358136000e001804900960b4c0cd8075009e018c08981410d4219c40b381e9026e3acc01a8e82809f000c169817900021a0422f804e8097000c169819b0002018402584b5009d018e09b8ed48097000c024c53f02f100d617c855d00c5000e169803500e6052c025837700e6066c76690f5068a0204861807b08ca000c39284a6806b066c04184170092052c2a392c1006a0d1c03581412201020e03a8083087604fc75940838336044c861407580ea3ec410c80751f62086c0418fbd010a3ea419183451f3e026c731408580ea12cc7d84083810601d412a8fb0810701d47d8819b1cc6086c0898fa902f20ca41638f9e80fb0934644407589e20b4a035c55d0aae3eda034c0412ac9019e056868f01460604030405b897e107c938405180e607d409780a309a60f8c07e84db02e600fe03b8466807301cc018800b0336028c26c807b00723b1c3928ec28073066c05184db09b201cc018800b007207d40008395028604dc7b980ab030500e674d90911e4e4254074872500f500de07d8ec30102020c26b807b0c0a02e43628acf050e053c57c905b040a09a2013d2710972033a003c0150146016430892bf086e009c04a81e904260d1c051865f257e10dc00380371f460c8c7cc403781464afc09c8436800f028c2a98067086601ac02883cf217642447d99027031e18f401c809310e621e48c0886b286608e420184a32bbe046c2178097000d009e01380590c220054051819b0656016c19d80752176424418182ff006e0f3c03e8869225a00fc0f48207204e024c0e88fb305d60fc201fc85b225a005401380590c2242ec18180a303360a8c131803f2b0e09ec2178433012e0394068403fa176062478b9026806f424401b80a30406084c01f902705460a94671808f0322098c128843300d210bc04b8fb301ee0bbc0e9407f8a520f5a03ec2bf26a2069c0f4935c80b7016c03ac0590291016e00a81451eb60c8c7b14059802a028c95f843700b2054c0a2843880b30054051865f2be9005601381fb009e4afc0598015007a034c0a28f5f06463df202ac1fb0621014e0fd81e50336070406540278252014c034807f0272009a029c1290aa604a40628027a57e016200dc075082e015401380950336016c03e82350496090c96c828f03ee005401e8053018a04641f8805906aa006c0f3407d83360b4a02dc0ad004d015604d8026809b019c9b180410109009e013841701b100d6308804d04e9009e20b819b01f604a429f80250a7a043c00481e90a5a015401383451a2246a420e807d006a21a489687b90f8e06b47448ec1040a090cabf8e7a804f015420b819b01f604a429f80271d6d015620b819b01f6002414781290a7a043c29680c706660cd48d4841d028e089402d8055249a1ef47694147882e066c07d81290a7e009400481e90a7a043c1998335018e038c308852d23521074736803510d244b419582051cfe4544175811d06ba33dc1b4946703b2051a0cbc24305a506563b988dd1f7e071a0c5c39f2bea496c03794e2831310dc0c481f903e63f1c1918fc483130f3c0f5902720360c8480a416f87ca082a0b4c313173205ec5854165817a496a0b1c24d001207fa0aec21b00c1054614e83050ece46a20a6c1e1052105261a38610817f050405f880c81cb10cc072842e827b012c92d830104c104ee10d82668267149420040798ee60e5c03c40cd849a0a42054c19b0226066c066819b01520a4c35040a9894603240548e2b1c4610d40a687ef1c4104c602781411dc502b60c5803d0cbe029e9b18172811b02b404680a9014e2f0a046c0ad0152310a00ad363011a05cc00a92b4825f345468683931a25049e0b082dc8223068c148410f82ca043c1a283331d79043e75782f12169042e0cd826e81eb09341ba40e787de4b0432f80a281b31d5c3a080e681af0a740b7830480a701fc0978052818f031c19a82f11bb1031e68a83331a1d01b60368085a9ce093a03fc10f010a01fc7ca40c5828a014a04dc0411175024623487b50221011e023804b24e102161b583091f4901760ca805c80ff065c087405581f614fc02a802480b701fc02d904505e2412202dc345066a414202ac0550b7204c40a483351f110156012807f0b7204cc72e83331cad00960d580551eca0cd47b6401d803a009202ac1ab02760bc47b04053842e06a201dc2ad23a24f1ca8940098012068c04a803b02ba068c3908018807700640b081a3049a1a84121827f0e7e0b5401085a48033014c00c81a3010201540048095007604e407186a100b607ec0ca95f500ba013a02dc00903460254042809102d100ee02981610032068c0408055012a016c01d8009034602541268283010a1a84048c463036900ee0d181610102002404a819500ba00ec07a81c301ae026a01dc1a3271d00660298055034602540b0808102f6061c01d801916b2016c1a882b5271e03d200cc03b03f6014c0d18081012a519c1b180191d2900ee0d1805301020154004809502c20214048946706c6006401d83bb1d25) (q (ReplayFast.packedGroup 6 0x1940c68377012e100404790d706ba022c18a804a80e7005c03d818d06ee100405990f4800b0f540488611000a0584292807304fa0534059c01700b201ec0c6837700621004877407387aa024430883b5069e02cc459817d01562adc16b807281670f54048861102c20ed405a80ab016502d600b8667089d001635c80b5000a52f400b87ff07aa0244308882d04f9001600b8059016a1ffc05c807b0d8a0f540488611000a20b40b0817d05362ada002c01700b202d405c807b0d9200a435c83af299e0bac1ea835d0122184405b877f0ef2058411782b72b420b4403f8005026902de00b807b07aa024430882eb06ba0d3c0b08525012e10ac05b817d154d02de1a7838b02fa0aa441c82fd154902d600b8059017201ec36480290d720f54048861105d60d3c05a835d016e121c11e817d02c2149455c842b012d02de00b8059017201ec36283d5012218445aa817d05ae2ada05ac01700b202e403d86c50d7252f4a3380b382fa2ada051caa70cce2c32048c3b5069e1e5c08e816b0156024444d8897116224cc1ec86e507121db405980b48123005c1da807b012202ac3cb8059023a05ac2c7834f01721f54119836703260aac0e48831115a22c411688430dca028c3e840b5802e01ec02c80b9113a211409d83fc8157005c02c834f00f60f8405c4091802e016408e8797076a0d3c03d80b902d60f8400b811d0f2e163c1da834f00f602441ec88ad1162225c47088430faa08cc06d86e5081a1f441558f170d0a1d2a048c01700f602443cb858f076a0d3c1ea836707120e341c787d50052226444e889f112e234c42288e910be24cc0ce86e50fa208dc052876d04ce13c405580b38d72533c47f9467161502ae00b807b0d0a04742c7879701b6016405c8731095e02ac45b88bd1232247412b8776815720dcb088156814b016405286ef08462adc1e9824681471a143aa4091869e0482035c06b000d01ce00b81e307aa2d5441683070146082a031c01704720f541bd82a080b306dc0d18017043201641ea8001063a46a43cd81b32bd6093a02cc05903460bcc02cc1b7002e01cc02c8063053a20b4595850d001e1e440fd87dd01224d1a031c1b700e6016400b81a3043212643ef853b0f3646a429c92dd093a037caf54059816a06dc0d1821900b21434007879100120d5c000809100c602ac192820901e502ae000815080c70f048e8831f00c60c92048c017012202ac0368113297619e40da40ab81ae001a048c40f0a5a12dc0484097802e06341bb840120b501660db816100b22d5411883a5066256040044059802e01ec007858f04d6063404b8ab90b960434586817f073e0ab41a9824100b253340db4097802e01ec135818d0182519c014886d161901ce04b80b3016a2c7419e925b2bea0ecc1e2831300de2d5455c80ab001e076c42b86a5025a163c9db826101fe04043b6877307862c340398008815702acafa40b5844e0a72059c50d012e0d7c59540ab83ba00040e684990ada06da04bc0972bea0f140e68499043206dc0558267000102ae2b687f4812f2c3c1358001039a025c3088499036e46a42b4856b01ae1e4c079409784d600041a3809705f5021e00b8086807f042401f40a7849a449a025c04b062d024e00b8132800b0584002408f849a1172045c161114901de12683f480d70584073404f82c20fba022c04f0d41006e084825e802f066c035810b011e0b9c13a80a7002e066c00d81e3024a011403b826728ce00c4056800b01161fdc9a38119048a16bc61c86cb197d022e64b807918d501de0cd82e7014e006c07a810b011e09d400b8077192e157c1bc808a80ef011403c8267000201da045c093192d01dea33809318d5006e00b8077014e02ac9a3811901ea1614085808f05ce09d40cd817b1762099c00d885322f62564a7b808b16fd02ae0bd8b9a814f061c03b40938796259c9a38177023e02dc0b640278a5a14fc0134077802e0b9c0cd80770126029c55481e3040209fc58e816128ce09d403c8afc814f005c04980e302fa2c3a051c1610c21024e03b819b0796259c0ba8177023e0934092820101261fdc2af802906f2099c0b680ad016e02e436580608127023c049804f05322cac0be8ab881270b9c027829927da0f2c0ba811904ea05dc03b819b012602d42c7835507522aac2e582670036214c471917b223625641b294f70eda0ba4576409385ce4fb413a83cb02ea04640cd829704ce161400d826d272101de00b82e7009e066c58d8299165201dc55b81e3040209fc2c28b5507964fb40ba827502324e444ac826722f6006c429407785ce013c14c817d1651005e0718093030e024c19b82eb05ce066c0858275023a1e5c0be824d0402005c04787b1009e066c0d1946700360d748258f910e2e01dc05d81b5052a06c41ee401783360b9c13a808f049a08042c78ab903464e4400d80168127066c13782e70126066c13a858f023a1e5c1c3801b01b645ec4ac90cf032e2caa049c08f0125025e29191a881270e1c173810b04ea04742c7809302f60cf4175801b0102036c475917b11c221844ac893302ae0414867878f199e06bc63d87730dc9024e0cd82eb04de06ea047c19b032d022e147804e810f1bdc0d28ee4810b0594137408387821cba03ac291006101ce1cf840880d708d416940638cf20f6a030c0310015) (ReplayFast.packedGroup 6 0x160178004800700bc09d8003001e1844002c005005600a2007c003002604ec02c802f005600a45d8818d23162dfc380915b29ed000e009813b00b200040258377015a008c0078003053609f419f802b004e01743088071231622343fb80148047519c1d8855f119a0d747448e8b03f61cb2009c26b053a00ac0078001005e004c0148bb1000a014c30885e5006a0cac1a88349067a2d645c78b9b075652f43c182ad055e075c35c958f004648bc1e48b7e806b00bc01480050c22063418d83bf063a2dfa018ce8b00623bea00bc01708d601b200bc04d05ed001600280170069019e00b806680e3005c098406581520012031c0170349016600b806480af005c06e405386de0012025c081000901160c280048087005c0a04039802e01c201bc0171ca100ce00b86f6806303bc002402d802e00b2017c17b000900ae0c380048053005c5d64021802e2f4a00cc01717a9005600b82a08023005c171400f802e20b2005c01703c60b342c686ef01aa0a82002c13b000a0ecc00b824d0016003c0008005002a1ffc02c807b0f22063400c8021015e1ec492d95f5078a056c35288570fea0a4c00885b70012029a010c01700b2001400a80b900f6008407685c7032a2a9a010c015000a05a41a4831b077e462c57c401986260012005c161002e01ec005820b06ee16c4200818d21e9002e02c80310032049c0054019802e000402c807b06ee0634126826f0126049c075807d234e135401b4005802e00643088059000a02e403d824d04fa14940b0837d00621c2400586c5165200a40aa809727da0d7200cc021000a0064594802980b21b7ca5e813b0061008600b8005002a01ec0aa918b15da0efc18d813b031900660028059002a02e42e38019032a212c5554019802e00542f28059000a02e403d839d0576462c5764015802e016405c802b004200641188b550b8e01ec362824d005e2c343b98349002a00a44b7402f802e016405c807b0056008400c823116aa1b140788ab90bd62534422802f15a20024345829709e21cd2017c017005601ec010801904622d5402c80b901e22ae42f5894d110a0a3457d870f0526030a00cc02b004200641d98b548033005c015807b00b202e400c8b1d005e2ae42f5894b1086093419e820b058609f42c2818d03b61f42017c02b00b202e42e38021274e03c408284ad1619006600b802b00f6016401080b900322ae42f5894d108a0b0c00b807b00b202e436283fc80330e8c14d9581003100ae00b8021058200ac3d4800f0b1e00cc113807b005e0a4c01c8acf0d16005c1618009017e02540af40398042089c015802f0526066402c82c10f52003c2c78fd30066010c16f8649058600240b180950071010e00b807b00b202e43628021044e00ac017829305821ea4007858f001243ea017c01700b20084160802b0f52003c2c787890d1e00cc113807b0186181437b80c9005e038478c80af03bd00be00b805901921bdc302808d1e3100ae00b80210d1e00cc1e3822700b202e403d802b0186181437b80c9068600bc55b8af9163602340ac83990e1e08a469a887f20620a7c6248168805f005c02c80b900f64e644a688450586102a015c021049a0a4c00483d080430014595802104ee01541404021804204ec1bb4021802e0014594807b00b202e40158aab0bd6252c42185c70d8a04ec032818d021a0c2c57f86fd00421f443c494768043005c02c832b11520f343ba803b00420374018806b0136002a015c017000a078c02c8015017201ec59486c528ce2bfc0aa802f005304440c640158b0a0a441bb4005802e001403d802b03460584000818d001e010c014804516aa2c6c1e680dd0e4200540be8027156d011600b802b034601ec02c80b90d8a1a4488e83fc8053005c03d802b02c2003c0d1818d008600141ea817d0096018c02280288097014c1404045963a1fdc55c402b849a082c1a7804b001e01142c7800507aa01cc3ff87df047a00ac03a817d00ae02ac3b983b701460e9ca3382151549015e05a8ab68057005c02c860528ea0a8413186f7002e07a403d905d21de081410e8211031a40a47628ff900ae072c015876480eb199c00b817d00b20d3c03d80b9156e1b142e380ab12de0edc3458aa5050e2a82039c0170096003c1ea882d00c600a403a83af299e1db4039834f02e1018e1a7838d02fa0c1c0318ab8808b011414b4043869e010a022c01702ba012c00786550c1201dc336866f0ce20a5c045808f043e086c022408f802e01642c78005069e01ec1ea80b9208e4184803905d0f221e340c886c50d921b0c35e80290fae05f412a8873014a454477d81e926aa07c2045c24d041601d602c824d00e901de14b801700ee184c304861500b2012c007858f000a01ec05c821b031a43d487786c5011608f40e78b1a8117005c02c80b900f6012c007858f21de1b2401490f5069e0f5441683af299e1db43e9893322324e440394077802e0164025800f0b1e01ec14b821b031a00c487a4073802e01cc1ea817d08de2ae2039c04b001e163c002834f07aa02c43d8817d20c20dc4554404b802e012c292800500b201ec1ea80b900ee2c6c362807305861b34212882d1016040a03bc3d50096022c00b80770585022e00b852500f606341bb840121ea01de03b882c8097005c2928059069e0f5403d87dd019a))) (q (ReplayFast.packedGroup 4 0xc0b786d0800f04ec0038001000657d407c925b00de093408a8085010604b2003c00324b609340068201017a000c189824d001a08041bb804b000a002c017820d078a000409e925b09b6001c115803100ca0d240db8b92801b000c0058001041a08c400281fb001214ec14980450692126401c80608017000c126925b00360a1426b8124800b002c001925b02764d8c020800d012a0f144b394e7000a0d24afa83b3052646dc1108017002200cc126806b007e04aa005c13b012a00141a480032bea0ecc189818d001602ec1498357006608840319062800b0014005c26b002d001600195f524b60934002839f00160d6410994e1001e062c05d852504de012408480a10b79003e12695f5022e00f432f80830212099a005c003078a259cafa800900a22144995811723310016126800500120a4404a40058006496c18980992bea0ecc00281a304ce022423e927d0722013c03f803729ea0a4c1ab803903be0b6a002c0030766496c18980992bea197c05d829306ae00cc01c81df010e051477e40038006001400583d30fbe068c01380570e4201aa005c09f23aa199c3ef827302761c84033805b008e495c00540058276000c1e9802f06ee012c02b8005001e00ac014818d00a63b0c02a8eb6801f0f4c02b8069290601ac94d832728ed) (q (ReplayFast.packedGroup 3 0x4c004806b013a051402f804505a500260018011078a002c00393a700ae002401784608013003c00480430026012c0028145043e3a4a009c0110096000c1e2800b000e4e9c002802f0026010c02b84611c99004e0018007000a496c000824d001a4bf4164802480230584007c00324b6093414b8109266e00361268003078a002c2db85250fe9002e00183c1000e0014005860b06a6048c36881fb03460584120803b07f5002e12680030016068c004816106ae003400183c107ce0e9400393a7000a0a7400f400d8096000c00393a7000a089c11881fb04b60074029802d069238fc083802100f20062005c007000a) (ReplayFast.packedGroup 0 0x3c0d180032bea496c007800b000e4e9c00280010022215c126800d25fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38196 : (runProg 6 (evenMask 217) (s38196,get4 s38196 0) p38196).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 53] [60] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h60 h64 h72 h76 h79 h80 h88 h103 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s38196 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3229,(R Z7565 u64 64),(R u1 Z3 1)⟩,⟨(R u88 Z1016 88),Z4336,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R Z1736 u42 42),Z5372,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2490 49),Z6660,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u12 Z159 12),Z3528,(R Z7740 u64 64),(R u12 Z159 12)⟩,⟨Z1190,Z4616,Z1190,Z1190⟩,⟨Z1859,Z5621,Z1859,Z1859⟩,⟨Z2628,Z6813,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z447 65),Z3769,(R Z7832 u64 64),(R u65 Z447 65)⟩,⟨Z1384,(R Z4828 u72 72),Z1384,Z1384⟩,⟨Z2049,Z5960,Z2049,Z2049⟩,⟨Z2796,(R Z6991 u64 64),Z2796,Z2796⟩⟩,⟨⟨(R u16 Z791 16),(R Z4011 u72 72),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u93 Z1493 93),Z5105,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2240 u111 111),Z6352,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z2990,(R Z7291 u64 64),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3300,Z7609,(R u65 Z32 65)⟩,⟨(R u88 Z1034 88),Z4431,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1789,Z5417,Z1789,Z1789⟩,⟨(R u113 Z2518 113),Z6714,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3579,(R Z7758 u64 64),(R u65 Z233 65)⟩,⟨(R u88 (R Z1251 u72 72) 88),(R Z4752 u72 72),(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5675,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2679 u124 124),Z6845,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u79 Z551 79),Z3826,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1408,(R Z4850 u72 72),Z1408,Z1408⟩,⟨(R Z2082 u72 72),(R Z6028 u64 64),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2835,Z7087,Z2835,Z2835⟩⟩,⟨⟨Z904,(R Z4046 u72 72),Z904,Z904⟩,⟨(R u93 Z1528 93),Z5133,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2297 45),Z6428,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3038,Z7362,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3328,Z7695,(R u65 Z65 65)⟩,⟨(R Z1119 u24 24),Z4519,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1824,Z5476,Z1824,Z1824⟩,⟨(R u113 Z2550 113),Z6754,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z293,Z3641,Z7780,Z293⟩,⟨Z1322,(R Z4787 u72 72),Z1322,Z1322⟩,⟨Z1964,Z5738,Z1964,Z1964⟩,⟨Z2743,(R Z6862 u64 64),Z2743,Z2743⟩⟩,⟨⟨(R u12 Z575 12),Z3866,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u12 Z1425 12),(R Z4875 u72 72),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u106 Z2178 106),Z6120,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u88 Z2873 88),Z7183,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z934,Z4167,Z934,Z934⟩,⟨(R u93 Z1580 93),Z5161,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2331 45),(R Z6532 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u60 Z3061 60),(R Z7397 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3439,Z7716,(R u1 Z102 1)⟩,⟨Z1146,Z4568,Z1146,Z1146⟩,⟨Z1841,Z5550,Z1841,Z1841⟩,⟨(R u49 Z2587 49),Z6777,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z3716,Z7805,(R u103 (R u79 Z346 79) 103)⟩,⟨Z1355,(R Z4808 u72 72),Z1355,Z1355⟩,⟨(R u103 Z2016 103),Z5802,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2773,(R Z6882 u64 64),Z2773,Z2773⟩⟩,⟨⟨Z714,(R Z3978 u72 72),Z714,Z714⟩,⟨(R (R Z1464 u76 76) u124 124),Z5083,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨Z2212,Z6212,Z2212,Z2212⟩,⟨(R u49 Z2908 49),Z7257,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z984,Z4280,Z984,Z984⟩,⟨(R u88 Z1643 88),Z5340,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u45 Z2383 45),Z6596,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7525,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3235 u64 64),Z7582,(R u65 Z19 65)⟩,⟨(R u88 Z1022 88),Z4356,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1751,Z5378,Z1751,Z1751⟩,⟨(R u113 Z2506 113),Z6676,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z183,Z3536,Z7744,Z183⟩,⟨(R u88 Z1229 88),Z4687,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1863,Z5646,Z1863,Z1863⟩,⟨(R u60 Z2645 60),Z6831,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z491,Z3794,(R Z7836 u64 64),Z491⟩,⟨Z1390,(R Z4834 u72 72),Z1390,Z1390⟩,⟨(R Z2053 u39 39),Z5980,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R Z2813 u39 39),Z7002,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u16 (R u12 Z795 12) 16),(R Z4016 u72 72),(R u16 (R u12 Z795 12) 16),(R u16 (R u12 Z795 12) 16)⟩,⟨Z1500,Z5111,Z1500,Z1500⟩,⟨(R u12 Z2249 12),Z6376,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2999,Z7344,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3310,Z7613,(R u1 Z37 1)⟩,⟨(R u29 Z1044 29),Z4454,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1799,Z5438,Z1799,Z1799⟩,⟨Z2522,Z6723,Z2522,Z2522⟩⟩,⟨⟨Z262,Z3596,(R Z7767 u64 64),Z262⟩,⟨(R u29 Z1255 29),(R Z4756 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1940,Z5701,Z1940,Z1940⟩,⟨(R u49 Z2694 49),Z6849,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u79 Z557 79),Z3830,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1412,(R Z4857 u72 72),Z1412,Z1412⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6060,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2846,Z7131,Z2846,Z2846⟩⟩,⟨⟨Z920,Z4130,Z920,Z920⟩,⟨(R u93 Z1532 93),Z5142,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2302 45),Z6444,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3044,(R Z7369 u64 64),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3339,Z7699,(R u65 Z69 65)⟩,⟨(R u88 Z1125 88),Z4535,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1828,Z5501,Z1828,Z1828⟩,⟨(R u113 Z2554 113),Z6758,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3649,Z7785,(R Z297 u72 72)⟩,⟨Z1330,(R Z4793 u72 72),Z1330,Z1330⟩,⟨Z1971,Z5743,Z1971,Z1971⟩,⟨Z2750,Z6866,Z2750,Z2750⟩⟩,⟨⟨(R u12 Z579 12),Z3875,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u60 (R u12 Z1429 12) 60),(R Z4893 u72 72),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u106 Z2183 106),Z6140,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2877,Z7240,Z2877,Z2877⟩⟩,⟨⟨Z954,Z4174,Z954,Z954⟩,⟨(R u93 Z1590 93),Z5181,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2338 45),Z6548,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u60 Z3068 60),Z7493,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3488,Z7725,(R u65 Z116 65)⟩,⟨Z1167,Z4576,Z1167,Z1167⟩,⟨Z1847,Z5580,Z1847,Z1847⟩,⟨(R u49 Z2591 49),Z6798,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u16 Z358 16),Z3722,Z7810,(R u16 Z358 16)⟩,⟨Z1359,(R Z4813 u72 72),Z1359,Z1359⟩,⟨(R (R u103 Z2025 103) u111 111),Z5813,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨Z2777,Z6948,Z2777,Z2777⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R Z3986 u72 72),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u29 Z1470 29),Z5089,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2217,(R Z6232 u64 64),Z2217,Z2217⟩,⟨(R u113 Z2934 113),Z7263,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z989,Z4300,Z989,Z989⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5351,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u16 Z2450 16),Z6612,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨(R Z3180 u64 64),Z7539,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3260 u111 111),(R Z7587 u64 64),(R u65 Z23 65)⟩,⟨(R u88 Z1026 88),Z4379,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1757,Z5385,Z1757,Z1757⟩,⟨(R u113 Z2510 113),Z6692,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3563,Z7748,(R Z191 u76 76)⟩,⟨(R u88 Z1236 88),Z4704,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z1868,Z5657,Z1868,Z1868⟩,⟨Z2660,Z6835,Z2660,Z2660⟩⟩,⟨⟨(R u106 Z503 106),Z3801,Z7846,(R u106 Z503 106)⟩,⟨Z1394,(R Z4839 u72 72),Z1394,Z1394⟩,⟨(R u103 Z2059 103),Z6000,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u103 Z2819 103),Z7013,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4031 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1504 29),Z5117,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u60 Z2259 60),Z6392,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z3005 60),Z7351,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3314,Z7625,(R u1 Z41 1)⟩,⟨(R u93 Z1076 93),Z4470,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z1810 103),Z5454,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2526 49),Z6737,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z269,Z3616,Z7771,Z269⟩,⟨(R u93 Z1287 93),(R Z4762 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1948,Z5713,Z1948,Z1948⟩,⟨(R u113 Z2714 113),Z6854,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u12 Z567 12),Z3854,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u12 Z1416 12),(R Z4863 u72 72),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u106 Z2166 106),Z6076,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R Z2864 u24 24) u64 64),Z7149,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z925,Z4143,Z925,Z925⟩,⟨(R u93 Z1536 93),Z5147,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2314 109),Z6504,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3048 u124 124),(R Z7376 u64 64),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨Z88,Z3357,Z7706,Z88⟩,⟨(R u88 Z1133 88),Z4546,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1832,Z5516,Z1832,Z1832⟩,⟨(R u113 Z2558 113),Z6766,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3660,(R Z7790 u64 64),(R Z323 u39 39)⟩,⟨Z1343,(R Z4798 u72 72),Z1343,Z1343⟩,⟨Z1976,Z5757,Z1976,Z1976⟩,⟨Z2762,Z6871,Z2762,Z2762⟩⟩,⟨⟨(R u16 (R u12 Z583 12) 16),Z3879,(R u16 (R u12 Z583 12) 16),(R u16 (R u12 Z583 12) 16)⟩,⟨(R u60 (R u12 Z1433 12) 60),(R Z4899 u72 72),(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u106 Z2187 106),(R Z6168 u64 64),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u88 Z2881 88),Z7244,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z960,Z4186,Z960,Z960⟩,⟨(R u93 Z1594 93),Z5186,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2358 109),Z6564,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7500 u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3498,(R Z7731 u64 64),(R u65 Z126 65)⟩,⟨(R Z1172 u24 24),Z4588,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1851,Z5599,Z1851,Z1851⟩,⟨(R u113 Z2605 113),Z6802,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z366,Z3758,Z7819,Z366⟩,⟨Z1369,(R Z4817 u72 72),Z1369,Z1369⟩,⟨Z2030,Z5856,Z2030,Z2030⟩,⟨Z2781,Z6960,Z2781,Z2781⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),(R Z3996 u72 72),(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u29 Z1483 29),Z5093,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2224,Z6260,Z2224,Z2224⟩,⟨(R u60 Z2950 60),Z7270,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z997,Z4311,Z997,Z997⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5357,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2473,(R Z6628 u64 64),Z2473,Z2473⟩,⟨Z3195,Z7543,Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3293,Z7597,(R u65 Z27 65)⟩,⟨Z1030,Z4404,Z1030,Z1030⟩,⟨Z1773,Z5407,Z1773,Z1773⟩,⟨(R u113 Z2514 113),Z6704,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3574,Z7752,(R u65 Z221 65)⟩,⟨(R u88 Z1245 88),Z4716,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5666,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2675 u124 124),Z6840,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z512,Z3818,Z512,Z512⟩,⟨Z1402,(R Z4845 u72 72),Z1402,Z1402⟩,⟨Z2067,Z6016,Z2067,Z2067⟩,⟨(R u103 Z2827 103),(R Z7030 u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4036 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1508 29),Z5125,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u106 Z2270 106),Z6412,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3012,Z7355,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3319,Z7689,(R u1 Z45 1)⟩,⟨Z1095,Z4514,Z1095,Z1095⟩,⟨Z1820,Z5463,Z1820,Z1820⟩,⟨(R u49 Z2530 49),Z6748,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z283,Z3633,(R Z7775 u64 64),Z283⟩,⟨Z1307,(R Z4767 u72 72),Z1307,Z1307⟩,⟨Z1957,Z5720,Z1957,Z1957⟩,⟨Z2734,Z6858,Z2734,Z2734⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),Z3861,(R u16 (R u12 Z571 12) 16),(R u16 (R u12 Z571 12) 16)⟩,⟨(R u12 Z1421 12),(R Z4870 u72 72),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u106 Z2174 106),Z6088,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2868,Z7165,Z2868,Z2868⟩⟩,⟨⟨Z930,Z4151,Z930,Z930⟩,⟨(R u29 Z1557 29),Z5155,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2323 109),Z6520,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u60 Z3054 60),Z7383,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3380,(R Z7711 u64 64),(R u1 Z92 1)⟩,⟨(R u88 Z1137 88),Z4553,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1836,Z5536,Z1836,Z1836⟩,⟨(R u49 Z2577 49),Z6771,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3689,Z7798,(R u103 Z342 103)⟩,⟨Z1349,(R Z4802 u72 72),Z1349,Z1349⟩,⟨(R u103 Z2009 103),Z5782,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2769,Z6875,Z2769,Z2769⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3883,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1450,Z5077,Z1450,Z1450⟩,⟨Z2198,Z6196,Z2198,Z2198⟩,⟨(R u88 Z2885 88),Z7249,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨Z971,Z4274,Z971,Z971⟩,⟨(R (R Z1628 u24 24) u64 64),Z5317,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6580,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7518,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3505,Z7735,(R u65 Z130 65)⟩,⟨(R u88 Z1179 88),Z4607,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1855,Z5606,Z1855,Z1855⟩,⟨(R u113 Z2615 113),Z6809,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3762,Z7825,(R u65 Z434 65)⟩,⟨Z1380,(R Z4824 u72 72),Z1380,Z1380⟩,⟨Z2044,Z5871,Z2044,Z2044⟩,⟨Z2785,Z6984,Z2785,Z2785⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),(R Z4006 u72 72),(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u93 Z1488 93),Z5100,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2235,Z6280,Z2235,Z2235⟩,⟨(R u106 Z2978 106),Z7278,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z1004,Z4327,Z1004,Z1004⟩,⟨Z1712,Z5364,Z1712,Z1712⟩,⟨(R (R Z2483 u80 80) u111 111),Z6644,(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,⟨Z3207,Z7547,Z3207,Z3207⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3232 u64 64),Z7578,(R u1 Z4 1)⟩,⟨Z1018,Z4350,Z1018,Z1018⟩,⟨(R Z1737 u42 42),Z5373,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2494 49),Z6664,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u12 Z161 12),Z3530,Z7741,(R u12 Z161 12)⟩,⟨Z1193,Z4618,Z1193,Z1193⟩,⟨Z1860,Z5623,Z1860,Z1860⟩,⟨(R u60 Z2633 60),(R Z6817 u64 64),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R Z455 u77 77),Z3773,Z7833,(R Z455 u77 77)⟩,⟨Z1385,(R Z4829 u72 72),Z1385,Z1385⟩,⟨Z2050,Z5964,Z2050,Z2050⟩,⟨Z2802,Z6992,Z2802,Z2802⟩⟩,⟨⟨(R u16 Z792 16),(R Z4012 u72 72),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u93 Z1495 93),Z5106,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2241 u111 111),Z6360,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u106 Z2991 106),(R Z7292 u64 64),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3304,Z7610,(R u65 Z34 65)⟩,⟨Z1035,Z4432,Z1035,Z1035⟩,⟨(R Z1791 u39 39),Z5426,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2519 113),Z6720,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3589,Z7761,(R Z244 u77 77)⟩,⟨(R u88 (R Z1252 u72 72) 88),(R Z4753 u72 72),(R u88 (R Z1252 u72 72) 88),(R u88 (R Z1252 u72 72) 88)⟩,⟨Z1924,Z5693,Z1924,Z1924⟩,⟨(R Z2680 u124 124),Z6846,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z554,Z3827,Z554,Z554⟩,⟨Z1409,(R Z4853 u72 72),Z1409,Z1409⟩,⟨Z2083,Z6032,Z2083,Z2083⟩,⟨Z2840,(R Z7127 u64 64),Z2840,Z2840⟩⟩,⟨⟨Z906,(R Z4047 u72 72),Z906,Z906⟩,⟨(R u93 Z1529 93),Z5137,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2298 45),Z6432,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3041,Z7363,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3333,(R Z7696 u64 64),(R u65 Z66 65)⟩,⟨(R Z1121 u24 24),Z4530,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1825,Z5479,Z1825,Z1825⟩,⟨(R u113 Z2551 113),Z6755,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3642,(R Z7781 u64 64),(R Z294 u72 72)⟩,⟨Z1323,(R Z4788 u72 72),Z1323,Z1323⟩,⟨Z1967,Z5739,Z1967,Z1967⟩,⟨Z2746,Z6863,Z2746,Z2746⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),Z3868,(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,⟨(R u60 Z1426 60),(R Z4889 u72 72),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u106 Z2179 106),Z6128,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2874,(R Z7187 u64 64),Z2874,Z2874⟩⟩,⟨⟨Z936,Z4170,Z936,Z936⟩,⟨(R u93 Z1581 93),Z5163,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2332 45),Z6536,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u60 Z3062 60),Z7490,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3452,Z7718,(R u1 Z103 1)⟩,⟨Z1148,Z4570,Z1148,Z1148⟩,⟨Z1843,Z5554,Z1843,Z1843⟩,⟨(R u49 Z2588 49),(R Z6778 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z354,Z3718,Z7806,Z354⟩,⟨Z1356,(R Z4809 u72 72),Z1356,Z1356⟩,⟨(R u103 Z2019 103),Z5807,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2774,(R Z6883 u64 64),Z2774,Z2774⟩⟩,⟨⟨Z715,(R Z3979 u72 72),Z715,Z715⟩,⟨(R (R Z1465 u76 76) u124 124),Z5084,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨Z2213,Z6216,Z2213,Z2213⟩,⟨(R u113 Z2921 113),Z7258,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z985,Z4292,Z985,Z985⟩,⟨(R u88 Z1647 88),Z5341,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u45 Z2385 45),(R Z6600 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7530 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3242,Z7583,(R u65 Z20 65)⟩,⟨Z1023,Z4362,Z1023,Z1023⟩,⟨(R u106 Z1753 106),Z5380,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2507 113),Z6680,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3538,Z7745,(R (R Z188 u72 72) u76 76)⟩,⟨(R u88 Z1231 88),Z4694,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1864,Z5648,Z1864,Z1864⟩,⟨(R u60 Z2646 60),Z6832,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u106 Z492 106),Z3795,(R Z7842 u64 64),(R u106 Z492 106)⟩,⟨Z1391,(R Z4836 u72 72),Z1391,Z1391⟩,⟨(R Z2055 u39 39),Z5988,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2815,Z7003,Z2815,Z2815⟩⟩,⟨⟨(R u16 (R u12 Z796 12) 16),(R Z4026 u72 72),(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,⟨(R u29 Z1501 29),Z5113,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u60 Z2250 60),Z6380,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3000 60),Z7345,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3311 u124 124),(R Z7617 u64 64),(R u1 Z38 1)⟩,⟨(R u29 Z1051 29),Z4455,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1800,Z5439,Z1800,Z1800⟩,⟨(R u49 Z2523 49),Z6724,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z263,Z3613,(R Z7768 u64 64),Z263⟩,⟨(R u29 Z1267 29),(R Z4757 u72 72),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1943,Z5708,Z1943,Z1943⟩,⟨Z2705,Z6850,Z2705,Z2705⟩⟩,⟨⟨Z558,Z3831,Z558,Z558⟩,⟨Z1413,(R Z4858 u72 72),Z1413,Z1413⟩,⟨(R u109 Z2122 109),Z6064,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2852,Z7138,Z2852,Z2852⟩⟩,⟨⟨Z921,Z4134,Z921,Z921⟩,⟨(R u93 Z1533 93),Z5143,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2303 45),(R Z6448 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3045,Z7371,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3351,Z7703,(R u65 Z70 65)⟩,⟨Z1128,Z4536,Z1128,Z1128⟩,⟨Z1829,Z5502,Z1829,Z1829⟩,⟨(R u113 Z2555 113),Z6759,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3651,(R Z7786 u64 64),(R Z299 u72 72)⟩,⟨Z1333,(R Z4794 u72 72),Z1333,Z1333⟩,⟨Z1972,Z5745,Z1972,Z1972⟩,⟨Z2754,Z6867,Z2754,Z2754⟩⟩,⟨⟨(R u12 Z580 12),Z3876,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u12 Z1430 12),(R Z4894 u72 72),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u106 Z2184 106),Z6148,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z2878,Z7241,Z2878,Z2878⟩⟩,⟨⟨Z957,Z4175,Z957,Z957⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5182,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u45 Z2339 45),Z6552,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u60 Z3072 60),Z7494,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3489,(R Z7726 u64 64),(R u65 Z117 65)⟩,⟨(R Z1169 u24 24),Z4583,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1848,Z5587,Z1848,Z1848⟩,⟨(R u113 Z2602 113),Z6799,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z360,Z3724,(R Z7811 u64 64),Z360⟩,⟨Z1360,(R Z4814 u72 72),Z1360,Z1360⟩,⟨(R (R u103 Z2027 103) u111 111),Z5816,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨Z2778,Z6951,Z2778,Z2778⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R Z3990 u72 72),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u29 Z1473 29),Z5090,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2218,Z6244,Z2218,Z2218⟩,⟨Z2942,(R Z7264 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z991,Z4306,Z991,Z991⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5352,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u16 Z2453 16),Z6616,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨(R Z3181 u64 64),Z7540,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3261 u111 111),Z7589,(R u65 Z24 65)⟩,⟨(R u88 Z1027 88),Z4384,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u106 Z1758 106),Z5386,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2511 113),Z6696,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3564,Z7749,(R (R Z192 u72 72) u76 76)⟩,⟨(R u88 Z1238 88),Z4708,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1869,Z5658,Z1869,Z1869⟩,⟨Z2667,Z6837,Z2667,Z2667⟩⟩,⟨⟨(R u106 Z504 106),Z3810,(R Z7847 u64 64),(R u106 Z504 106)⟩,⟨Z1395,(R Z4840 u72 72),Z1395,Z1395⟩,⟨(R u103 Z2061 103),Z6004,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u103 Z2821 103),Z7016,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4032 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1505 29),Z5118,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6396,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R u60 Z3006 60),(R Z7352 u64 64),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3315 u124 124),(R Z7626 u64 64),(R u1 Z42 1)⟩,⟨(R u93 Z1077 93),Z4475,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1815,Z5455,Z1815,Z1815⟩,⟨(R u49 Z2527 49),Z6743,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z270,Z3619,Z7772,Z270⟩,⟨(R u93 Z1292 93),(R Z4763 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1950,Z5715,Z1950,Z1950⟩,⟨(R u113 Z2720 113),(R Z6855 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u12 Z568 12),Z3858,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u60 Z1417 60),(R Z4864 u72 72),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u106 Z2170 106),Z6080,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R (R Z2865 u24 24) u64 64),Z7150,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z926,Z4146,Z926,Z926⟩,⟨Z1553,Z5151,Z1553,Z1553⟩,⟨(R u109 Z2315 109),Z6508,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3049 u124 124),Z7377,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3359,Z7707,(R u1 Z89 1)⟩,⟨(R u88 Z1134 88),Z4547,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1833,Z5520,Z1833,Z1833⟩,⟨Z2574,Z6768,Z2574,Z2574⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),Z3672,(R Z7795 u64 64),(R (R Z325 u15 15) u39 39)⟩,⟨Z1344,(R Z4799 u72 72),Z1344,Z1344⟩,⟨(R u103 Z2004 103),Z5759,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2763,Z6872,Z2763,Z2763⟩⟩,⟨⟨(R u16 (R u12 Z584 12) 16),Z3880,(R u16 (R u12 Z584 12) 16),(R u16 (R u12 Z584 12) 16)⟩,⟨Z1440,(R Z4900 u72 72),Z1440,Z1440⟩,⟨(R u106 Z2188 106),Z6180,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u88 Z2882 88),Z7246,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z962,Z4187,Z962,Z962⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5188,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u109 Z2359 109),(R Z6568 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7514,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3500,(R Z7732 u64 64),(R u65 Z127 65)⟩,⟨(R Z1173 u24 24),Z4602,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1852,Z5602,Z1852,Z1852⟩,⟨(R u113 Z2612 113),Z6803,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u16 Z368 16),Z3759,Z7821,(R u16 Z368 16)⟩,⟨Z1370,(R Z4820 u72 72),Z1370,Z1370⟩,⟨Z2041,Z5864,Z2041,Z2041⟩,⟨Z2782,Z6963,Z2782,Z2782⟩⟩,⟨⟨(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R Z3998 u72 72),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111)⟩,⟨(R u93 Z1484 93),Z5096,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2225,Z6264,Z2225,Z2225⟩,⟨(R u60 Z2959 60),Z7272,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z998,Z4312,Z998,Z998⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5359,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2475,Z6632,Z2475,Z2475⟩,⟨Z3199,Z7544,Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3294,Z7599,(R u65 Z28 65)⟩,⟨Z1031,Z4414,Z1031,Z1031⟩,⟨Z1774,Z5408,Z1774,Z1774⟩,⟨(R u113 Z2515 113),(R Z6708 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3575,(R Z7753 u64 64),(R u65 Z226 65)⟩,⟨(R u88 (R Z1248 u72 72) 88),Z4719,(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨(R u109 Z1905 109),Z5667,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2676 u124 124),Z6841,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u12 Z516 12),Z3820,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1403,(R Z4847 u72 72),Z1403,Z1403⟩,⟨Z2068,Z6020,Z2068,Z2068⟩,⟨(R u103 Z2830 103),(R Z7035 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4042 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1509 29),Z5127,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2273,Z6416,Z2273,Z2273⟩,⟨Z3015,Z7356,Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3320,Z7690,(R u65 Z62 65)⟩,⟨Z1114,Z4515,Z1114,Z1114⟩,⟨Z1821,Z5464,Z1821,Z1821⟩,⟨(R u49 Z2531 49),Z6750,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z290,Z3635,Z7776,Z290⟩,⟨Z1309,(R Z4784 u72 72),Z1309,Z1309⟩,⟨Z1961,Z5721,Z1961,Z1961⟩,⟨Z2736,Z6859,Z2736,Z2736⟩⟩,⟨⟨(R u16 (R u12 Z572 12) 16),Z3862,(R u16 (R u12 Z572 12) 16),(R u16 (R u12 Z572 12) 16)⟩,⟨(R u60 Z1422 60),(R Z4871 u72 72),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u106 Z2175 106),Z6092,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u88 Z2870 88),Z7177,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z931,Z4152,Z931,Z931⟩,⟨(R u29 Z1564 29),Z5156,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2325 109),Z6524,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u60 Z3055 60),Z7386,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3382,Z7712,(R u1 Z99 1)⟩,⟨Z1138,Z4555,Z1138,Z1138⟩,⟨Z1837,Z5537,Z1837,Z1837⟩,⟨(R u49 Z2578 49),Z6772,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3690,Z7801,(R u79 Z343 79)⟩,⟨Z1350,(R Z4803 u72 72),Z1350,Z1350⟩,⟨(R u103 Z2010 103),Z5784,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2770,Z6876,Z2770,Z2770⟩⟩,⟨⟨Z671,Z3884,Z671,Z671⟩,⟨(R Z1461 u124 124),Z5078,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2199,Z6200,Z2199,Z2199⟩,⟨(R u88 Z2886 88),Z7250,(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨Z972,Z4276,Z972,Z972⟩,⟨(R u88 Z1637 88),Z5329,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u109 Z2363 109),Z6584,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7519,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨Z141,Z3506,Z7736,Z141⟩,⟨(R u88 Z1180 88),Z4608,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1856,Z5607,Z1856,Z1856⟩,⟨(R u113 Z2616 113),Z6810,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3763,(R Z7826 u64 64),(R u65 Z440 65)⟩,⟨Z1381,(R Z4825 u72 72),Z1381,Z1381⟩,⟨Z2045,Z5874,Z2045,Z2045⟩,⟨Z2786,Z6985,Z2786,Z2786⟩⟩,⟨⟨(R u16 (R u12 Z788 12) 16),(R Z4007 u72 72),(R u16 (R u12 Z788 12) 16),(R u16 (R u12 Z788 12) 16)⟩,⟨(R u93 Z1489 93),Z5101,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2236 u111 111),Z6284,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z2979,Z7281,Z2979,Z2979⟩⟩,⟨⟨Z1005,Z4331,Z1005,Z1005⟩,⟨(R Z1733 u42 42),Z5368,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R (R Z2484 u80 80) u111 111),Z6648,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,⟨Z3208,(R Z7551 u64 64),Z3208,Z3208⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3233 u64 64),Z7580,(R u1 Z11 1)⟩,⟨(R u88 Z1020 88),Z4352,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u106 Z1749 106),Z5376,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2499 49),Z6668,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z164,Z3531,Z7742,Z164⟩,⟨Z1200,Z4676,Z1200,Z1200⟩,⟨Z1861,Z5643,Z1861,Z1861⟩,⟨(R u60 Z2639 60),Z6829,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z459,Z3774,Z7834,Z459⟩,⟨Z1388,(R Z4832 u72 72),Z1388,Z1388⟩,⟨(R Z2051 u39 39),Z5968,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2809,Z6994,Z2809,Z2809⟩⟩,⟨⟨(R u16 Z793 16),(R Z4014 u72 72),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1497 93),Z5109,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2242,Z6368,Z2242,Z2242⟩,⟨(R u106 Z2992 106),Z7312,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩⟩,⟨⟨⟨Z35,Z3305,(R Z7611 u64 64),Z35⟩,⟨Z1039,Z4448,Z1039,Z1039⟩,⟨(R u103 Z1796 103),Z5432,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2520 113),Z6721,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z247,Z3591,(R Z7762 u64 64),Z247⟩,⟨(R u88 (R Z1253 u72 72) 88),(R Z4754 u72 72),(R u88 (R Z1253 u72 72) 88),(R u88 (R Z1253 u72 72) 88)⟩,⟨Z1936,Z5698,Z1936,Z1936⟩,⟨Z2681,(R Z6847 u64 64),Z2681,Z2681⟩⟩,⟨⟨(R u79 Z555 79),Z3828,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1410,(R Z4854 u72 72),Z1410,Z1410⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6036,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2841,Z7128,Z2841,Z2841⟩⟩,⟨⟨Z907,(R Z4048 u72 72),Z907,Z907⟩,⟨(R u93 Z1530 93),Z5138,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2299 45),Z6436,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3042,Z7364,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3335,Z7697,(R u65 Z67 65)⟩,⟨(R u88 Z1122 88),Z4531,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1826,Z5480,Z1826,Z1826⟩,⟨(R u113 Z2552 113),Z6756,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3644,Z7782,(R Z295 u72 72)⟩,⟨Z1327,(R Z4789 u72 72),Z1327,Z1327⟩,⟨Z1968,Z5741,Z1968,Z1968⟩,⟨Z2748,Z6864,Z2748,Z2748⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),Z3873,(R u16 (R u12 Z577 12) 16),(R u16 (R u12 Z577 12) 16)⟩,⟨(R u12 Z1427 12),(R Z4890 u72 72),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u106 Z2180 106),Z6132,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u88 Z2875 88),Z7207,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z941,Z4171,Z941,Z941⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5178,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u45 Z2333 45),Z6540,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u60 Z3066 60),Z7491,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3454,(R Z7722 u64 64),(R u1 Z104 1)⟩,⟨Z1160,Z4572,Z1160,Z1160⟩,⟨Z1845,Z5577,Z1845,Z1845⟩,⟨(R u49 Z2589 49),Z6793,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u16 Z355 16),Z3719,Z7808,(R u16 Z355 16)⟩,⟨Z1357,(R Z4811 u72 72),Z1357,Z1357⟩,⟨(R u103 Z2022 103),Z5809,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2775,Z6912,Z2775,Z2775⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R Z3980 u72 72),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u29 Z1468 29),Z5087,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2214,Z6224,Z2214,Z2214⟩,⟨(R u113 Z2928 113),Z7259,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z986,Z4294,Z986,Z986⟩,⟨(R u88 Z1650 88),Z5342,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u45 Z2394 45),Z6604,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3158,Z7531,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3258 u111 111),Z7585,(R u65 Z21 65)⟩,⟨Z1024,Z4364,Z1024,Z1024⟩,⟨(R u106 Z1755 106),Z5381,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2508 113),Z6684,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3539,Z7746,(R (R Z189 u72 72) u76 76)⟩,⟨(R u88 Z1232 88),Z4696,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1865,Z5653,Z1865,Z1865⟩,⟨(R u60 Z2648 60),Z6833,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u106 Z495 106),Z3799,Z7844,(R u106 Z495 106)⟩,⟨Z1392,(R Z4837 u72 72),Z1392,Z1392⟩,⟨(R u103 Z2057 103),Z5992,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u103 Z2816 103),Z7011,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u16 Z797 16),(R Z4027 u72 72),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u29 Z1502 29),Z5114,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u12 Z2251 12),Z6384,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u60 Z3002 60),Z7346,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3312 u124 124),Z7618,(R u1 Z39 1)⟩,⟨(R u29 Z1057 29),Z4467,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u103 Z1808 103),Z5441,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2524 49),Z6725,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z267,Z3614,Z7769,Z267⟩,⟨(R u93 Z1281 93),(R Z4758 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1945,Z5711,Z1945,Z1945⟩,⟨(R u113 Z2708 113),Z6851,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z562 u76 76),Z3842,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1414,(R Z4859 u72 72),Z1414,Z1414⟩,⟨(R u106 Z2164 106),Z6068,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z2861 u64 64),Z7139,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z923,Z4135,Z923,Z923⟩,⟨(R u93 Z1534 93),Z5144,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2305 45),Z6496,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3046 u124 124),Z7372,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3352,(R Z7704 u64 64),(R u65 Z71 65)⟩,⟨Z1131,Z4538,Z1131,Z1131⟩,⟨Z1830,Z5505,Z1830,Z1830⟩,⟨(R u113 Z2556 113),Z6762,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z300,Z3656,Z7788,Z300⟩,⟨Z1335,(R Z4795 u72 72),Z1335,Z1335⟩,⟨Z1974,Z5746,Z1974,Z1974⟩,⟨Z2755,(R Z6868 u64 64),Z2755,Z2755⟩⟩,⟨⟨(R u12 Z581 12),Z3877,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u60 Z1431 60),(R Z4896 u72 72),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u106 Z2185 106),Z6152,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u88 Z2879 88),Z7242,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z958,Z4182,Z958,Z958⟩,⟨(R u93 Z1592 93),Z5183,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6556,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R (R u60 Z3073 60) u64 64),Z7495,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3495,Z7728,(R u65 Z118 65)⟩,⟨(R Z1170 u24 24),Z4584,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1849,Z5593,Z1849,Z1849⟩,⟨(R u113 Z2603 113),Z6800,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u16 Z362 16),Z3737,Z7815,(R u16 Z362 16)⟩,⟨Z1362,(R Z4815 u72 72),Z1362,Z1362⟩,⟨(R (R u103 Z2028 103) u111 111),Z5853,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨Z2779,Z6956,Z2779,Z2779⟩⟩,⟨⟨(R Z722 u77 77),(R Z3994 u72 72),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u29 Z1474 29),Z5091,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2219,Z6252,Z2219,Z2219⟩,⟨Z2946,Z7266,Z2946,Z2946⟩⟩,⟨⟨Z992,Z4308,Z992,Z992⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5353,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2456 u64 64),Z6620,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3182 u64 64),Z7541,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3263 u111 111),Z7591,(R u65 Z25 65)⟩,⟨(R u88 Z1028 88),Z4386,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1761,Z5388,Z1761,Z1761⟩,⟨(R u113 Z2512 113),(R Z6697 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3566,Z7750,(R (R Z193 u72 72) u76 76)⟩,⟨(R u88 Z1240 88),Z4714,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z1870,Z5661,Z1870,Z1870⟩,⟨Z2670,(R Z6838 u64 64),Z2670,Z2670⟩⟩,⟨⟨(R u106 Z505 106),Z3813,(R Z7848 u64 64),(R u106 Z505 106)⟩,⟨Z1396,(R Z4843 u72 72),Z1396,Z1396⟩,⟨(R u103 Z2062 103),Z6008,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2822,Z7017,Z2822,Z2822⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4034 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1506 29),Z5122,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u60 (R u12 Z2262 12) 60),(R Z6400 u64 64),(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R u60 Z3007 60),Z7353,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3316 u124 124),(R Z7632 u64 64),(R u1 Z43 1)⟩,⟨(R u93 Z1082 93),Z4496,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1818,Z5458,Z1818,Z1818⟩,⟨(R u49 Z2528 49),Z6746,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z281,Z3620,Z7773,Z281⟩,⟨(R u93 Z1293 93),(R Z4764 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1951,Z5716,Z1951,Z1951⟩,⟨(R u113 Z2726 113),Z6856,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u12 Z569 12),Z3859,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u12 Z1419 12),(R Z4866 u72 72),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u106 Z2171 106),Z6083,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R Z2866 u24 24) u64 64),Z7152,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z927,Z4147,Z927,Z927⟩,⟨(R u29 Z1554 29),Z5152,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2316 109),Z6512,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3050 u124 124),Z7381,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3373,Z7709,(R u1 Z90 1)⟩,⟨(R u88 Z1135 88),Z4550,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1834,Z5527,Z1834,Z1834⟩,⟨Z2575,Z6769,Z2575,Z2575⟩⟩,⟨⟨(R u79 Z340 79),Z3675,(R Z7796 u64 64),(R u79 Z340 79)⟩,⟨Z1347,(R Z4800 u72 72),Z1347,Z1347⟩,⟨(R u103 Z2006 103),Z5774,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2764,(R Z6873 u64 64),Z2764,Z2764⟩⟩,⟨⟨(R u12 Z585 12),Z3881,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1441,(R Z4903 u72 72),Z1441,Z1441⟩,⟨Z2189,Z6184,Z2189,Z2189⟩,⟨Z2883,(R Z7247 u64 64),Z2883,Z2883⟩⟩,⟨⟨Z967,Z4258,Z967,Z967⟩,⟨Z1606,Z5189,Z1606,Z1606⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6572,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3105,Z7515,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3501,Z7733,(R u65 Z128 65)⟩,⟨(R u88 Z1175 88),Z4604,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1853,Z5603,Z1853,Z1853⟩,⟨(R u113 Z2613 113),(R Z6805 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u16 Z371 16),Z3760,(R Z7822 u64 64),(R u16 Z371 16)⟩,⟨Z1375,(R Z4821 u72 72),Z1375,Z1375⟩,⟨Z2042,Z5865,Z2042,Z2042⟩,⟨Z2783,(R Z6970 u64 64),Z2783,Z2783⟩⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R Z4002 u72 72),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111)⟩,⟨(R u93 Z1485 93),Z5097,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2229,Z6268,Z2229,Z2229⟩,⟨(R u60 Z2961 60),Z7273,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z999,Z4318,Z999,Z999⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5362,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2478,Z6636,Z2478,Z2478⟩,⟨Z3205,(R Z7545 u64 64),Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3298,(R Z7604 u64 64),(R u65 Z29 65)⟩,⟨(R u88 Z1032 88),Z4426,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R Z1787 u39 39),Z5410,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2516 113),(R Z6709 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3577,Z7754,(R u65 Z227 65)⟩,⟨(R u88 Z1249 88),Z4730,(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨(R u109 Z1906 109),Z5670,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2677,Z6842,Z2677,Z2677⟩⟩,⟨⟨(R u12 Z522 12),Z3823,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1406,(R Z4848 u72 72),Z1406,Z1406⟩,⟨Z2070,Z6024,Z2070,Z2070⟩,⟨(R u103 Z2832 103),(R Z7067 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z883,(R Z4043 u72 72),Z883,Z883⟩,⟨(R u29 Z1510 29),Z5128,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u106 Z2279 106),Z6420,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3018,Z7357,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3325,Z7691,(R u65 Z63 65)⟩,⟨(R Z1116 u24 24),Z4516,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1822,Z5471,Z1822,Z1822⟩,⟨(R u49 Z2532 49),Z6751,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z291,Z3637,Z7777,Z291⟩,⟨Z1316,(R Z4785 u72 72),Z1316,Z1316⟩,⟨Z1962,Z5723,Z1962,Z1962⟩,⟨Z2737,Z6860,Z2737,Z2737⟩⟩,⟨⟨(R u12 Z573 12),Z3863,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u60 (R u12 Z1423 12) 60),(R Z4872 u72 72),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u106 Z2176 106),Z6096,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2871,Z7180,Z2871,Z2871⟩⟩,⟨⟨Z932,Z4154,Z932,Z932⟩,⟨(R u29 Z1566 29),Z5159,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z6525,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,⟨(R u60 Z3056 60),(R Z7387 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3385,Z7713,(R u1 Z100 1)⟩,⟨Z1139,Z4556,Z1139,Z1139⟩,⟨Z1838,Z5540,Z1838,Z1838⟩,⟨(R u49 Z2579 49),Z6773,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z3691,(R Z7802 u64 64),(R u103 (R u79 Z344 79) 103)⟩,⟨Z1353,(R Z4804 u72 72),Z1353,Z1353⟩,⟨(R u103 Z2013 103),Z5785,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2771,(R Z6877 u64 64),Z2771,Z2771⟩⟩,⟨⟨(R u16 Z682 16),Z3885,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5079,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2209,Z6204,Z2209,Z2209⟩,⟨Z2887,Z7251,Z2887,Z2887⟩⟩,⟨⟨Z979,Z4277,Z979,Z979⟩,⟨Z1639,Z5330,Z1639,Z1639⟩,⟨(R u109 Z2364 109),Z6588,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7521 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3515,Z7738,(R u12 Z155 12)⟩,⟨(R u88 Z1181 88),Z4614,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1857,Z5612,Z1857,Z1857⟩,⟨(R u113 Z2617 113),Z6811,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3765,(R Z7829 u64 64),(R u65 Z441 65)⟩,⟨Z1382,(R Z4826 u72 72),Z1382,Z1382⟩,⟨Z2046,Z5938,Z2046,Z2046⟩,⟨Z2787,Z6987,Z2787,Z2787⟩⟩,⟨⟨(R u16 (R u12 Z789 12) 16),(R Z4008 u72 72),(R u16 (R u12 Z789 12) 16),(R u16 (R u12 Z789 12) 16)⟩,⟨(R u93 Z1490 93),Z5102,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2237 u111 111),Z6288,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u106 Z2982 106),(R Z7282 u64 64),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z1009,Z4332,Z1009,Z1009⟩,⟨(R Z1734 u42 42),Z5369,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2485 u80 80) u111 111),(R Z6652 u64 64),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩,⟨Z3209,Z7552,Z3209,Z3209⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z3234 u64 64),Z7581,(R u1 Z18 1)⟩,⟨(R u88 Z1021 88),Z4355,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1750,Z5377,Z1750,Z1750⟩,⟨(R u49 Z2505 49),(R Z6672 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z177,Z3533,Z7743,Z177⟩,⟨(R u88 Z1228 88),Z4679,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1862,Z5645,Z1862,Z1862⟩,⟨(R u60 Z2642 60),Z6830,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R u12 Z471 12),Z3793,Z7835,(R u12 Z471 12)⟩,⟨Z1389,(R Z4833 u72 72),Z1389,Z1389⟩,⟨(R Z2052 u39 39),Z5976,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R Z2810 u39 39),Z6995,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u16 (R u12 Z794 12) 16),(R Z4015 u72 72),(R u16 (R u12 Z794 12) 16),(R u16 (R u12 Z794 12) 16)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5110,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u60 Z2248 60),Z6372,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z2994 u124 124),Z7323,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3306,Z7612,(R u1 Z36 1)⟩,⟨Z1042,Z4452,Z1042,Z1042⟩,⟨(R u103 Z1797 103),Z5434,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2521 113),Z6722,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z261,Z3594,(R Z7765 u64 64),Z261⟩,⟨Z1254,(R Z4755 u72 72),Z1254,Z1254⟩,⟨Z1937,Z5700,Z1937,Z1937⟩,⟨(R u49 Z2682 49),Z6848,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u79 Z556 79),Z3829,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1411,(R Z4855 u72 72),Z1411,Z1411⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6052,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2843,Z7130,Z2843,Z2843⟩⟩,⟨⟨Z908,Z4126,Z908,Z908⟩,⟨(R u93 Z1531 93),Z5139,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2301 45),Z6440,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3043,Z7368,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3337,Z7698,(R u65 Z68 65)⟩,⟨(R u88 Z1124 88),Z4534,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1827,Z5499,Z1827,Z1827⟩,⟨(R u113 Z2553 113),Z6757,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3645,Z7784,(R Z296 u72 72)⟩,⟨Z1328,(R Z4790 u72 72),Z1328,Z1328⟩,⟨Z1969,Z5742,Z1969,Z1969⟩,⟨Z2749,Z6865,Z2749,Z2749⟩⟩,⟨⟨(R u16 (R u12 Z578 12) 16),Z3874,(R u16 (R u12 Z578 12) 16),(R u16 (R u12 Z578 12) 16)⟩,⟨(R u60 Z1428 60),(R Z4892 u72 72),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u106 Z2182 106),Z6136,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u88 Z2876 88),(R Z7226 u64 64),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z953,Z4172,Z953,Z953⟩,⟨(R u93 Z1583 93),Z5179,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2337 45),Z6544,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u60 Z3067 60),Z7492,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3456,Z7724,(R u65 Z115 65)⟩,⟨Z1161,Z4575,Z1161,Z1161⟩,⟨Z1846,Z5579,Z1846,Z1846⟩,⟨(R u49 Z2590 49),Z6795,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z357,Z3721,Z7809,Z357⟩,⟨Z1358,(R Z4812 u72 72),Z1358,Z1358⟩,⟨(R (R u103 Z2024 103) u111 111),Z5810,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨Z2776,Z6946,Z2776,Z2776⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R Z3985 u72 72),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u29 Z1469 29),Z5088,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2215,Z6228,Z2215,Z2215⟩,⟨(R u113 Z2933 113),Z7260,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z988,Z4296,Z988,Z988⟩,⟨(R Z1655 u80 80),Z5346,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2435,Z6608,Z2435,Z2435⟩,⟨(R Z3179 u64 64),Z7533,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3259,Z7586,(R u65 Z22 65)⟩,⟨Z1025,Z4378,Z1025,Z1025⟩,⟨(R u106 Z1756 106),Z5384,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2509 113),(R Z6688 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3540,(R Z7747 u64 64),(R Z190 u72 72)⟩,⟨(R u88 Z1234 88),Z4702,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨Z1867,Z5654,Z1867,Z1867⟩,⟨Z2651,Z6834,Z2651,Z2651⟩⟩,⟨⟨Z502,Z3800,(R Z7845 u64 64),Z502⟩,⟨Z1393,(R Z4838 u72 72),Z1393,Z1393⟩,⟨(R u103 Z2058 103),Z5996,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2818,Z7012,Z2818,Z2818⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4030 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1503 29),Z5116,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6388,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R u60 Z3003 60),Z7347,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3313 u124 124),(R Z7622 u64 64),(R u1 Z40 1)⟩,⟨(R u93 Z1070 93),Z4468,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z1809 103),Z5449,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2525 49),Z6726,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z268,Z3615,Z7770,Z268⟩,⟨(R u93 Z1286 93),(R Z4759 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1947,Z5712,Z1947,Z1947⟩,⟨(R u113 Z2713 113),Z6853,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),Z3847,(R u16 (R u12 Z566 12) 16),(R u16 (R u12 Z566 12) 16)⟩,⟨Z1415,(R Z4862 u72 72),Z1415,Z1415⟩,⟨(R u106 Z2165 106),Z6072,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R (R Z2862 u24 24) u64 64),Z7147,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z924,Z4138,Z924,Z924⟩,⟨(R u93 Z1535 93),Z5146,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2312 45),Z6500,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3047 u124 124),Z7375,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨Z87,Z3353,Z7705,Z87⟩,⟨(R u88 Z1132 88),Z4539,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1831,Z5508,Z1831,Z1831⟩,⟨(R u113 Z2557 113),(R Z6763 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z321 u15 15),Z3658,Z7789,(R Z321 u15 15)⟩,⟨Z1341,(R Z4797 u72 72),Z1341,Z1341⟩,⟨Z1975,Z5752,Z1975,Z1975⟩,⟨Z2757,Z6869,Z2757,Z2757⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),Z3878,(R u16 (R u12 Z582 12) 16),(R u16 (R u12 Z582 12) 16)⟩,⟨(R u60 (R u12 Z1432 12) 60),(R Z4897 u72 72),(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u106 Z2186 106),Z6156,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z2880,Z7243,Z2880,Z2880⟩⟩,⟨⟨Z959,Z4183,Z959,Z959⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5185,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u109 Z2357 109),Z6560,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7496,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3496,(R Z7729 u64 64),(R u65 Z125 65)⟩,⟨(R Z1171 u24 24),Z4587,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1850,Z5598,Z1850,Z1850⟩,⟨(R u113 Z2604 113),Z6801,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u16 Z364 16),Z3756,Z7818,(R u16 Z364 16)⟩,⟨Z1368,(R Z4816 u72 72),Z1368,Z1368⟩,⟨(R (R u103 Z2029 103) u111 111),Z5855,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨Z2780,Z6957,Z2780,Z2780⟩⟩,⟨⟨(R u79 Z767 79),(R Z3995 u72 72),(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u29 Z1477 29),Z5092,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2223,Z6256,Z2223,Z2223⟩,⟨(R u60 Z2947 60),Z7267,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z993,Z4310,Z993,Z993⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5354,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2472,Z6624,Z2472,Z2472⟩,⟨Z3183,Z7542,Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3292,(R Z7596 u64 64),(R u65 Z26 65)⟩,⟨Z1029,Z4402,Z1029,Z1029⟩,⟨Z1765,Z5389,Z1765,Z1765⟩,⟨(R u113 Z2513 113),(R Z6700 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3572,Z7751,(R u1 Z195 1)⟩,⟨(R u88 Z1242 88),Z4715,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u45 Z1879 45),Z5662,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2673,Z6839,Z2673,Z2673⟩⟩,⟨⟨(R Z506 u76 76),Z3816,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1400,(R Z4844 u72 72),Z1400,Z1400⟩,⟨(R u103 Z2064 103),Z6012,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u103 Z2823 103),Z7029,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4035 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1507 29),Z5123,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u106 Z2269 106),Z6408,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u60 Z3009 60),Z7354,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3318,Z7688,(R u1 Z44 1)⟩,⟨Z1091,Z4506,Z1091,Z1091⟩,⟨Z1819,Z5459,Z1819,Z1819⟩,⟨(R u49 Z2529 49),(R Z6747 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z282,Z3632,Z7774,Z282⟩,⟨Z1304,(R Z4766 u72 72),Z1304,Z1304⟩,⟨Z1956,Z5719,Z1956,Z1956⟩,⟨Z2731,Z6857,Z2731,Z2731⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),Z3860,(R u16 (R u12 Z570 12) 16),(R u16 (R u12 Z570 12) 16)⟩,⟨(R u60 Z1420 60),(R Z4867 u72 72),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u106 Z2172 106),Z6084,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2867,Z7158,Z2867,Z2867⟩⟩,⟨⟨Z929,Z4148,Z929,Z929⟩,⟨(R u29 Z1555 29),Z5153,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2322 109),Z6516,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3051,(R Z7382 u64 64),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3375,Z7710,(R u1 Z91 1)⟩,⟨(R u88 Z1136 88),Z4551,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1835,Z5532,Z1835,Z1835⟩,⟨(R u49 Z2576 49),Z6770,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z3677,Z7797,(R u103 (R u79 Z341 79) 103)⟩,⟨Z1348,(R Z4801 u72 72),Z1348,Z1348⟩,⟨(R u103 Z2007 103),Z5781,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2768,Z6874,Z2768,Z2768⟩⟩,⟨⟨(R u12 Z589 12),Z3882,(R u12 Z589 12),(R u12 Z589 12)⟩,⟨Z1444,Z5075,Z1444,Z1444⟩,⟨Z2197,Z6192,Z2197,Z2197⟩,⟨(R u88 Z2884 88),Z7248,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨Z970,Z4270,Z970,Z970⟩,⟨(R u16 Z1612 16),Z5314,(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6576,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7516,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3503,Z7734,(R u65 Z129 65)⟩,⟨(R u88 Z1177 88),Z4606,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1854,Z5604,Z1854,Z1854⟩,⟨(R u113 Z2614 113),Z6807,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3761,Z7824,(R u1 Z408 1)⟩,⟨Z1378,(R Z4822 u72 72),Z1378,Z1378⟩,⟨Z2043,Z5868,Z2043,Z2043⟩,⟨Z2784,Z6982,Z2784,Z2784⟩⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R Z4003 u72 72),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111)⟩,⟨(R u93 Z1486 93),Z5098,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2230,Z6272,Z2230,Z2230⟩,⟨(R Z2971 u42 42),(R Z7277 u64 64),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨Z1003,Z4326,Z1003,Z1003⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5363,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2482 u111 111),Z6640,(R Z2482 u111 111),(R Z2482 u111 111)⟩,⟨Z3206,Z7546,Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3299,Z7607,(R u65 Z30 65)⟩,⟨(R u88 Z1033 88),Z4427,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R Z1788 u39 39),Z5411,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2517 113),(R Z6712 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3578,Z7757,(R u65 Z232 65)⟩,⟨(R u88 (R Z1250 u72 72) 88),Z4731,(R u88 (R Z1250 u72 72) 88),(R u88 (R Z1250 u72 72) 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5671,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2678 u124 124),Z6843,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u79 Z550 79),Z3825,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1407,(R Z4849 u72 72),Z1407,Z1407⟩,⟨Z2073,(R Z6025 u64 64),Z2073,Z2073⟩,⟨(R u103 Z2833 103),Z7084,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z894,(R Z4044 u72 72),Z894,Z894⟩,⟨(R u93 Z1527 93),Z5132,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6424,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3037,(R Z7361 u64 64),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3327,Z7692,(R u65 Z64 65)⟩,⟨(R Z1117 u24 24),Z4518,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1823,Z5472,Z1823,Z1823⟩,⟨(R u113 Z2549 113),Z6753,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z292,Z3639,Z7779,Z292⟩,⟨Z1321,(R Z4786 u72 72),Z1321,Z1321⟩,⟨Z1963,Z5724,Z1963,Z1963⟩,⟨Z2742,Z6861,Z2742,Z2742⟩⟩,⟨⟨(R u12 Z574 12),Z3864,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1424,(R Z4874 u72 72),Z1424,Z1424⟩,⟨(R u106 Z2177 106),(R Z6100 u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2872,Z7181,Z2872,Z2872⟩⟩,⟨⟨Z933,Z4155,Z933,Z933⟩,⟨(R u29 Z1568 29),Z5160,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2329,Z6528,Z2329,Z2329⟩,⟨(R u60 Z3060 60),Z7390,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3437,Z7715,(R u1 Z101 1)⟩,⟨Z1140,Z4567,Z1140,Z1140⟩,⟨Z1840,Z5542,Z1840,Z1840⟩,⟨(R u49 Z2586 49),Z6774,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3696,Z7803,(R u103 Z345 103)⟩,⟨Z1354,(R Z4807 u72 72),Z1354,Z1354⟩,⟨(R u103 Z2015 103),Z5788,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2772,(R Z6880 u64 64),Z2772,Z2772⟩⟩,⟨⟨Z696,Z3886,Z696,Z696⟩,⟨(R (R Z1463 u76 76) u124 124),Z5082,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨Z2210,Z6208,Z2210,Z2210⟩,⟨(R u49 Z2895 49),(R Z7256 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z983,Z4278,Z983,Z983⟩,⟨(R u88 Z1641 88),Z5335,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u109 Z2365 109),Z6592,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7523,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3527,Z7739,(R u12 Z158 12)⟩,⟨(R u88 Z1184 88),Z4615,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1858,Z5620,Z1858,Z1858⟩,⟨Z2626,Z6812,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z446 65),Z3767,(R Z7831 u64 64),(R u65 Z446 65)⟩,⟨Z1383,(R Z4827 u72 72),Z1383,Z1383⟩,⟨Z2047,Z5956,Z2047,Z2047⟩,⟨Z2791,Z6990,Z2791,Z2791⟩⟩,⟨⟨(R u16 (R u12 Z790 12) 16),(R Z4010 u72 72),(R u16 (R u12 Z790 12) 16),(R u16 (R u12 Z790 12) 16)⟩,⟨(R u93 Z1492 93),Z5104,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2238 u111 111),(R Z6292 u64 64),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u106 Z2989 106),Z7285,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z1013,Z4334,Z1013,Z1013⟩,⟨Z1735,Z5371,Z1735,Z1735⟩,⟨(R (R Z2486 u80 80) u111 111),Z6656,(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩,⟨Z3211,Z7559,Z3211,Z3211⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38196 ok38196)
