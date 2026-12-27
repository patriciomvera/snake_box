import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1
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
private def s21864 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963870382258569270) (lf 57349) (lf 57349)) (node (lf 64324987412501) (lf 8560226106682844512324) (lf 64324987412501) (lf 64324987412501)) (lf 7852597349) (lf 9445872513899808129212)) (node (node (lf 94567463469188) (lf 1007638) (lf 94567463469188) (lf 94567463469188)) (lf 680003) (lf 7449976939) (lf 3342691)) (node (node (lf 8412526040113757855906) (lf 9529573384) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 7449747527) (lf 62129789796432) (lf 98962489499700)) (node (node (lf 97318390292645) (lf 11812503588) (lf 97318390292645) (lf 97318390292645)) (lf 761939) (lf 2023543) (lf 7379508369780556333096))) (node (node (node (lf 7158066364012550996100) (lf 1117004865827766348) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 65424633258007) (lf 1892455) (lf 141304224751857)) (node (node (lf 43981606076428) (lf 138004279984232) (lf 43981606076428) (lf 43981606076428)) (lf 8412670170696942895236) (lf 110016824868412175078228012) (lf 95668450738192)) (node (node (lf 127005338443943) (lf 1071964470836232200) (lf 127005338443943) (lf 127005338443943)) (lf 7583965257) (lf 141303419314353) (lf 1117004870861127756)) (node (node (lf 8707709976289488486540) (lf 108862791794726) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1126021967398977738) (lf 140204444672183) (lf 9298077839840896450600))) (node (node (node (lf 1543577607) (lf 1144050653250650208) (lf 1543577607) (lf 1543577607)) (lf 67074370453546) (lf 16577781959) (lf 3178761)) (node (node (lf 163852) (lf 2097403) (lf 163852) (lf 163852)) (lf 44535120453641) (lf 139104127393965) (lf 900827139132686376)) (node (node (lf 57177356419108) (lf 1071953477733564428) (lf 57177356419108) (lf 57177356419108)) (lf 16309182611) (lf 9224480056519836713138) (lf 136347495694371)) (node (node (lf 131403519221927) (lf 15973351534) (lf 131403519221927) (lf 131403519221927)) (lf 8523620447) (lf 66528440393833) (lf 9371756731943835041836))) (node (node (node (lf 2885787659) (lf 1130531059214909452) (lf 2885787659) (lf 2885787659)) (lf 1564735) (lf 136905372803303) (lf 3326247)) (node (node (lf 1351717) (lf 1130537660848177232) (lf 1351717) (lf 1351717)) (lf 59928820162629) (lf 132507192058031) (lf 94568939520044)) (node (node (lf 3154468875) (lf 17181032462) (lf 3154468875) (lf 3154468875)) (lf 531476438915268630) (lf 139104664576213) (lf 94564442800144)) (node (node (lf 131953275027624) (lf 129755660517446) (lf 131953275027624) (lf 131953275027624)) (lf 1925349) (lf 1040507) (lf 1080959575597514798)))) (node (node (node (node (lf 1204357) (lf 1144014369366736950) (lf 1204357) (lf 1204357)) (node (lf 63775231590420) (lf 1153035867104346182) (lf 63775231590420) (lf 63775231590420)) (lf 7315693637) (lf 572024230804963390)) (node (node (lf 112161729912964) (lf 11006861348) (lf 112161729912964) (lf 112161729912964)) (lf 1728707) (lf 16040943787) (lf 3178861)) (node (node (lf 1368103) (lf 11140382728) (lf 1368103) (lf 1368103)) (lf 7449665551) (lf 132507192107185) (lf 954863187500105782)) (node (node (lf 103915728511141) (lf 108862657576996) (lf 103915728511141) (lf 103915728511141)) (lf 680011) (lf 69827109511223) (lf 7527172394363048755240))) (node (node (node (lf 2483101701) (lf 1080980466318442580) (lf 2483101701) (lf 2483101701)) (lf 531458844581576726) (lf 7047274535) (lf 141304291885296)) (node (node (lf 1543675923) (lf 138005219508342) (lf 1543675923) (lf 1543675923)) (lf 6912925767) (lf 132507057873069) (lf 112161125400592)) (node (node (lf 127005875364007) (lf 140750776483848) (lf 127005875364007) (lf 127005875364007)) (lf 7583965201) (lf 9445818464107210014896) (lf 116554675683395)) (node (node (lf 25841409253391) (lf 130853024677926) (lf 25841409253391) (lf 25841409253391)) (lf 6241820749) (lf 140204310421687) (lf 9298113868637915480104))) (node (node (node (lf 4765048839) (lf 138001863180296) (lf 4765048839) (lf 4765048839)) (lf 2056381) (lf 66528037642343) (lf 3178773)) (node (node (lf 1564815) (lf 1130533261996294212) (lf 1564815) (lf 1564815)) (lf 57729259970569) (lf 9298226494919463764140) (lf 954870334661230632)) (node (node (lf 128104447402149) (lf 114358605185036) (lf 128104447402149) (lf 128104447402149)) (lf 64327135043605) (lf 68727329415253) (lf 138546787385379)) (node (node (lf 7010555477762724118670) (lf 891820490170613828) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 17114587351) (lf 8121122920) (lf 954857685445673004))) (node (node (node (lf 11476787339) (lf 138000521609230) (lf 11476787339) (lf 11476787339)) (lf 4228309039) (lf 136905372803301) (lf 3326251)) (node (node (lf 88253503491431971867082756) (lf 1130534363923857512) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 3984911093423145517068) (lf 1144046262788374758) (lf 1135001675037114412)) (node (node (lf 11611234443) (lf 140751447654420) (lf 11611234443) (lf 11611234443)) (lf 1108007568553951430) (lf 139104933028021) (lf 100062001020944)) (node (node (lf 7717953587) (lf 129756331606096) (lf 7717953587) (lf 7717953587)) (lf 1925351) (lf 2056435) (lf 819754094670823476)))) (node (node (node (node (lf 1204359) (lf 963880277863219272) (lf 1204359) (lf 1204359)) (node (lf 1098981675319574692) (lf 1153056758496673872) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 15638241445) (lf 140204310388927)) (node (node (lf 11745222795) (lf 1130531060959739942) (lf 11745222795) (lf 11745222795)) (lf 97926681115943859833552900) (lf 68726792478797) (lf 3285391)) (node (node (lf 30239724199943) (lf 127555160834056) (lf 30239724199943) (lf 30239724199943)) (lf 495447641426575374) (lf 141303419363505) (lf 109957605818435)) (node (node (lf 130304812916909) (lf 135250937036836) (lf 130304812916909) (lf 130304812916909)) (lf 1810635) (lf 65428660084791) (lf 9150485872852442087464))) (node (node (node (lf 4630618117) (lf 1080981565830070358) (lf 4630618117) (lf 4630618117)) (lf 1107989974220161190) (lf 6912794663) (lf 3187075)) (node (node (lf 5704425491) (lf 16846028880) (lf 5704425491) (lf 5704425491)) (lf 1035937878814244998) (lf 139104396091621) (lf 10939531280)) (node (node (lf 8486322021408760414342) (lf 140753058463752) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 14027423944) (lf 7986913395) (lf 117658683703382)) (node (node (lf 279249018239107086) (lf 1153035864956862502) (lf 279249018239107086) (lf 279249018239107086)) (lf 761933) (lf 140204310192311) (lf 1134999473396383784))) (node (node (node (lf 22541129293831) (lf 138004547862536) (lf 22541129293831) (lf 22541129293831)) (lf 1466539) (lf 66528037642313) (lf 3178789)) (node (node (lf 303139) (lf 140754334285892) (lf 303139) (lf 303139)) (lf 14027399365) (lf 8523751535) (lf 107213658783784)) (node (node (lf 1044931881915957412) (lf 17181016076) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 16443416773) (lf 68727597867061) (lf 139646433230883)) (node (node (lf 8781505959783715618958) (lf 1107994371796418630) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 6510329948) (lf 141303956300009) (lf 1135001672419639340))) (node (node (node (lf 1140957195) (lf 2056212) (lf 1140957195) (lf 1140957195)) (lf 1564855) (lf 136905372803273) (lf 3342661)) (node (node (lf 95119098552453) (lf 1130534364192292972) (lf 95119098552453) (lf 95119098552453)) (lf 121510062301325) (lf 1144046262788341934) (lf 95668451147822)) (node (node (lf 1417261) (lf 1441814) (lf 1417261) (lf 1417261)) (lf 1761481) (lf 139104664461525) (lf 117654187327504)) (node (node (lf 12148170899) (lf 134156257230956) (lf 12148170899) (lf 12148170899)) (lf 1990891) (lf 68727664967772) (lf 963869282746941492)))) (node (node (node (node (lf 1335435) (lf 1144024264971386952) (lf 1335435) (lf 1335435)) (lf 134153036538020) (lf 16443547845) (lf 9408965512754617893054)) (node (node (lf 44531361898509) (lf 2056368) (lf 44531361898509) (lf 44531361898509)) (lf 117111747289221) (lf 68726792233005) (lf 3219847)) (node (node (lf 88859811084653856798556166) (lf 2097160) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 6510223437) (lf 141303419347153) (lf 112161125564492)) (node (node (lf 130304812884109) (lf 11812519974) (lf 130304812884109) (lf 130304812884109)) (lf 2056415) (lf 140204444672243) (lf 7896125290236420390952))) (node (node (node (lf 13221601413) (lf 1117024657037197408) (lf 13221601413) (lf 13221601413)) (lf 1107989974220161190) (lf 15638257831) (lf 3260675)) (node (node (lf 47832446984211) (lf 16846323828) (lf 47832446984211) (lf 47832446984211)) (lf 44535120453701) (lf 132507057627309) (lf 136350381572112)) (node (node (lf 57727112241189) (lf 792724803277864972) (lf 57727112241189) (lf 57727112241189)) (lf 14430150867) (lf 16443662515) (lf 131948912312355)) (node (node (lf 97318524510375) (lf 13288996934) (lf 97318524510375) (lf 97318524510375)) (lf 16980353229) (lf 9150697582724241866934) (lf 9372026945722454507560))) (node (node (node (lf 79791760605864921497911300) (lf 138000521592844) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12685058221) (lf 108807751488355205487820872) (lf 3162407)) (node (node (lf 1351843) (lf 140754334302278) (lf 1351843) (lf 1351843)) (lf 15772262603) (lf 8523735087) (lf 1134999476013858856)) (node (node (lf 1400875) (lf 107761669537806) (lf 1400875) (lf 1400875)) (lf 47834326425623) (lf 68727329169461) (lf 1135039058432458864)) (node (node (lf 132503030849705) (lf 140753998577782) (lf 132503030849705) (lf 132503030849705)) (lf 876645) (lf 16712114409) (lf 900815589428756526))) (node (node (node (lf 5167521805) (lf 138004682096660) (lf 5167521805) (lf 5167521805)) (lf 2089151) (lf 9150666052579048063176) (lf 3162467)) (node (node (lf 99517413499013) (lf 1130538762373087342) (lf 99517413499013) (lf 99517413499013)) (lf 8707800064226900869260) (lf 62129856946257) (lf 954862087988478004)) (node (node (lf 24741830492172) (lf 140751447654422) (lf 24741830492172) (lf 24741830492172)) (lf 2040021) (lf 9298276040563618513108) (lf 139646433230864)) (node (node (lf 16308920467) (lf 17181884534) (lf 16308920467) (lf 16308920467)) (lf 1990819) (lf 141304224653501) (lf 1144013269855109172))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1080963973644025910) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 64324987297813) (lf 1153035866970128452) (lf 64324987297813) (lf 64324987297813)) (lf 7047258181) (lf 9335178535360133824700)) (node (node (lf 112159649513604) (lf 2056214) (lf 112159649513604) (lf 112159649513604)) (lf 1614019) (lf 7315742763) (lf 3178857)) (node (node (lf 8412490009117514285188) (lf 96768029392904) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 5436399631) (lf 62129655578704) (lf 107214464090164)) (node (node (lf 97318390292621) (lf 1044931881579905060) (lf 97318390292621) (lf 97318390292621)) (lf 761931) (lf 69827109511283) (lf 7527082322370501181480))) (node (node (node (lf 1089541) (lf 1135019264605683788) (lf 1089541) (lf 1089541)) (lf 65424633159703) (lf 7449944167) (lf 1157564759124410608)) (node (node (lf 43981606076424) (lf 138004548419692) (lf 43981606076424) (lf 43981606076424)) (lf 8412670172895966150788) (lf 110016824881924623227781164) (lf 98966985670672)) (node (node (lf 100616656707719) (lf 140750642249736) (lf 100616656707719) (lf 100616656707719)) (lf 5436416017) (lf 132506789224625) (lf 1144026466477916236)) (node (node (lf 8707709974640019669132) (lf 114360350015526) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1810525) (lf 136905775440055) (lf 9371864816135868874792))) (node (node (node (lf 2617319431) (lf 1144052852273938528) (lf 2617319431) (lf 2617319431)) (lf 1564861) (lf 16577781927) (lf 3211529)) (node (node (lf 753684) (lf 1130512371275055172) (lf 753684) (lf 753684)) (lf 57729259986953) (lf 9298240007368016167116) (lf 918826688060915747)) (node (node (lf 57177356419080) (lf 140749300662284) (lf 57177356419080) (lf 57177356419080)) (lf 8929188018558074372242) (lf 2007157) (lf 136350381572192)) (node (node (lf 131403519221903) (lf 16376004724) (lf 131403519221903) (lf 131403519221903)) (lf 778327) (lf 66528373276776) (lf 819749696624312364))) (node (node (node (lf 9597722763) (lf 1130533258238197772) (lf 9597722763) (lf 9597722763)) (lf 516151) (lf 132506789404873) (lf 3162411)) (node (node (lf 29140078370853) (lf 1130538760359821392) (lf 29140078370853) (lf 29140078370853)) (lf 44535388872717) (lf 140203907735727) (lf 94564442988588)) (node (node (lf 7181033515) (lf 11140382740) (lf 7181033515) (lf 7181033515)) (lf 16577650899) (lf 139104664576181) (lf 95663954444304)) (node (node (lf 131953275011240) (lf 135253218738246) (lf 131953275011240) (lf 131953275011240)) (lf 1990885) (lf 1007731) (lf 1116988373153349678)))) (node (node (node (node (lf 1335429) (lf 918844281589432392) (lf 1335429) (lf 1335429)) (node (lf 63775231475732) (lf 1153049061244076102) (lf 63775231475732) (lf 63775231475732)) (lf 7315693605) (lf 572024230268092478)) (node (node (lf 1171471) (lf 138000521805862) (lf 1171471) (lf 1171471)) (lf 46734412161093) (lf 9224444023324234301610) (lf 3244397)) (node (node (lf 30239724216359) (lf 140748628738056) (lf 30239724216359) (lf 30239724216359)) (lf 495447641426575430) (lf 141303419363561) (lf 100066497658934)) (node (node (lf 97318390243469) (lf 114360215797796) (lf 97318390243469) (lf 97318390243469)) (lf 549490837760393290) (lf 66528440279095) (lf 7822320299542938452008))) (node (node (node (lf 4630585349) (lf 1117009263874277460) (lf 4630585349) (lf 4630585349)) (lf 135801968418983) (lf 7986864231) (lf 141304291852528)) (node (node (lf 14161436819) (lf 17181925552) (lf 14161436819) (lf 14161436819)) (lf 5839052807) (lf 139104127639757) (lf 116559171977232)) (node (node (lf 6715398561535624495238) (lf 1044949469739221000) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 62127843385361) (lf 8892402629997261095088) (lf 116561319559252)) (node (node (lf 61026049810471) (lf 134151559610406) (lf 61026049810471) (lf 61026049810471)) (lf 8389369941) (lf 135805995245751) (lf 963862685677174824))) (node (node (node (lf 11208351879) (lf 138001997414408) (lf 11208351879) (lf 11208351879)) (lf 1564851) (lf 62129454243913) (lf 3277077)) (node (node (lf 1826959) (lf 1130534361507938372) (lf 1826959) (lf 1826959)) (lf 57729796874249) (lf 1957999) (lf 92365419511843)) (node (node (lf 128104984289445) (lf 127552744914956) (lf 128104984289445) (lf 128104984289445)) (lf 522468140014780484) (lf 68727329415221) (lf 138549404860512)) (node (node (lf 8781505959783715651750) (lf 936856486444400708) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1827031) (lf 141303956300021) (lf 963864884700430380))) (node (node (node (lf 13624270987) (lf 1130531059349127182) (lf 13624270987) (lf 13624270987)) (lf 8523341879) (lf 132506789388489) (lf 3350935)) (node (node (lf 88255274378863047984037892) (lf 1130537662458789992) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 114912724082829) (lf 9372026984762366017710) (lf 1144008874291871788)) (node (node (lf 15772000427) (lf 11006148630) (lf 15772000427) (lf 15772000427)) (lf 14430150857) (lf 136905641205973) (lf 109957605818384)) (node (node (lf 3691405331) (lf 130855843250256) (lf 3691405331) (lf 3691405331)) (lf 1990887) (lf 2056427) (lf 900818887963639860)))) (node (node (node (node (lf 1335431) (lf 1080973869248675912) (lf 1335431) (lf 1335431)) (lf 134153036538034) (lf 16443613413) (lf 9445881521099734106302)) (node (node (lf 11745222791) (lf 1130533259983028262) (lf 11745222791) (lf 11745222791)) (lf 117111747322053) (lf 68727060930661) (lf 3162487)) (node (node (lf 56628540203047) (lf 17181310984) (lf 56628540203047) (lf 56628540203047)) (lf 495447641426542606) (lf 132507191877809) (lf 109964249792584)) (node (node (lf 103915460010125) (lf 17181212708) (lf 103915460010125) (lf 103915460010125)) (lf 2056413) (lf 69826975031351) (lf 9298059825442386935848))) (node (node (node (lf 2483200005) (lf 1117010363385905238) (lf 2483200005) (lf 2483200005)) (lf 135252682399922) (lf 16040927463) (lf 3195139)) (node (node (lf 3556941829) (lf 16846225512) (lf 3556941829) (lf 3556941829)) (lf 8486466154191170060422) (lf 132507057823917) (lf 6442999824)) (node (node (lf 8486322024707295297670) (lf 78074720927756) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 16107839692) (lf 4501537042520552914994) (lf 117654187327555)) (node (node (lf 495430047025676326) (lf 9003056034351061729318) (lf 495430047025676326) (lf 495430047025676326)) (lf 1024093) (lf 9372063017957968363734) (lf 1144006672785342504))) (node (node (node (lf 40133315338247) (lf 17181925384) (lf 40133315338247) (lf 40133315338247)) (lf 2056371) (lf 66528037642281) (lf 3260709)) (node (node (lf 319523) (lf 1130517868967493702) (lf 319523) (lf 319523)) (lf 1044949476249747652) (lf 69826572574767) (lf 1080956277062172707)) (node (node (lf 127554691580068) (lf 1153035863212032012) (lf 127554691580068) (lf 127554691580068)) (lf 134705007206597) (lf 66528306044981) (lf 139648916504672)) (node (node (lf 8781505959233624260750) (lf 140750777352262) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 53332622934096) (lf 17249018103) (lf 1144008871808598060))) (node (node (node (lf 3020005387) (lf 138002668584980) (lf 3020005387) (lf 3020005387)) (lf 17114325175) (lf 136905372803241) (lf 3162439)) (node (node (lf 125905692598437) (lf 1130537662727225452) (lf 125905692598437) (lf 125905692598437)) (lf 130305886822541) (lf 1144045712696983726) (lf 95663954616366)) (node (node (lf 59926403964965) (lf 17181310998) (lf 59926403964965) (lf 59926403964965)) (lf 2040023) (lf 139104664461493) (lf 131948912312336)) (node (node (lf 16308936883) (lf 135255768875116) (lf 16308936883) (lf 16308936883)) (lf 1925315) (lf 68727664902236) (lf 1080962874132398132)))) (node (node (node (node (lf 1597579) (lf 954875277631717452) (lf 1597579) (lf 1597579)) (lf 1499191) (lf 16443547813) (lf 141304359002361)) (node (node (lf 44531361898505) (lf 138001864065092) (lf 44531361898505) (lf 44531361898505)) (lf 8412670172896167502018) (lf 110016824881924623630630988) (lf 116559171977283)) (node (node (lf 88859811120682653817520134) (lf 891820483057057800) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 7583965261) (lf 141303419347121) (lf 112156629106755)) (node (node (lf 6936768500368374268044) (lf 1044931881714122790) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1728715) (lf 136905775538359) (lf 918826689403387944))) (node (node (node (lf 13221798021) (lf 1135039055815114848) (lf 13221798021) (lf 13221798021)) (lf 516147) (lf 16577847527) (lf 3293443)) (node (node (lf 47832446984199) (lf 16509788278) (lf 47832446984199) (lf 47832446984199)) (lf 57729259987013) (lf 139104127590605) (lf 138549404860432)) (node (node (lf 57727112241161) (lf 11812306956) (lf 57727112241161) (lf 57727112241161)) (lf 16309199059) (lf 16577880275) (lf 131952334995552)) (node (node (lf 97318524510351) (lf 13960085584) (lf 97318524510351) (lf 97318524510351)) (lf 1826911) (lf 9372063017957162926262) (lf 9372080988917983051816))) (node (node (node (lf 9740205152082650513412) (lf 16845471756) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 16980091061) (lf 108807751488355205487820840) (lf 3211559)) (node (node (lf 1368227) (lf 1130531063778312272) (lf 1368227) (lf 1368227)) (lf 13758980235) (lf 140203907735787) (lf 918828892922937388)) (node (node (lf 3154485291) (lf 114358739402766) (lf 3154485291) (lf 3154485291)) (lf 65426780905495) (lf 139104933028083) (lf 1135043456478969976)) (node (node (lf 132503030833321) (lf 114362363281476) (lf 132503030833321) (lf 132503030833321)) (lf 843843) (lf 17249018089) (lf 918829987938271278))) (node (node (node (lf 5167751181) (lf 138005084798996) (lf 5167751181) (lf 5167751181)) (lf 565315) (lf 9150666052579048063144) (lf 3195235)) (node (node (lf 125906229502117) (lf 140754334695542) (lf 125906229502117) (lf 125906229502117)) (lf 8707854109071898132620) (lf 62129856913489) (lf 963869287243235380)) (node (node (lf 59376648142884) (lf 792724804888477732) (lf 59376648142884) (lf 59376648142884)) (lf 2040009) (lf 9298276040563618513076) (lf 7379472340983537303592)) (node (node (lf 8929043885775664726162) (lf 7674737355146901635140) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 8929278100447367282850) (lf 9445872513900345131228) (lf 900819987475267638))))) (node (node (node (node (node (lf 1106053) (lf 1116992771199860790) (lf 1106053) (lf 1106053)) (node (lf 29140413874196) (lf 1153049061109858372) (lf 29140413874196) (lf 29140413874196)) (lf 7047258149) (lf 2089087)) (node (node (lf 918828891447050372) (lf 138004547862550) (lf 918828891447050372) (lf 918828891447050372)) (lf 1630403) (lf 16040960235) (lf 3211625)) (node (node (lf 8412526037914533249156) (lf 140748494503944) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 7449747471) (lf 132507192107241) (lf 1116991674574110772)) (node (node (lf 130304007577771) (lf 140749300858916) (lf 130304007577771) (lf 130304007577771)) (lf 1007709) (lf 66528440377399) (lf 810740298346299432))) (node (node (node (lf 872488965) (lf 1144026463994642508) (lf 872488965) (lf 872488965)) (lf 279253416822489110) (lf 7986815079) (lf 1157564759124410608)) (node (node (lf 43981606060040) (lf 138004682637422) (lf 43981606060040) (lf 43981606060040)) (lf 1630279) (lf 139104396091627) (lf 100066497314832)) (node (node (lf 127005875314855) (lf 936857579513495560) (lf 127005875314855) (lf 127005875314855)) (lf 7584096337) (lf 141303419117745) (lf 116554675683363)) (node (node (lf 8707709976289488437388) (lf 127554489745446) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 8389402717) (lf 136905775308983) (lf 954855486422417448))) (node (node (node (lf 4764803079) (lf 16845766664) (lf 4764803079) (lf 4764803079)) (lf 1548467) (lf 15503777959) (lf 3293449)) (node (node (lf 753676) (lf 1130517868833275972) (lf 753676) (lf 753676)) (lf 57729796874309) (lf 9298240007368016167084) (lf 918841537642201128)) (node (node (lf 57177356402696) (lf 107761535320076) (lf 57177356402696) (lf 57177356402696)) (lf 1744981) (lf 68727597867123) (lf 136347495694403)) (node (node (lf 96218744414351) (lf 16510222454) (lf 96218744414351) (lf 96218744414351)) (lf 8523604055) (lf 8121139316) (lf 900814489917128748))) (node (node (node (lf 11476770955) (lf 1130537656284774412) (lf 11476770955) (lf 11476770955)) (lf 516143) (lf 136904835915977) (lf 3244331)) (node (node (lf 29140078338053) (lf 140754334384208) (lf 29140078338053) (lf 29140078338053)) (lf 59928820162573) (lf 140203773485231) (lf 107213927219244)) (node (node (lf 90068884478223274941366282) (lf 17181310996) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 16577716439) (lf 139104933028069) (lf 98962489376784)) (node (node (lf 1466419) (lf 17181491270) (lf 1466419) (lf 1466419)) (lf 1876163) (lf 2072827) (lf 1135002771931267118)))) (node (node (node (node (lf 1597573) (lf 8855355999663247949896) (lf 1597573) (lf 1597573)) (node (lf 134702322573477) (lf 1153049061915164752) (lf 134702322573477) (lf 134702322573477)) (lf 7852564549) (lf 141304358953199)) (node (node (lf 25839664226311) (lf 16845684774) (lf 25839664226311) (lf 25839664226311)) (lf 97926681079912863791333380) (lf 1941613) (lf 3260781)) (node (node (lf 30239321546759) (lf 1441800) (lf 30239321546759) (lf 30239321546759)) (lf 423382350404567054) (lf 132507192074417) (lf 107214598307894)) (node (node (lf 130304007577765) (lf 129753378816036) (lf 130304007577765) (lf 130304007577765)) (lf 1827037) (lf 66528440148023) (lf 900812290893873192))) (node (node (node (lf 1409392645) (lf 1135023662652194900) (lf 1409392645) (lf 1409392645)) (lf 135802505322663) (lf 7449927719) (lf 141304157634800)) (node (node (lf 14094319763) (lf 16845930564) (lf 14094319763) (lf 14094319763)) (lf 98531217821732469624815622) (lf 139104127639725) (lf 117658683621392)) (node (node (lf 8486322024707362447522) (lf 140751447654408) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 62128917192721) (lf 9445818464107209818288) (lf 1117009266760155220)) (node (node (lf 61026049810447) (lf 135251071254566) (lf 61026049810447) (lf 61026049810447)) (lf 761941) (lf 140204310323415) (lf 1080956277062631464))) (node (node (node (lf 13355835527) (lf 138002668584968) (lf 13355835527) (lf 13355835527)) (lf 1564843) (lf 62129454243881) (lf 3162391)) (node (node (lf 14899724430) (lf 1130537660042870852) (lf 14899724430) (lf 14899724430)) (lf 468418346611163204) (lf 62129856929839) (lf 92369916264488)) (node (node (lf 96768366002340) (lf 129751768203276) (lf 96768366002340) (lf 96768366002340)) (lf 4280059003001081724948) (lf 68727597867109) (lf 138546787385411)) (node (node (lf 8781442908838841073806) (lf 140750643134532) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 2089183) (lf 136905775554793) (lf 1080958476085887020))) (node (node (node (lf 909820592747806859) (lf 1130533258372415502) (lf 909820592747806859) (lf 909820592747806859)) (lf 8523341871) (lf 132506789388457) (lf 3178821)) (node (node (lf 88255274414891845003001860) (lf 1130538761970434152) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 130306155323589) (lf 1080995317913796782) (lf 918829992434565166)) (node (node (lf 15772016811) (lf 11140382742) (lf 15772016811) (lf 15772016811)) (lf 16711868629) (lf 136905641205941) (lf 112156629106704)) (node (node (lf 7717969971) (lf 17181573200) (lf 7717969971) (lf 7717969971)) (lf 1892547) (lf 2072701) (lf 918833286473154612)))) (node (node (node (node (lf 1597575) (lf 1117002666804510792) (lf 1597575) (lf 1597575)) (lf 134152566751396) (lf 15906676933) (lf 9445881521099733975230)) (node (node (lf 95667109314694) (lf 140754334040102) (lf 95667109314694) (lf 95667109314694)) (lf 125907840344261) (lf 68727060930637) (lf 3252619)) (node (node (lf 56628540137479) (lf 13959299080) (lf 56628540137479) (lf 56628540137479)) (lf 495447641023889422) (lf 141303419347177) (lf 954875284275494988)) (node (node (lf 130304812884133) (lf 9003056033251550101540) (lf 130304812884133) (lf 130304812884133)) (lf 1827027) (lf 65427854778423) (lf 9371846801737359360040))) (node (node (node (lf 4630683653) (lf 1135024762163822678) (lf 4630683653) (lf 4630683653)) (lf 135252212596902) (lf 16577798375) (lf 3219847)) (node (node (lf 5704687637) (lf 16846258284) (lf 5704687637) (lf 5704687637)) (lf 1035945575395639430) (lf 139104396091597) (lf 13087014928)) (node (node (lf 1384489) (lf 792723703766220812) (lf 1384489) (lf 1384489)) (lf 16107839688) (lf 16577896691) (lf 117660831187030)) (node (node (lf 495430047025676302) (lf 1153049059096592422) (lf 495430047025676302) (lf 495430047025676302)) (lf 14832804045) (lf 9372063017957968363702) (lf 9150666016837537234984))) (node (node (node (lf 40133315338245) (lf 137998104690700) (lf 40133315338245) (lf 40133315338245)) (lf 2056363) (lf 62129453998121) (lf 3309861)) (node (node (lf 352291) (lf 1130531063107223622) (lf 352291) (lf 352291)) (lf 1663051) (lf 7584210991) (lf 1080971124227833896)) (node (node (lf 127555161366694) (lf 91268994875406) (lf 127555161366694) (lf 127555161366694)) (lf 1098999269653364932) (lf 66528305913909) (lf 139646433230915)) (node (node (lf 97318524526761) (lf 1071971072335528016) (lf 97318524526761) (lf 97318524526761)) (lf 6510329936) (lf 141303956283625) (lf 810743596881182766))) (node (node (node (lf 1140957189) (lf 138004279394324) (lf 1140957189) (lf 1140957189)) (lf 1564847) (lf 132506789159081) (lf 3293511)) (node (node (lf 99517145063557) (lf 140754334613612) (lf 99517145063557) (lf 99517145063557)) (lf 8707854109071898132676) (lf 1974385) (lf 107214061436974)) (node (node (lf 59926403964941) (lf 13288128534) (lf 59926403964941) (lf 59926403964941)) (lf 16711852233) (lf 139104664330421) (lf 136347495694352)) (node (node (lf 12282388627) (lf 17181818990) (lf 12282388627) (lf 12282388627)) (lf 1925283) (lf 141304224719085) (lf 1116991671688233012)))) (node (node (node (node (lf 1335443) (lf 963882476886474828) (lf 1335443) (lf 1335443)) (lf 30239992635415) (lf 15369543845) (lf 141304359002353)) (node (node (lf 44531361882121) (lf 138001998282822) (lf 44531361882121) (lf 44531361882121)) (lf 7822338331541218279556) (lf 110016382146554406048989228) (lf 92369915805712)) (node (node (lf 100617059377319) (lf 936856480001851400) (lf 100617059377319) (lf 100617059377319)) (lf 5436448785) (lf 132507057660081) (lf 112163273048140)) (node (node (lf 8707709976289488486564) (lf 140749300875302) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 2056403) (lf 140204444672231) (lf 8855355982071061905448))) (node (node (node (lf 1105927) (lf 1144046255204073568) (lf 1105927) (lf 1105927)) (lf 417835) (lf 16040911047) (lf 3326211)) (node (node (lf 1252030384766599174) (lf 16846340214) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 40136939708425) (lf 139104127590573) (lf 139648916504592)) (node (node (lf 57727112224777) (lf 936845488912203788) (lf 57727112224777) (lf 57727112224777)) (lf 14295916691) (lf 16577880243) (lf 131948912312387)) (node (node (lf 105015240155303) (lf 15570698344) (lf 105015240155303) (lf 105015240155303)) (lf 6510338135) (lf 9372058511608756486326) (lf 783720899605282860))) (node (node (node (lf 9740205152083120300038) (lf 1130511268005314572) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 16980091053) (lf 108807456308923179341512744) (lf 3260711)) (node (node (lf 1400995) (lf 1130533262801600592) (lf 1400995) (lf 1400995)) (lf 1053954476615417994) (lf 132507192090799) (lf 954857689941966892)) (node (node (lf 3020251147) (lf 130851414065166) (lf 3020251147) (lf 3020251147)) (lf 531476438915366982) (lf 136905641320661) (lf 1144052854756982908)) (node (node (lf 97318457409704) (lf 17181474884) (lf 97318457409704) (lf 97318457409704)) (lf 106994141370981130044981282) (lf 1153058410315284712) (lf 954858784957300782))) (node (node (node (lf 112711552835723) (lf 138005219033108) (lf 112711552835723) (lf 112711552835723)) (lf 581699) (lf 9150666052579047833768) (lf 3228003)) (node (node (lf 125906229436549) (lf 96766418583560) (lf 125906229436549) (lf 125906229436549)) (lf 8707854107422429315212) (lf 62129722695761) (lf 98962489376803)) (node (node (lf 59376648142860) (lf 91270471270436) (lf 59376648142860) (lf 59376648142860)) (lf 136353804878024) (lf 9150688575524852891828) (lf 774711501327269928)) (node (node (lf 1482805) (lf 8560181070686570725444) (lf 1482805) (lf 1482805)) (lf 1876069) (lf 9445872513900345131196) (lf 918834385984782390))))) (node (node (node (node (node (lf 1138821) (lf 1135007169977778230) (lf 1138821) (lf 1138821)) (node (lf 63775231590436) (lf 8560226107782356140102) (lf 63775231590436) (lf 63775231590436)) (lf 7852630117) (lf 572024230805094462)) (node (node (lf 112161729912970) (lf 17181925398) (lf 112161729912970) (lf 112161729912970)) (lf 1663171) (lf 16040943819) (lf 3309929)) (node (node (lf 8412526040113556504708) (lf 96768163627016) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 7449698375) (lf 141303419363565) (lf 1135006073083625524)) (node (node (lf 130303739125901) (lf 107763145932836) (lf 130303739125901) (lf 130303739125901)) (lf 778315) (lf 69827109511255) (lf 819747497601056808))) (node (node (node (lf 1409359877) (lf 963886874932985940) (lf 1409359877) (lf 1409359877)) (lf 531458844581576742) (lf 7047274567) (lf 141304291885304)) (node (node (lf 1204243) (lf 138005085290612) (lf 1204243) (lf 1204243)) (lf 5839069255) (lf 132507057873101) (lf 109962102112272)) (node (node (lf 100617059360903) (lf 1044943972181000200) (lf 100617059360903) (lf 100617059360903)) (lf 6510223377) (lf 9445818464107210014928) (lf 116559172075604)) (node (node (lf 1433647) (lf 129753513033766) (lf 1433647) (lf 1433647)) (lf 794717) (lf 140204310421719) (lf 8855392010868080934952))) (node (node (node (lf 2617434119) (lf 2056200) (lf 2617434119) (lf 2617434119)) (lf 1548459) (lf 1908841) (lf 3326217)) (node (node (lf 6174179340) (lf 1130531062973005892) (lf 6174179340) (lf 6174179340)) (lf 44535120437257) (lf 8855504637150434525356) (lf 954855490918711336)) (node (node (lf 97318121824421) (lf 108861046964236) (lf 97318121824421) (lf 97318121824421)) (lf 64327672045589) (lf 66528306159669) (lf 136352529055840)) (node (node (lf 131403384938639) (lf 2097328) (lf 131403384938639) (lf 131403384938639)) (lf 1040479) (lf 8121139304) (lf 918828888426643500))) (node (node (node (lf 13624254603) (lf 140754333827084) (lf 13624254603) (lf 13624254603)) (lf 1040447) (lf 136904835915945) (lf 3309867)) (node (node (lf 55528894341157) (lf 1130533264412213352) (lf 55528894341157) (lf 55528894341157)) (lf 59928551661581) (lf 140203773452463) (lf 1080958479508570156)) (node (node (lf 11745468587) (lf 16375513108) (lf 11745468587) (lf 11745468587)) (lf 16577650887) (lf 139104933028053) (lf 1144013269854748688)) (node (node (lf 3691421747) (lf 127557308317776) (lf 3691421747) (lf 3691421747)) (lf 1876131) (lf 2089211) (lf 1144009971320225838)))) (node (node (node (node (lf 1138823) (lf 954873078608461896) (lf 1138823) (lf 1138823)) (node (lf 103366241173668) (lf 1153055658985029712) (lf 103366241173668) (lf 103366241173668)) (lf 16443580645) (lf 140204310388959)) (node (node (lf 3154255887) (lf 1130511269750145062) (lf 3154255887) (lf 3154255887)) (lf 97926681115941660810297348) (lf 68727060930667) (lf 3342701)) (node (node (lf 56628540153895) (lf 108863462883336) (lf 56628540153895) (lf 56628540153895)) (lf 495439944442494990) (lf 141303419363537) (lf 109962102308936)) (node (node (lf 103915728511117) (lf 134151425392676) (lf 103915728511117) (lf 103915728511117)) (lf 1810643) (lf 69826975260727) (lf 8855337967672552390696))) (node (node (node (lf 2483134469) (lf 1144030862041153620) (lf 2483134469) (lf 2483134469)) (lf 104465887019174) (lf 7986798663) (lf 3162371)) (node (node (lf 3556941843) (lf 16845946950) (lf 3556941843) (lf 3556941843)) (lf 1035945575462789314) (lf 130307900154029) (lf 6442737680)) (node (node (lf 8486285992611741450374) (lf 1099005860212703240) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 132505178579145) (lf 9445818463007429755056) (lf 1135023665269669972)) (node (node (lf 61026049777679) (lf 17181229094) (lf 61026049777679) (lf 61026049777679)) (lf 8389369933) (lf 140204310323383) (lf 1116985074618466344))) (node (node (node (lf 13356032135) (lf 138004279394312) (lf 13356032135) (lf 13356032135)) (lf 2056383) (lf 66528037642341) (lf 3277079)) (node (node (lf 1335331) (lf 1130538759554515012) (lf 1335331) (lf 1335331)) (lf 14027399367) (lf 62129856897071) (lf 92365419733032)) (node (node (lf 1044931881915957412) (lf 134149814779916) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 134704470319301) (lf 68727597867093) (lf 138551552344160)) (node (node (lf 8781505959783715651726) (lf 936857585956028486) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 53332622934096) (lf 16712130805) (lf 1116987273641721900))) (node (node (node (lf 1155085) (lf 16845766676) (lf 1155085) (lf 1155085)) (lf 12819292335) (lf 136904835899561) (lf 3195205)) (node (node (lf 99517413531813) (lf 140754334580840) (lf 99517413531813) (lf 99517413531813)) (lf 114912724033677) (lf 1144046262788374702) (lf 954858789453594670)) (node (node (lf 8633859947400709554314) (lf 936839987327189014) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1761493) (lf 136905641074869) (lf 116554675683344)) (node (node (lf 12282405043) (lf 17181769832) (lf 12282405043) (lf 12282405043)) (lf 1892515) (lf 68727664967788) (lf 954862083492184116)))) (node (node (node (node (lf 1204363) (lf 1135017065582428232) (lf 1204363) (lf 1204363)) (lf 1098981675319574692) (lf 15906676901) (lf 9445881521099197104318)) (node (node (lf 9346855575561) (lf 1441915) (lf 9346855575561) (lf 9346855575561)) (lf 125908377247941) (lf 68727060930605) (lf 3187075)) (node (node (lf 88858040197222780681601030) (lf 16509747208) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1712209) (lf 132507057856721) (lf 112156629106723)) (node (node (lf 130303739076749) (lf 1153049058962374692) (lf 130303739076749) (lf 130303739076749)) (lf 1827019) (lf 113039213253971786519593014) (lf 7822338313941447966760))) (node (node (node (lf 11074117765) (lf 1144031961552781398) (lf 11074117765) (lf 11074117765)) (lf 135252682399910) (lf 15638257863) (lf 3227907)) (node (node (lf 10182981059645083369476) (lf 16846274670) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 1646665) (lf 139104396091565) (lf 131952334995472)) (node (node (lf 22542605918217) (lf 90169349013516) (lf 22542605918217) (lf 22542605918217)) (lf 5839167571) (lf 16443662547) (lf 1135024764781297750)) (node (node (lf 495430047025643534) (lf 13154779204) (lf 495430047025643534) (lf 495430047025643534)) (lf 16980353237) (lf 9372063017957968232630) (lf 9298239969427482083368))) (node (node (node (lf 40134926016521) (lf 96766419492876) (lf 40134926016521) (lf 40134926016521)) (lf 1126004373065187498) (lf 66527500509225) (lf 3326245)) (node (node (lf 417827) (lf 1130533262130511942) (lf 417827) (lf 417827)) (lf 630859) (lf 8523735147) (lf 1116999921246863400)) (node (node (lf 127555161366692) (lf 11812323342) (lf 127555161366692) (lf 127555161366692)) (lf 1761367) (lf 68727329300533) (lf 139651063988320)) (node (node (lf 132503030849709) (lf 140751448440912) (lf 132503030849709) (lf 132503030849709)) (lf 6510313552) (lf 17249018101) (lf 819750796135940142))) (node (node (node (lf 3020038157) (lf 138004547862548) (lf 3020038157) (lf 3020038157)) (lf 17114325167) (lf 136904835670185) (lf 3318163)) (node (node (lf 125906229469349) (lf 1130537662861443182) (lf 125906229469349) (lf 125906229469349)) (lf 8117504253868195217548) (lf 62129856946281) (lf 1144009973803499566)) (node (node (lf 59926403915789) (lf 2097174) (lf 59926403915789) (lf 59926403915789)) (lf 1745097) (lf 134705544077493) (lf 138546787385360)) (node (node (lf 16308953267) (lf 17181868148) (lf 16308953267) (lf 16308953267)) (lf 1990851) (lf 141304224653533) (lf 1135006070466150452)))) (node (node (node (node (lf 1597587) (lf 1080976068271931468) (lf 1597587) (lf 1597587)) (lf 65424633258023) (lf 9003074085041038983332) (lf 141304358969585)) (node (node (lf 9346788458504) (lf 138002669371472) (lf 9346788458504) (lf 9346788458504)) (lf 8412634141899923931268) (lf 110016824881924623630434348) (lf 94568939094032)) (node (node (lf 96218610196615) (lf 1044942872669356040) (lf 96218610196615) (lf 96218610196615)) (lf 6510223433) (lf 141303419314385) (lf 1080976071694614604)) (node (node (lf 8707655931444491223180) (lf 107763280150566) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 2056395) (lf 140204444672215) (lf 9150503887250951602216))) (node (node (node (lf 1006706695) (lf 1135043453861691488) (lf 1006706695) (lf 1006706695)) (lf 1007659) (lf 16040911015) (lf 3350935)) (node (node (lf 10256777044238822162438) (lf 2097275) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 57729796874311) (lf 130307497500845) (lf 774711505823563816)) (node (node (lf 22542538801160) (lf 1044931879969292300) (lf 22542538801160) (lf 22542538801160)) (lf 16309215443) (lf 16309182643) (lf 131954482479200)) (node (node (lf 97318524477583) (lf 15839133804) (lf 97318524477583) (lf 97318524477583)) (lf 794719) (lf 2039929) (lf 810742497369554988))) (node (node (node (lf 9740205152083120300036) (lf 1130517865075179532) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 138551150149804) (lf 108807751456828358694338600) (lf 3309863)) (node (node (lf 1466531) (lf 1130534362313244752) (lf 1466531) (lf 1466531)) (lf 1679437) (lf 140203907735783) (lf 94564442800163)) (node (node (lf 7181017131) (lf 134149948997646) (lf 7181017131) (lf 7181017131)) (lf 423386199232135190) (lf 136905641320629) (lf 92365419511824)) (node (node (lf 131953275027628) (lf 114362497499206) (lf 131953275027628) (lf 131953275027628)) (lf 1892581) (lf 1024123) (lf 963865984212058158))) (node (node (node (lf 112711552835717) (lf 17181925396) (lf 112711552835717) (lf 112711552835717)) (lf 614467) (lf 9150666052578913616040) (lf 3309923)) (node (node (lf 6641602578041397330052) (lf 9395339272) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 8707854109071898083468) (lf 62129789829200) (lf 98966986031156)) (node (node (lf 59376648093708) (lf 1153012775078117412) (lf 59376648093708) (lf 59376648093708)) (lf 778333) (lf 9298262528114529304756) (lf 783718700582027304)) (node (node (lf 29140480991253) (lf 1153030369411907652) (lf 29140480991253) (lf 29140480991253)) (lf 7315726437) (lf 9445872513900345000124) (lf 954863183003811894))))))
set_option maxRecDepth 524288 in
private def p21864 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10fc52b4695838e1a5255bcab7143d2b76138823295b7156c1fd4ad983ee2a2a56bc16d07f52b561708a7895a709cc12b4ad1887a293a50fc031143d1036206828e959f090c11c4acd8a1611e2554c4350b9a2aa2565c251045d0c7e18f86b095930f34066406d85b601b210cc0bd000708640014ac78c76197a561c5d906a92ade50d8a6c94ef29b420180350d0a19bc1474a6d8806117250fc2e314f125d651e8ab68d2f070434ac43f025d0ace22282b28d230e9c1e8468188761a42322c2c30c8902fe02480be884b1704212413381b604ca33fc28315850ab602482ac81a303444ba467d8bbe29b233bc5e514ed03a606880e881db0344076429184f60a4208bc0d3022d046606981188c0f178430346098bc2182223fc1d508fd125e2ef84968cd7177c50f45f18bbe17c22f9c5df0be5182e2f0860a8c7319ac31c463d8cd618f2323c66b0c8d18ee33b863a8ccb1a54332462f8d2e18ba1eec68107b919a633f83dc8ccf19f41ee41658cce0592332c66502c918e63348164800718e400146378c6e000a317c62f000518ee31d80028c7b18f40014ac5887a0aba550c04915412a5e06c8a96951717a454540eb881603aa300c5e50c0115062f4854082df03740b746158bce185230bc5e70c2d04be06d812e825b036c09642dd850e0b72083c0d9020d041606c810482030364080410381b2040a095c0db02550a76141829c85470a0c151448b8bd6122a2ffc5e50bfd17f62f285fc8bf717942fd42b3850a0aca0fdc0df03f50d0e144834281ff036407f46038bca180a14fc283053d0a6e141829a94e309cc53840898bce022231fc2830c7d28c61dc8a3095870bbc14f41a58c56159c314419f833e091c0d24ac1887a0ac255fc485098519d620a8674945309bc51446618cd6198255bc43b156d2af61e48a5e8d2711043494abb8056016a147c27b051d046e069811a9573096c12b4ab78c1a16ca55ac0a901792ace013805a956301345274a4d809e2932557ca1b15352ab61e083d2808b011405480bf84460d6c05f8aa09557096410b4aa98a6a16ca553c3f109d9291606d8a44953f169411a42a185060a8233dc3e109d9193634b864c8ceb0a0c01c867a855b09f411182ad15422a7c33a4699808a016a33dc2f3053d08b62cc83fa845708ac116825682631a6433d83dc80bf036c098405d80c60252000c05d0002017a552c48509d92a8e0b682569543034c218811a8307063c0c18256953f19dc32f4a5987fe117a348c5b509ca0fea327c04f14b110be111864e855b10bc1ad82ac8c8b2a6c022868700b608de33b8644846b08d412582368c9f034c327465d89da13cc30f86148c9f10a4023811a855f0a1415740bf817e197410cc6910c9d085610c8245042929160278a448d270d9c157459787260e34139861488b316844b74425884a100429884590d061a5c3498596953b036401b80fe928324fc49e84fb12812a6e213845e9533056c0da4a97883a041a54ac06301012a4e137822e93d3279c4f584f713d10d061a083a081d70344017817701d5021603180848b77179c2f286268b6f16dc1f585ba952302540b4806303452a3e21d860d0b692a36031808295170cec2a04a8981ba05a40104a8780260fea542c27d00920ab2541c1ef04ad2a0606d843f07f529fe27886408a770fec2f4853b074129f6219847a851b09ec14646738d2e19ca53dc0d101d517be2ef85ee8a6f17a429b4a7984f6100c162828c8a6f14dc1d04a778aea17fa53ac3cb019902261e682790c2d021e0438007011129ce1da829305ed29c62f383c90b621852537c5710ac20fea536c4990be529ae2f283b70ace180a534c49509fd18061dc860094cf17942ff86010a6a104c1fd46358c8618ce00186350c65298e2f385990c2a0e542a04a5f84ee18624bac40501d50ad602082b5008a25d24b7c2730c250ad604e8041008600f41428a5f12de111415a837105610d4e21e835294bf298c52f4a6589da12140d14a63807a11141a9c2cf05610d3e1a78353074129860f782308c33179c30c4a5f808601044b646578506036401d80208c7f107401d829e837b18fc32b41b9837a06e412b42b1850a0ac252ec43d088a072a52cc28514b1296e07880208267179c099843f0886186252cc4450561295e06d813294ab153c50e4a5382ce07540e74a5182ce073a527c2850569293614284450569292e40f861d1045192e348864a8d171a543454a49949220ec25c87d0949312d426087cc948f1794300466f8d3219ba522c4450261290e25d83fa9483123428146138bce184a50dc66f0d321a122a2c54d0a8a12741ee8a1b0d1128fe0b381ca88ff059c25f80f3033911f623e83df08fd28f61f583f109d128ee1ef83e109d128e6037848d146528de21d85b4946b037406f82569467059c0d04a198bc2134450c4a318bca09742608602945f114c2804a1d8bbe2872516c5df0766287e2a885f08cc7098c50f46318c62198c0b24a2b850e0a241d044978766125c2f94a2983de289e0b3825904ad28961d980c2944709640d181a101de0782510c60d1389287e0f38228943b0ecc2f846598ca213c634b865889df13bc1f484f08cf318c433c83dc94371a5c33c4a1984ce0f1c3054a1780ee0312192c325142b0efc1e94a13874e030a1ebc4d50a010f561eb837f07a9) (ReplayFast.packedGroup 6 0x36c031804b01de03e45718a2707da07c40104c4b83860332624c3291375311e0e18ac8988b139427382770bce0f345158c4098870dec3164c4184b2289c51a81f307f529a639f871d065229a20b7c25702de0e8260bc5af182d30e608f809303990b6e0e58c39039d05be16c82db02dd2b5e51a8ad704ad30fe3be8b930f3530f601b8a949877023c3eb4c3584ca30d261cc04b00bd30de5fa877c82a303bc0a84c3584c61f5a619c01507f6006c04a4a5184ee2942618c1f304ad30be5db881a842f2fac10b4c2d84ae28d40b583fa98572edc3cd4c29811e1bd211cc6950471309e052814500de03840d14c2580d205ba611cbf50f9930865e28ba70111307e21d816b09d930762658c1b879a09e430c4c1989ce0fea60bc5a907f530565fa87be98271fdc1bd87f514aa0ddc3f74c1182d62bb25e3c5a1178e16845bd4c0f80de2efa606c32909fd302e2728aec981302242658bfc980f138c0eb8528980b09c412b4c03964a083a600c16b09152fee421837b17f52ffe23a8be485ff00dc17f4bfd811e06d25fdc841143a153c1bb882e96cf12545b34bf9976e2092589c1db16252fde3e98bf58766285a5f9c1d9174614a25f8c4cb03652fbe1fd8be717db04a41184beb84a2068a098c54902612fa6070817e97cf166c2d183fa95bb07bc56e4be583b603bc0ab4be384b2075c07d8be182ce06725d1c4dd09c20fea32ac429174500be0178654943f0afc50f4ab7858a2ada1f1c26d07c52f3e0eb8bce96ef09cc5bb45338bc614ca0b2c0d502c918e606a86388c630354318466581aa19925e0c1d517c12c361358b0c968f096c5e04aef80962bba57dc04915f50eae1d58b46881b00d42064693850a1a4a083c417020d2b7e01d8ade8567013c1594a9780762a5a5f0c27709ce048451f4bdf96b605e25c9c3b117252c865908a1c97bb096c2ba821297b704745494b0d878a2c325ecc2f517af0e6c1aa4bd5875a285a5dbc3b1176d2f4e1e083d097a307cc5134b0183e22c025e7c12109c228fa5e6c27103de2f0c0cb8233038e1684316808897970ef43484bc989c6187c0444bc7879a09e430c8b41032d2bfe1378afe978b0f3413c8614978709c41174bc18ad217f2592c251048a03bc0ce4b018396073c0318b00962709640778b1316492efe1d980c4977b12e40d04bbb95da08b25dcc4c10c012ede03c80c48b3b09dc2718612845b1674116464584f20f34044861509be08b20cbc2791591041e01b8197020d101601484050c892ed6221805e976712145d8c43d09d12a1e2b385fe802b00545434baf823e07225d6c40305192ea601b8ba897570dec19a4ba9882e065c0814ba7887613b25b4c18d16d10b4620c82d08cb3196453d4ba586ee2bd25d1c3ff02761172575c04f15d52e861d985f2973f16941194b9d8e3a0fea5cdc55b0a810b4616883510535000601280009733121454042ed890a185a14fc41505a20bb414f46558caa03aa5cbc2e705920a3233bc3b704b619da5cac11d02a92e4e03d80c49723098c1124b8f8bd6121c1d04b8d85060a1c17a4b8b896212941fd4b898ac615cc1fd4b8782b62dce0478b72970b0fac1ef857c96e709b45b94b8383b20474549815504a2142c0e54b0984d62c225c0c3a7142d2dfe02b80a4940f0cd417c492b940224ac15e8a0683a3167c1e48614839b074412681cc96fb0cdc1c54b7b823a08d25bcc4e316e92dde2d8823296eb09dc30b4b7389b206d25b8c44302592dbe025812a96db042c0d94b6b937e17d44e14b69882e040a5b3c3af0be52d960ad824096c715a41084b61882e04025afc5a10c292d7626a81b496b708f41034b59823a072a584c3c1161119f61d7867c96af15a42ff4b558b0208e25a9c12715252d4631d8668969f16a42d78b4d896612a41fd4b2b878a2caa5a5c54314392d261338608965b0f1c5964b478ab217c25a2c0e1091a068a5a1c15904552d0634a8234967f03bc1074b3d83de084a59dc123045d2ce622985c6966f04241134b35887e04b2599c4e304ee072c02581ce966307d4597c33d0159266e09b899a965b13443054b2b8b0e1822281c4530a052ca61d98b27891a17ca592c0ef04212c8e2aa85c49643150c1094b1f8216089a16bc2d706212c762c484530b852c06025802087c7134c3054187830e095c0fd83e316012c6e25b8a46963311041574b1780de12340d04b1589b2182a589c25103392c46037819e86c30a9c1b04b0f878e0a9c2c9833706b92c362c98608961709ac584c5890c110ea60f38240818f0ea403d80b5018d2c1e21c812c960b16043044b0388360402580c3f109852bfe08e81c895fb10440804afb8862046255cc57d0af207bc55c4a578096295a32ac655046e0006000805a958301345604af986e2293a206c349081919fe20e82d10cfd1a560258694954f0fac5534af1883a2bc257bc53903f50a7601c829c95eb107401d82a295e70fc41f0857c80030ad40004af180760a82577c1bf00b919fe01c867e95db0b642454a7f83de08ca216c05b056e0cd20d7c42d0086026c0d7805914fe0462575c445025d2ba620d810495cf07bc137823295cb09645194acd88662b32571c05f025e0414514810295c310740824adf883a040a17fc18b02050be617c839105fd25d63068974955f12e42954a1f88062abc50f4a57838e)) (q (ReplayFast.packedGroup 6 0x202440c87b302162c4e02b813e8a9b096461a81510a9a2c4a308c25903b603bc3084b1384b2202442083b3193e29542f9882f162616341b7883693ab09640a885ed03fa10945ff837b0a9b30d42f6862712c2271c5b78977135e15340d58c9e8a9b182c4fa860706fe143411185f113de1704402415182a215340ef85ed03fa181421289d494e72eec60d49d599560cd419189ba8a9b29cc1e68279194e09e41e6815113aa295c26585ed03fa1814212854d0fc21f6419580a30a02015c2238c6b0efd275613c83cd0bda306c04481330c5a17446358089183617b43168279079a04cc0f08c5f18ba2d9c630454d82a215342658c35036a05644ea49eb81de068a4eac25916961a4e10a80ef03c22ca4631465d83c2271a2a6c279079a05442f68c1b011204cc31685d10b96153463585ed02a209e41e6813303fa1814212833503c2317c19489d48a9b085407781e109aa317a0a8c693099605442a681ef178604240cb808b196a157e13281b68a9b054465b8151196a1a4c13c83cd14ae30d40a884df09b6132c27a85451906187c2af854d1532314a2a6c4f5186a15146418469036e06d4658810b02b61df407b81528a8b2edc0db81b51962034c089815b02c61b8c1d98a1d0a8a17ca0a8c25913d630d434984df09b613d42f681fd0c0a10942f383cd04f226840a887d9181e15342cf865c8a9b0ecc2a685f2981f0c8c26587df054e0f0c1894aaf879a329a0a8c2790bce30d426f84db0996054453a8259146a06d40ac825703e630cc6078c8a82a309e412c85e7146a0f3452b8c3509be136c26581b502b2095c0f98aaf0cba05442c08c99189e0fea64cc70d13521b42627c0fb189d2abe0f984df0b722f14288850719311a4e3498cbd03de306c5e185af0b52042406d8197155e022c65a8c9184ca2f941d98b21176e06c42f885f3048e1f1c2a1848d15da085407b8c90997b29cc3494cbb8c3e11624f5c1ef13451a4e2f681fd0c0a10944f5869299732fd43e546938d2632de0478cb48d2732c43498cb597ea1ef2658cbf50f851a4e60d8c350b0226a40448279079a306c0998c3719560c8c0518cb30d2632c2659c9bb0a3e0552658c5250a4232be4ef82c313cd32b619182a7061932ae5fa87c48c23083c10a8b250a8618424d4c10b1351054623981db02a127ae2f681fd0c0a10944f54ca980ae115c0a249eb879a09e460d80890266187c2c089ea962705840b1823d01aa12340b884f5076628740618bbf176e150c2038075162612743448229163e089c02380a90d9e18ba4f5c9eb194f022c06649eb974230d427a848d0a9a27ac650454d84b205c43f18a1d177e2edc64f854d00e2329624186390d1e1272650c7fb06462874051854300ae2c4c3c349eb8bbe27ac6504ca383b62c924f5c23d192e2c7c64981db0a4a1e3419189ea9943096464fc5df164232760f28240992f08f40d5822698fb07c45134c7784f2179c51381f1079a022460d862d0b9631cc0668c578126315a639c0f9042931ae0778152983f255c5b78998982731ec5394aaf978631ac0974a7383de09644d1c2730bce2f0c12b819702d2183e0258094884b304c5fd860f18fa29cc21249a18116065a212c37b18e60dec5ff8c97084a2abc29085251836160461a82591342268c60f844105a60a4c59081e518ee2c7c4028a550ffd31de3d78a550f49307e60d825918ee2c824d4cb1f047a06c24d1c7e314aa0ddc3ee49a184f20f3460d81331856307c2208c951936042c4d489a30602268264dcbb70ff932565db87da983f306c64a8c1e955f2abc28a8c9984b23192557c279079a04cc5ff8aaf176e3182557c32f155d109613c83cd09ea0adc52b85110c1a142c4cc89bd138a25c411184251439325e13c85e704b20dec0448bc509be271c60f81f30a6a095c0c08210992b09640f985350425324e4e0899903560902648cc5307f6056c37a4c8f83ba271a646c1a30a36066a645c259096603ec0d14be584ca056c0d84a7383de2f0c13982330b5e065c025812f08ea2f941bd809500d6018c6448bf5176e29543e387c9065e29ca644cbf50f9d321e2bc8212990b02540cb4c838fc61f3c640c26515312b8e0eb8be315c531f663e837b0c1e2fec60984e304ee306c6408c7397ea31ca640c1d702ce28fc2218bff05b531f61bd8bfb18fa304a5cac1d9172931f65fa8c7c98ff0a4c17c4c7d98e631ee0f782770bce289a63cc4e30111315624583fa8c2312342f7460f98262fec307837b0c5a02243168c550c2231d412c8b21087631de0f98c1f86e216e2308cc550c2218b42f38c1f18eb077c4e34c738f9e29541bb87c8983f07bc12c8c1f04ad31c612c8b2098df1ef462187c298db0ed45154133826631ae025819698bb09642f38a3518ca179c24684bf095e3172634c0ef0429295e52b80cc98cf125c3de4c6598c609445904c63981e0682630c7fd0fb6310c3cd4c5f8fc2200c3d68c4382162662307cbfb0c1e310a62ec5f3045a0e8c5154c5b84a2091c56b4c5984a2091c1084c5781220082625c251048e084a307cbfb06f63154307862d04ee312c4e34c558c5a2f122a0c1f30a81314e37086e507f5298e39d873f07f5157e0f9855f14c5310e621808898a309dc2f38c40989f15b410a4abd8b3e2af2626c73f16ce1c72571c16704b228fc0e78ae5033a) (q (ReplayFast.packedGroup 6 0x1d343f289c7135e03a44a880c503060e8c1d681f3105a2e9c2dc8339171d03a60888993117e09640b881fd00de01c403a80e90ca218bc0f5824102b2299232ec1b90cb913360b184cd03691a360d185f5042906e631681b901de1a342d58a4b018a0eb461785750429292e5db8c9500c2292c077813506660ca404784d507ae028c4c584ff08a200ba346c25904f228c426085750d1a068c03780c515920eb40458829160f0ca4050468d84a2083a0dccbb70c5a01840f081b9149616ac3cd8c6108a61a320dcc1e1146215d40dc806f018a0eb43ee882b0ffe20a43d2810b08a62664346cb07137906e626081e1112e096461a81a102b209040cb808b16de06e462f8b5d0fad06e65b7812f933208744b8403380c22d4c01981ef025e1a345148c7910861f4c12d80ed00ee021c5e181b912752d4e2f385e510851a36097803303de1a345a985e504b62f7459982730112095c0cb84db18492d4e3468061006607bc580468d825e00cc0f782590d1a179425b85fd1806158c2b980148d1b0964030868d006504be01981ef00c216ec0978a2916ce210c3e884e300ee2ddc5e18b53032e04a4527808b037e27044dc8301014104be03081ef025e2c045b3cbdd0c3a2cce3e98bd5105d2c0642187e50fa209940ad89a39786065c084808b036104be03081ef04b2268c30e8bb7104a28c410785630ae603bc00acbc304e2095c119844302d6005409749a384b21a360f789a31085194e271861d011100ce01980610ca61a34580825b01da31e43e98b2797262092580cc7910851a3612c8c7918c5194e01980610b762edc3298c290c3a1f4403b8bd5105a18743468377102e015c19187b103b22c9a346c9a1013d194e0eb825904ea289c51a81f30ca6187425b8757104a2f8c5198ba300fe2c02329c27503ae059c421882309c62ccc25c81cb18362c945da464b985e2edc5ea87c681db12d4300403380c2192c01988071012096c30e86770ffe0eb450b8c9b01da1f0a325c841107e096c30e867710562f542d587cf01db12e43004033986a01845b3803301da2edc61440ed938e230404482790996136c26f850901da096c30085fd146a021c5c4895100f21c72076c7e50fa2056c5fe403389ea07f45db8c290c3a1f943e8815b142e2f5403b8179070a03040be840b048200cc0f580b70c961a34329849b01da12045b64c2990861f4c412825b096a2f541dc882f0aea180a5b3c06116ce09644e381db1852318e42184b70c022fe2614c9c7118230d413c83cd01122f1451a84db09be295c2848581135e2ffc2fe8b890dea30a464c4bff8f62042c3f24b6780c22d9c0ed8bff18c6300e07781db04b212dc6014c638fca205c0478323164e028a62ec06f075a03125b3cc3518ba210c3d987e70216023c0d889a902b2163441b87e704b22edc4128a310aea20bc1d680c500de3234070837116cd317630e87b10fca042c04781b7135231362658c338b02306a611ca1910052dfe3eb8b15878e2c522d5cbb7104105461bf860880c301842d581511432308a0a8cbf50bda07f42128b7f00c205443e986e50dc209dc1d98bb7177e28742f987c700de150c246821501ea313462b8ac896ff17b40fe842500c216ac655833517ea1f343be832b14d12c06125825116012c161918b7e8b5705445828267186607bc13785aa986701846198b04989b07c459780ad15e230ee1c7839b05f930ce1e38cb1161a32e4585837319112c160308b0517ed2fee2398528960b054458285ed03fa10940308bfa981f038410a4bfb98f232ac0ec8323121a2c9e4dd8cb30a3e193c4de82c313712c162f681fd084a0184582815096270c8c0514b0597ee31e461b8cab00ae0c8c5348525121929a602b89148777075c0b383ba8d2708445fd43bb84ee138c2ce82db088628fa030c3bb02a2099c0d38a1900c1184650c87ac8b5708cc1e38b04877705441dd85ab107a17b40fe842510320cac0b38259076618440ea87b308aa015c5938c268b5705442f38a2902a216ac308c3b3177e17cc037848d15c916ae5a585ed02a20eec13b85e7144e07cc2a681fd084a313c10a818b031a16ac26584e709ca310419a8a6905060be22d5c5e704b209dc51a85ed18ee0a0c5038c4c8a9b0f3413b862d16ea15165e284e7038629d42dc43bb89ea05441dd8259034e0184131854d10110eee0a884e303ae09dc51f80db0bce31f40b38a5104b2069c308826318f61c3460d8c57144e110c07c81f3169a06720a8c3bb02a217b43148c75077631c45a5825904a21a4a1ddc1510a8a2c4c5fb8cb504ce07bc1388bc30212036c11985810886182430383bb078a132c066808b00962f9409787cb0b563242589cb130a892fee138823317ce2eee2f5816b04ad084612c80fb0ada0842589c2590a9b07bc59045458a9a32d4047854d196205445fb84f50a8a2c345fa83730f95151661a8bf7196217b42ef8627191215142c48c97048206c410e89768a9b153461a861189ea01822a6c54d011609640a8861116262d2c10982150496038453a8c3b161a1eac5df810b012e04fa589c5ed17f62d9c50e80e113ab150c10a454d986a13d42a68061876609640b88c9f177e2edc50e85f300c2101c652454d82a22754308854d169608540708b6706e62c4c64d84b919412c4e58687ab0216204458987aa96cf) (ReplayFast.packedGroup 6 0x83c511862b04b603bc1078bb9193607944af826713d60542511c4b71945257e12d80ef041e0794037895f0982288c03c87fc9447325413389eb8bc216ac12085891347325c303415184ce1f8c2c4815101891916011826716fe099c32282ed0fc5191604782670a9a042c26c81b68a9b0bb43d744a7960a205a10ec4a715d90186030854d0c8a0872349cbd51059153612c821d00c21d3c3a5854d03de1a4a2a6c0610a9a201a4afc25917d6083a33dc0ef03b6067a2a6c061043a008c58683731069131e5958bd5106a0dbc416421d8046018410e42ed8b1203a210ec83f04ce03a42c0858915ba201a074c3c70c11008e01180e90a9a131c2b482ed0fa601dc12d81a90439131e01180e90a9a131c176c25b0ad2186c5a385ff071a0ee45ba84e305da15a412d861b0bfe0ee41c68b7509ca139c5a384bd18a219765db871c8a9b0184011854d0c8b1f445ea812e8a9b018407488430e9e1d2c0118b530c8a31e42a6464581d201843a7874b1086008c5a9861f0a9b313c13b8c7709ce139462040e98046018407481ef0a9a15b62b4825b04251536421827302fb168411940e9804603a42b4825b0a9a1f9c26387d302b601dc50b83a30c0612340be44c78ad228c45fc42ed842a084c20b824b05da131a2a6c0e9004615a412d861b0bfe06a407480230c362d1c25684bd0ad2096c2ff838d042a084c06c80ef031a092c30a822d16e21bd43868c430da103a6011806110861f94074854c81ef15b407b82148a9b1f440ad8077142e0eb441681790ade303a074c0610fca201c61a854d00de03a441d808f160d03a607480610e9e1d2c62784808a9b30d4030854d100d183e21d867a8a9b03a4030874f0e96313c2a68089178a08b40b58485144515363a7874b0903022426d864481d3018430f8bb7104603a403780c5075a04be1bc882c81d3313c41d874f0e9603a424684af045a306c2658c0c81d320ec12c87e5011e13540da81b702b227ac5ff403392c22dbc4d7402380c22d4c019802303de03a40978bdd14522ccc0f7825b04de2f0c12b81c5032d04be5e6884281d3008c0f7803300c22d4c0748bdd09022ccc09781ef04b609cc0448bc504ae12245d3448180c22d4c019802301d204bc12d8bb917f204bc12d81ef178602240cb8b3f0d2904be315827303de096c5e18257032e01a430740e9804607bc0308b5310861f9413982651602096412b8159134501965158a66804701845a9803300ca03a4011812f0cee2ccc011827704b602245e284e7090229d42dc81f30ac6084a240c1c3138d04be42189c701eb09dc6238088804718b412d862b04ee06a432580f5112e008c2408bdd04ae292c0ac8263032e09040e2812e89030f34515825b04ee28d412881f3037615342558a4280470f34515889704b609dc51a865d17ba095c109820f149605640b685430ae62b7c081826317122dac4db8023006e090421084e704f6102449d890d01ae07ac0f689c100e20ad42408b508cbb096c13b825103e606ec16d84e507f62e2425d8602837709dc27381cb0886306a07ac62d0c96096c31581e3037603d42fa82128c9706a45db825b0c961f1c2ba8077043903d60d4825b04ee28d40dd85f5095612ec10a81f103e6094407a814704ee0f3451583fb18ae139c0e941bb8352096c13b854d04ae06ec0cb454d84b6180c128820d1816096c13b8a35079a28ac5c484e70242306c21a81528a8b096c3e688bf00ee06a432e40e984b201845a9803300ca03a42a68bb912b22fe42a283331891151613b8a2703e615140444959976e207a2a6c06116a600cc03280e9108609dc4e38bd10a991a3625684bd07f503a64ac862b04ee31f4316816704b201845138a3503e62edc074895f0d1a2f0459284c1095a12f45ce495f879a096413b8a3518fa15d41db8c73042a28ac62b80fb188a29424acc62b04ee31f4316816704b201840ea8bb7144e28d4074868d0aea0edc639821516d2180a346c16704b21a342d5882b146213041d6820d018a01bc0d1468d976e059c532879b0e3a30bc22983ad018a030c037895904b21a324acc0e101f2083457a814518ae025c4af834912b129960b38259146213042a1820d1816068c03780c5075a1e9439584531712170c2738c3281d309640b8881f149228c42ba820d105231740d14065806603a403081df16a601944e34a4b8f862f543ff48bf8f9a2f5441441a987720edc32540658c5a019464a83b914ad019645f8c3500c904ce3e78bd5142e056c415838503510196316862b03be225c1e68279149604cc03287c317aa056c0d487fe94af096c3de807717aa1f7432ec575043b180c10a848d17d1019612d8064835319741204065829a266444b80f5043a24ec0408a9500ca255c12b81a9193908764cc889714ae243404e8501099625c410e8c9294af111c0aa4a4b8fc21f340ad8bd50482197441448bf986a18b412d862b03be225c0dc89990e2e31bc03b8bd5142e24ec45f8575042a2ea41d18602917f1f7408587fe8e2f1dfc3be815b17aa09043d2865d83ca2f720dcc279079a04ca074c03300c22d4c12c80e9108618ac5dc8bf881d319740778135037209640308089178a0f3413c8a57087622fc33b8bb9186a2edc64a8c9b185e1c5c38d83ad018a03a44d748bf84f202245e2843b079a295c61a88070e92)))) (q (q (ReplayFast.packedGroup 6 0x181430f81b9084a1fd44f587ea962f03e43fc499d8bbe00544ce87e9076630d450b87c3144a2efc50e85f315930804037848d048205640d0499d8bbe0c240f3899d177a06e44cc810b0fc20ecc6338c35048205645df8b170be5267618481e70bbe2674134810b0c8b307c0458644933b177c61a824102b22b2465a4309802a1f540858c1f011626745df4097812e1ec461b80970f62312404b80150f0a1e1c0f387b10bbe0c245b4877f04d209040ac8c2b144a2efc05a806f0f4a271c0f084b918bf2f3462ec1a318a30a6414b810481d30de43d24097812e03a462887d1167e1a4c253c377094d31464e381d701ea0fc61f8883a81d3025c62889c701ea32c413a826317ee2c3465c8a7512ee06fc4d7822301d1314604b8c498612271c07a81d7002a24644fb85590aa22ff44b18a1913df0de4417496386f220a248cc7f314321fe204bc015012e1fdc3f2880703ce09a458f8581178a210c2c98589106a0dcc41f4097802a025c3f487d7144a02d43ff83770ff6015c0814097991e0c244e381e11882042c00a8097135d04ae1018962812f04b4095843907be00140828993123204f44f740338066246404b8bbe9883177c00a87d503ce30d41208159192a28945df84b9016a01bc0d187dd179a2b8601d8ae093cb0de43e443eb8ffe0de4402430986122da418483eb1962201a1f5c0150612150c5a587f70fa2079c07182068613150c1f58309143a1ec2184c01504ea059c4e381d701ea230412b853915ee00244bb8ae913260c244d78c4112c3308c4044309948a06fc0e089e512c20c244fa4c41844604e44fc89ef0b9a103c2bd43eb802a0fac2a18c40988f09a458f4c41943a01844d743eb825a0fac1ef8c408c8b042c0f38957133219140d68240988b005c0088c84988315ec618c3790afd30a60d0819d006e2ba2612c0190016020a60cc3290f992cb659687cc981f303453e8808981b256c420858d106d256e2c48593106524564a48915012e256a602c1c9090a300e09084e8933b26744ab4bff89ca30625fec839143221025f5c07712852fa60e481cf160e2a025f1c0cb1456315a49ec33317ba24f24a9c33312a62f76194831d103d2f5e00d800d01012f461db8602979b0ed45eb82fc976b0ca45da43f19432210a182c0a5060a027a176c26705d90fa61f883e90b712ef631489c6976b0c8c40949cf866a0a9c4e74b9f8112306c2e5862c81fb03f410a4aa381ba036c0e544c5882e1312549c5eb154507160e28a92973b0de43494b7f8bd230c25b4c77d17ea1ec202ecb6900b9220603b80790f8d087e04581b1043e088c440824096ef28643f04b758c421f3a5b8c1b1021208ba29bc21316da14dc2bc4b6f84e22e7a38cc7190e3a00825afc27316bd2db6107841b04252cee1388b3a96a307bc6024113877212d43014111822604445a8426d84da2c524d1c269134609025b4c00515291a4e5fa869296cf09a4136880896a707bc5bb46358c6a016a209c413081e149a59fc0770fa12cce03b87d2964b137c309421d89b60872480c09d1201295e2198a56893f127c06283ad105d266e0b381d50339260e51f897b8866053a488c08f0141240e481898313362442481c903027604f44bd4b1d878e182a106c251041a0672589c5e5178a02241e6843b00c9267604b890c920f244c4ce81371309240e4818139120d0a8e1518af50072066a583c3ed07e613a2275c43f09d52c1612c8573097a17f2580c58913f12b8e332863695932efc64a806f17792af655e83c90c5a2dd253ec8050b0e2002492c2bb1249299653e847b14af10d430c490b844625c2099c1331215292e228850094870d0c1d04a27954a2a42511c26d09b2181a4f5c457135e14844d2490586862e3a38bc1ef045d192e0ce82570bd22d322a2c5e907f50f665968842875f16845e24365878a0f8a1b1c4b317c50b6e13a84e303760b6a07cc4d901f105be1d782e50be504ce48281391261040e0478b1281f3023c0db406197fe201a011c5b10c31005600a802300c203e450c854481f30054011806101f2192c12d8267077203b425a86030c4215d409981ef17b6096c0f7820f04de12d41dc86030ae6158c2f28103001a2b5c0948bc28267292c1ec8a1705da1f3a07cc01500c2192c00a802300c2096c1dc80ed096a180c310856301f204cc0f783b904b617943028bc304e2049411985b306c60d940b7413384b612d41dc86030aea150c076862104ce292c52b81330b12171207cc01500c2008c0ee80f903de099c2f0825b096a0ee430185730e2e083c0818adf006e0be4486893b065e015c03b87c481f3096c25a83b90c0615d4076862104ce03e45258a57021604cc4cc858916e2271200ac061002a128c2b48a31004628644ac495f8ad2096c59e4645966a2702251c4b70c422d1a24fc0c507b30eb4415837f075a18242c487fe81f315343c3401580c2179407c8a2900c2096c07c81ef041e03bc10985730ac6179400a415189460f6424f40f982a2059c030825b01f203bc0ea8215033a17d44e340f982a2018412d85e500461814322862b1772271c13a8a2701f208542a18959193616ac58e8c2a81f3096c07c8b69041a17f2322c16704b6179425b81d717c6067457280d901f209d451381f3041a28c4571808300362e8a0a8c06104b6008c302864501de) (q (ReplayFast.packedGroup 6 0x12d437086e513861f2413687d30c3a02242fd84df09b629ba5a2c0150f7e270c3e4808f01420c8c1bb87c4967f017400a87bf03be270c6334b1f87c60dfc06241838a86060a58bc03702992b1e047831189aa0c4202ec05d00c22c5c37886f5163e1f9c30e808909be136c5c987db077212d45ea8ac70fb92cde1228232963f2f543ee826706f20dbc3f18b2b0fbd2c5e02e8061002a056c4db8265170e1fe430e8c08958f29bc2fd49e58ace17ea02ec9e503be01dc02e4a698c360eba4cec0771339017649d805d032d2906002809493eb225c12049e5802a27943f987f90faa285c1bf83e293d709c453a49e5936e2ddc3f349b780ee056c132899d942e0e140ff49878a6a2e142da46cf876e15f2135cb670fae09ac3f341ff848203040bcc1ff02f1131e0248ac715f50fc61288bda80c32da400a80610fa21fdc1f884c704f20f34367880703ce098c50b8385048205640ad87e503b2138c52f864503951b3e3e884c704f2065c0458a17070a261436787e4898f210c1338b9d098e20fa1f8c0610fa20fc45ce862d067b02244e3833d032d26160ad82650362090408481e51785246630f83ae80c300540308c148d9f2e0c63c4061962e005460a8bf500c10cf60e181de86770cf419d81fa8d9708c408481b28c8b160459b463d815e02cc31e4639806e1044082463780fe01f459880208ad7270c4f7455d92862a744c2454d8ff228b442043eb8346060e0708206821f270c1bc87dc812f134c27789f480c3270c4f24051865e31fa019c015012e0914121824900661e143d8878704be01440c181911856270c3d2806103ae30dc2ae406184c600543c287b10efe0784030810f0c3e0f6651687ae821f0224286851305f20a4c0cb878d15820c8c657810280c32c543d94051806600543c2809704be1ec4123805100c20b6c1d589c7186e1e92030c78704c61ec43d983ab18ba1532028c78704c600543c287b10bbe079c36786cb0efe09040b08163185628945df80af016601bc0288bbd037228744cc854b0aae0442028c77f0f0e079c36786cb0972067c0708207011e152c2ab8111183d00ce04b8247002a00cc12f80510fee201c4e1882d00c2075c0878c3701e9043e41d826307b1018600a87f7138620b4030883b065226ec1bb833480c320b440382db10860bb41bc883e80a3005402883eb0fd1014604b8033002a097c03081d7021e079c0c485df02e2069c1d983ab04c6090406a8bb7144a2efc50e85f3015e02cc038854b0aae080c24186390cca1a3c338849d052201444c387290e360a4c19483351315157600a825f0312129a1a3c3471449043e00a89190c0a10943f58bb5066a29a2030c097002a097c0198061021e271a184c56b0aba2ffa087c1e70bbe05c40d383b307560c24087862c8613079c1d985df02e2069c27a8bb7177e01c41318241143a17cc2ab8ca480c300cc04b8247002a097c1d98a25177e01bc4e38a1d0be612340cf8061177a1fcc30280f986521094631406185b6189c3fc8c5d068a0d241bd8af1136d00ce00a80330fee1f94403806104d2079c58f8581011e03e40db8c1d108500ce04b801504be00cc18481e10a22191431b83eb938628b41f5463783ce18dc30f8c1b0b02311c379ca2d0fc518de1d586270c6e042c5a54645802a27ac3f44309876605c400a83090c8a326c5df89c30be6287403787ff091a150c5e68c51033d191618483b30bbe079c32281b91332034c086810b0de630d41208a25177e17cc05780b300e2120c571464586120eac31386370216191231bc7dd0fce2c341b687de8613005418487e88067025c00a825f138e062401984a7944a264c1a3c2031439050e2868088806700543f487d5021600ca04bc015012e1e143d8878703ce177c1d9826307561e94120815918562fd45df8a1d0be61df40378636812f00540a187f7138620b404b8b3f094d025e0a180150fee025c4e1882d133a0d1c0eb8c3693870eb405a80c2868f059c00a8bb710460d1c16d883b0c5a1a4e1948bab13750d1e0b388070c52210c31384b9146630a403789c318ba03141a380c0828700544ce81430fd20ecc6588c9b177e0eac50e85f302ce01bc3ff86378a86123462f4143933a025c5fb814303c6310431b861f162d18de62083ab0c4e0de434987c88287075c31681430c5117be2f78b45040d11364d080a0828709d40b385e704ae079430281710bbe069c1d98a410756043e131824101aa2edc5128bbf143a17cc05780b300e2152c2ab84830cca18e4347849d00a20de439440518cce18dc226810f00a2050a520c0150fe610943f58057065611545208c2697ef267404b8a3918822fdc6308bf50756319e3e483771832318e19a89ba98c331040f385df05b60564131824097ef31043138a1d0ab22fdc62ecb0d06e631261bc88269883005460a4c3786f218b251cc3b314712c5e5fa8a2d0f9d28e65df8a390be5267604b8015133a1fdc3f2880700c2079c13482270b0219140f0851118362c54421464584d2225c322499d802a025c2ef899d03c2077428d8b170fd230d464d8a25177e0eac50e820100de1ffc2a18241179a056462e4b17933a078428881dd13d6079c58b826902162c7c2c08c1b0c4e2d2e1d58a25143a080c1bd813f06f2015c4074b17969631024f5c1e1002a1f5461a810b162e) (ReplayFast.packedGroup 6 0x1a6138801b061a16ec013862704ba28d431584b703b613d42f6821b02e200541328b150ff21d5c5db89c3104a20bc5188543011e26fc4b8895702a21a24347864d037a03ac05780bd007a18dc04a8069034103ae06080eb04150c36013810f04ba2ee464a8027021e09745dc826d17f1043e00d8015021e1f54114c7e3145a1f92087c01504da1fe44208a2d1085006e00a801b021e1f543f387d7161a270c3ef836d0fb906de2b38a30821f0054087801b04d62c5204bc1e7040d006e01380150036025c3fc8bf904ba130453581a5938620ba04bc01b004e025c0d2862116ed069612e8bb91929025e00d8271004e005413280970c42069453a8a9f01160dbc08482290fe6134c0db42298abe134c4e18828812f08a400d802704ba2ee404b84b708e614bc148c37b0661025e04b80268453009c00d81db04520dcc0d2c015034a1fcc1b287f0834b2edc4e18291034a28c440f836510390a464148365104d08a601381db012f006c12e8015177206a403387f30fda01e458f4067938630ba00dc015021e025c1388027003618a4239830d04da1bd413382290522019c2658b1c80cf08d41198123024a091412881f503ee2d340d0819d004203cc0338c54852316042d28609078a1f7a114c0f102ad006e04b8271004e00545de8473061a006c37a826706e608a43ef8529078a132c305401b88e609941868271002a006c29484cb05221604303401b8972006c114430d81b2036c0a7401b8036003438e808300f2250a148c5dd046a08cc1bc812503ee15fc1f084f2845312a42598be70bba08cc1bc81f70afd025e00a8097021f15ac3fc4097802a025c08787d4812f009c0ed801516ce009c0ed8629012e270c4b141a9876e2a1a08cc23d03ca1b2a032c0650dca1f9a073c0f100fe067a032c4d909a21f82030c201143901762f085891345009e01380150f7e018402e877d00ca039c30e861b0f9e270c3e487cd04ee1b8c36f81a7079a306408c87c304c606a42c6836f0f9506a60f38229044e011c066808b014602840388075035202bc31a81ff88a2171a0d4c0c3041208141c1837f0aa629ec186865109e22bea08ccb7b0b020ddc2e384510f89039e329833c80cb009c3be805d00c21f4c1338065078e039c3e18609165a16245ba40e784ce0a4459640658fa6019407387c2822f12d42fd40e7802a1efc2f68bb7138606a43e387c905da28643e78a4913c9019608e8a190f9a0764032403f8b1a198a013c077004e0174030803f0ca60f6c3d6403f807e009c3d98061023218843084027822e01dc02e8061002a039c32983f100ee069c50b80c107060dfc1c280af0166168c13181e703fe03540ae81970116028404f8bb5056e009c2c08c1b0996190431a804300822e42320c27d0629131e13e84c68b470f6c40140e7822e00fc02e8015142e0dfc073862b03b2168c3f487f916161fd22d1c4e1142e0dfc1c18077018209d44ce80af016603540ac823d02ba1904270849f0b461412320c1a7021207240e5808b0996182c3aa84c70629168e113836f181914162708809100a2cac1b7880081cf018401f862117aa0de4073882e89c3098c1338808885b18345bd4117807e017408b829184de2e0a08bc05d007e0184148811687e31fcc1edc32908990a4603b844d065222fc0cb808b01420ddc5da4117822e2c9c1dc862b023a045c3ab875317862dec12285cb0c0612ac25d8be6822f0f1c5a4858116f500fe01f807700ba09d408b87ad065228640508aaf0f65045e01f805d00c2194c3d981170f0e30fc1dc84b50bf62f5417687a50ace1eba08bc03f002a1e1402e80610ca61ecc2f0826703fe056413a8119022e30aa08cc7b304ce1ebc5958bd50f560dbc3d24117877212d42fd80ed048a1b4436682f30ab62e8c5768bee807f017401f808717d6076407a8b9312b2286441240e5870a090201fc03f138d009e03b82630182009c0f3899d0cc602bc11380d502ba010402d86430c8218cc27883db023100fe02e81d901ca045c07a805d04ea01dc00a8bfd052220243fc883d0ea21d540f382630652285c0608385015e02cc120815d01420294045803f14ea18bc2db8c0d0c8210b45084291942e0dfc5a485891845045e02e829101ea076403b8117107a0ca45d5894885230184179805d17ae0a440448bc50b322ffc00c800b01010bce1dc8b4a8523017408b8bd513dd045e0ec80e786f2286445f40e580ba01dc072811705220474030806581ce09bc08e85e517862dec06f824504a207dc57f81cb019613742708065076e05542368505157217f2148c0871279045e072808700ee01740ec895281cb0174072807707e2250a073c47302a9039602e826f023a01dc0d38061002a039c07a87f901ca29a43ab8753023a2b6a073c05d00ee018400a81d916ce2c5c137811d034e168c072c3b905be086c2f28951135e2f0c4bb824504a207dc02386010bfe045c25d810705e6196c55c899313ba19bc1a280e701ca0a422d1c11d17862dec06f85a296cf28643f94adb97862dec2d1c2450b462b6a58bca190e7d2a5624685430c050fc608e83f115fe2c5c54a41ff80ee07fa5a5c4bb168b15942fd402384e6008a56dc3b90c0217fc25584bb15b52cfe2a3855307b9220621b83fa8dcb135441e405d80c2005402e87bf0f7a2cfc5a288810772))) (q (ReplayFast.packedGroup 6 0x9745ed862703aa09d45e7824900de066424f80a704d607e40a6426b8c4e09d453a85b712b627e20fcc0db03aa071c36580cb0a5a11d423683310b4601fc17882eb0682315a0cdc01b004e1b3c022411f961a1cd2083cbbf0fed029e1fb87470b6a2c02022c01b004e075401c825d177900e600d8275004e07540b38045007228cc0cd80d901e603c40538bcf096e189c2b58641169a11dc0fc853d18ae276453a895b14f9029e013801b03aa00e451980450c56029c26081d50b75029e013801b02ce075401c8a3304ea181c013801b03aa011431581670072066c07880d9014e1904079827518ae07e40838a3f0d020cf2083c0f301b207542d185ba8073011400d8275004e059c00a811f0bca095c51a8039096e266c13580f301e2041c00f830d14a62e8c29c8886861b03c4079827503aa059c2334107896e09d40ea8167023a2bfc0fa8a3f151a315c28783b9171900e600d8275004e059c08f85e504ae01140ea80150c562ee413584ad097a041c151836504ea179412b8a8d06662f741868039131625a450185ff141e0d241db85dc854709d40ea811d147e25ec274411f80de011400d8275004e07540b38627023e2f3c3a8856b0c820fc452981c909ba0f2c0798a8108ee14f4151849f84ce141424f43cb84ea07542b58641179e059c4cd864b169a0f2c29e82a394ea0a8a1f8c1d50ea2190413a816707e203cc07884678c9a1b9462b43f183aa1d442b5864102ce09d45e7806f1336192c5a684b90a7e14f454683cb07e2055c23a864f01960da415143cb977e201a0c3c275179e07540b3899b0c9607dc5a6411f808a189c00d8275004e07540b385bd023e0f2c4cd8607133600540ea864104ea189c2de8167030e11fc03f84af18ae07e42d1898307f50f2e013801b03aa011431382750b7a047c32080f308ce294c51e8681019a0f2c151896088ef09d4549854504ad119e01380f100360754022862704ea16f408f864102ce193462b8a3f03f228dc19ec01b04ea009c0ea8a3f01e6189c4b08155086611e41b882a392b6276208fc27503aa047451f8a3b014e03c403f8abf1335029e13a81d5023a28fc583816715fe024c048833d0042029c2d24045803609d401381d502ce01142f28257146a047c519819b096e12b4078833d05460d965298c0303910a8e00a827502ce179412b801f097a12b425b84c1146a07540488c5705ba0ccc5ee81f901560fec0908467147e2ecc21d8477035228444d88979141a282415182ad0576280a19ec27503aa059c08e8aff03ea28fc5838c56823f09d42f28a3502ce095c00a811f003e0d94310833c86cb005413a8167023e07542fb8a53039204841b284ad09d10d960b382750bca095c1b285d7110f180c1c680cc8bef047c13a81670bca095c0ea80150bee28fc51e81fb00122a345dc8a310baa05522fbc091002a09d40b385e504ae007c51a81d5024219344cd84c1095a12f41998bdd151a0fec16e830d131600e429f888708ef17dc23b48878352283c50189690692177610187ee823f09d42f28a3502ce095c0ea811d15fe07d451f83f1151a315c5dc8621160d0116013801b04ea07540b38641008a28cc0cd80d901e2047c5e78473169a17a40fc825718ae14f429c8a530a0e177208fc0270036059c0ea8a3304ea047c303cc0514a5047e31480270036059c0ea819b146600542dd816704ea03640788c5703f218a407981d50b4612bc51f860707f50116013801b03aa15ac3208045023e1d4606c8c250972266a08fc1d502ce15ac13a8015067a1d4452981c90a0e047c4cd80f301e22e8c0fc802100fa29d41bd837900ce1fa43f787eb161e1fc23a8c27503aa059c04880930d9e03cc078864d00421b9651f81f917451b3e23986cb83aa055a326c093012209d40b380f301e2020c01081f90b450cf62398275179e07540b3833c808b006c13a802703aa18a42de80450c8328e43a745bd915628d2022c6290036009c0ea80450b770ccc5ee89d6830f09d4546833317ba002407888e5030e266a022c629003609d401381d502ce005423f804514a6072451e8b990242266c0a480cd079616f42dd40458036009c0b3807f08fe09d462b81f90b46011223bc0cb0741011600d8275004e075451f80930c520054303862906e6293c2de85bb08ee0cd45da892d12d226c45088a09008a25e2303c467087616ee61885dc8b4b09d4549825709d2225421d843d11f6236405f88868b47059c09081c707f612bc57641f98bd207e412b456b84ea075408e8a3f0acf132c269c3c70953099c30543f181e2053200fc3f7003e07ea1b2cbb9133617f40788af7002e020a19ec33d169a041c325853d0a72177219ec473067a09d40ea8167133614a407980f11746020c2f4801704ae2bdc29e85dc867b09d40ea816708fe12e45198bf300fe01f42f4825703f2315c5d78020861b14e457b8be900122a32135c99b0bfa291c07985390d9d082e40383ab0ffd043e11a82330246094431b81a080d300f405980af065618d200dc01b0efe09b43d9401b804e005400d806904d6043c12e820b10121fe40f38bb7104a2ee42608a310c56150c0ed809701c2067c0ce806f02b2039607280c4841709ac58a87d705da1f8a075c1e700b902f6247811080d3006c00a80690faa1f9c3f182671656270c3ef836f0fb9) (q (ReplayFast.packedGroup 6 0x289450e8ba100de01c403a8543080e12340d0819f02b209440b4816b01e609040f681eb00aa187c3fa854f0fde02dc5e68b2f0c92195c01e862e80ab1fdc38086fd0e0618b43f9822d091e306c0888bf080a700543fb87d504ca041c5d0806f091a06840ac8c08800700543ea87030bce09e451a80031772130408781190fde06cc1d680f316220312001c0150e06179c13c8a350fee000c0838ba100de12340cf80f303660462001c0150c0a1fdc21287eb04361c0437e891312e62594083805500a602a455a8071000503c600d8017004e005419e81b9186a0cec1a087e5138603c219dc33b067a006c0dc8017004e00544e1839b01e30f342f383b9145628c42a18279146a055452b814d01c2025c3ff8a6f05b203c45dd439b986a06e41cd43418bbe0d021cdc8970682201c0f38c930c1a06121a0cbbf144a28745648ba0867b006c2f38279146a005c013833b067a1bd41a0810f13861f721a0c33d0dea1f944e187dd0682168437943418bce09e451a8c1b046a08cc091825103ee18dc0d084bf17310cf613282790bce065c08c808b0c1a0c3444b8c931686090219dc017138d0bc620b84c2830b266448589c4821f28c42608bb90ae206cc087418184f2179c51a8341076e0bc43014061899e112428040178036018401380150302061400b82eb976e1fb200bc7d504ca005a0d4c58d0b89005e51881db0fe61f5413c85e7032e022c00b825702b22d720c2c0150faa1c0c13c85e7146a2edc3f68bb90982065c17581190fde06cc1d680f3018a01bc0d1825102d22cec04a4181803601840138015067a06040d48c9b0b562edc033821f04f20f340cb83b70bce17142a18603030a12b412b833b07420d9603582dc843f16341b7881c8353186c0d480668303009c00d81db00c20cf461a8015177228c430d8543138606043ee88290ffe079c10480af0166065c04584cd04f21ca4392882b0a86179c2e285810b0a087c60d815902c2132c12b855f0a7204441fe857c8303009c00d8061067a00541e685e7077228ac51881b904f228d40cb801704ae2eec0c08a6f14ae054a19ec33d0dea270c64a82eb0fb90cf653482790bce28d419e8bb70b56019c38e83b702320bc43018341895a12f460b42f18a860bc208cc197011604620cdc2790bce28d40cd8a46867b065c0458a69079a179c51883b90a8628ac17589c310560bc408c430d847a07945b8401795ee004600b801101290bc62c085c485d7065c51884c1177209e42f38a350ae206cc11a8123028e2a420d9c60d1822305a08ccc1b007208d2046c6610d1d01a62d0861880c3009c0ed801b0c0a005403480610fee1bf438087d50fd21fcc21287eb0656041c5128ba1143a01c403a8493091e046431685d31836132c280844b06f21fbc0588549022219a42af808d0c75046600a87e90faa09a45d0848f09260cac2ef87010dfa0224265850108a21fd408c8159048206cc0f681eb0221018600d8069004e076c00a80610fca201c4e18bb7105a208c61b83b504d20f3413c85e701122f142658197011606d40ac825706762e3c5d34061804e006c03481b903b6177c4e180610c5a2efc512806f00e201d40578c351742287424685570a96080412080d502b2120c0d1814b06f60de410587dd0e522bc44078111133e2694164890880c3177c00d8027178a160403086f3177e2894037807100ea02bc15181e704d2090411380d502b2058c2f78a2d0aae152c3a28110854728b44024061802a04640ac85df144a30d4030824082332f142cc82790bce095c62281fa80d3006c13c802703b6181400a80690fee1f543f985df04ca10943f5832b020e2e84037848d04d618b42d08c1b0996046412081590346051c11a426b81120ebc2658a4b0fe901a600d802703b609e42f38a35008e18b42d08c1b032e08d40918125028e289a023c21b0036009c0ed8089178a0ebc265843b0b52065c04580470e921d343a787e5107609940da89c3176e05844168823076a01a45528ba70652121c4f682fd04330a4c19a406980de01a404f404789960054023855113ee183c2bd40478fc61d143a082650abe06d45df8a2512ee058403a80af008e0862102c47f0b4507e62168044833712b458941998aaa20b20cac48d033d061e13483a881e30cec1d040e998da1caa034c06f0c6e030403480a080730424265855e8037009c00a801b00721ecc3fc819504ba03c440481e7176e209426080e881e300e4013801b0f6606543a9875703aa059c57f826f04ba179412b81f518ae03c44cd8187095a0a8a0cac843002a153400a87f910860eac4f740e9933603841028207016a150c5e8882e8073006c01c80e9004e059c00a8195029230aa0cac1d70c21052612e84c1185228c208fc4b7185217f2074c0390f6202b600a878507b2029e00a8785138603a204ec1f7046101160ea811d04de28fa01cc01b004e011401c825d04ea02740ca80a70c4e159c0ea8a3f029214a2053c027003609d4053856714a5029e013801b03aa01142398155003600540138039048a0754022809d01b203c45ed8473032603cc0ca81c70a56029c0568373023d02b662b80ad165e0dec1c7839b06620a8417e40a78fd21c3462b89c3165e1ffa04ec01b004e011401c825d0336189c05381d5033e055c28b8913128602744eb40a7848a) (ReplayFast.packedGroup 6 0x8360b68c0a8417090c119420586a2084a007c00f000a02020fcc44507f507ce12d860283db036406e819c836718fc14d84190429066612c820c832b096c5c48602832314dc0c7c1f104a607cc521418981b2036c0a9414d81b205320c2c1ef04e608ba0c0c359071505f612c8c2c829b036c0a64157882a0a6a04ec2730b5202720a7cc170c3105262f381ef15a504be211845c8233015c051410f842614d45b68c86820f099c5954103876e279207ccbbf174201bc0ca40f5824e08d2078c41b0af5011e02381990fed011e2a880468007000c4e340bd933202f44c04027800e2902001c027000604d407a81e081d312f42b285fc817f038c4c040bd826e2432053c93911fa04ec49f40678ade084a013c067004e1ecc05380bd00122fe205ec0150ff220f442189c3105e0d1c1bb881908aa015c0a240a7802a019c3fc80270f661f4c0718b3303c61572033c01516ce019c05e80090666029a05eca19004e005441d89590766270c4148bbf0be617c41a3806f091a150c5e68299052e04144c940a797ba27b2033c01500ce2d9a048c7ad01c61f32041cb0316c22a7454b8bcc80cf009c13381e3002a000c59680e300ee1572023c54f0fdd00ce0948234804f04d4001401b888214ea004c25d1771000e00480150f0a00cc3d780030036009c3298046804f019c00480150f0a00cc001801b004e09dc0b385e70f5a18b4194825d04ae0794615844d098228c4037854307d5019e00480150f0a00cc3d780030036009c0b38c7901ea1eb419489d706660524023ca2d0f6100ce0538009808e000c013801b0066075413b801503f2002432984e30fee201c60d8a3f003f160408480ac801300540fc85e702ce09dc00f80bf00ce0754316825d04ae002407480bc8013059c2f3827704ba095c5e081d51836294451f853d012208140fd800901061a3451940e984ba28c423f853917fd02fe00a861b0fee0de44e1882c8067006c0238003004e075413b85e70bda00cc31684e3183629440228aa3147e1604084801503aa02fc3fa8a39176e2e8452a82450fda12343f78b2f076a039c5f140bf854602b60f38263044d00ce013801b0006011c5e485ed03aa181400a803301f21fca019cbc903aa00cc074873e80670754056860d16f600cc5e48bc1017e03a65e48692817f270c272873b100620a4531826306122a2c1228340815b2f242f681d51782181455e8c39149e02b42f680150fe610943f88329139e1faa056c3cd0bce270c05680e90cb902b60ea85ed1792270c05680bd86662f744dd40ad983617442cc81d504ee28fc5518bc9173e29442d1837901e612fc414819f083e0ca417789e880cf28d412e874a803f1d3c00f805584ba095a023c027000607544e3403383aa03cc23781568007000c3bf8265002a1e1436886cd0036009c0198c2b13861e9402387b104ba18742608a3103c230a40ac825100aa1e143c381e713e901565188571098209e40d98c1b0472065a023c78513861e945df8ba1143a28b4037848d0a861ebc5e6861f052e0a640f08105033d00ce00180150f0a009c023825d0f620f6400d8003004e011c12e83af0065011e0018027015a1ec45dc8c2a807b01ac01e4003808e009c001825d0486091400d8605002a015438186ff0fee10943f58bb7020e2e843f6806f091a019c0ed819f01e60c8c05e81b9196502f60d9823280cf005412e87f70c0a10943f586ff0e06091c31687f30656019c0dc80bd02aa06240a940bd888e11bc28084cb14e501560238027000609741218245003605c405e81db0c3e01540dc8c35045202fc403818503ce160407840bf986a270c5db84f50bbe0ecc1518bbf144a19ac50e8ba103ce01c403a80af10561d143a085570a9609041bb8163102a127408881030d122e44020862e80ab2cec5e1823301b6187c0ed80bf0e9e2d3c02a81b301e6270c0cf8637105902fe1d98bb7177e19ac5d0806f10421d1c246819f01e606ca05ec047004e000c12e801b0c5a019c0dc80bd0232306c4e280bf030a201a05fc999004e097400d8a25015e065c4b880bf0446043c4dc411984ba174c31640bd8036000c023802704ba18b403381b90312270c05e812f0036306c5128a1d015e080c4be8991032e009c12e896b017e088c4c4810f84160ddc56040bd8ba2054a033c243048a05f202ac5ab176e28b4411405381e6067a023c9c70006090c00d83cd0c2e132c013825d0c0a00540ed8189008e1fdc3f984250fd60cac280826b088e06e40a940478006009c0c4825d008e2edc2538822808f011c00180270322063c0ed801b079a090c30a85810c2e09740298c35138608a402a882d007a0b645d3405587660a8c5df8a25143a19ac5d081e7044e01c403a80af0aae152c41c87450e8202f2023c027000609741228bc301b6011a029c3cd0c2a185c5d383e105b200f41bd833505f20a840038005190900f61da82fd04320bea00bc0f3029d000e00b801b004e005400182eb192a00f413280530c362edc03385ab00aa06e43fe81e7043e03c644b8a21192501565db871d00ce060408c4053807a066c1db8066807b32541328341176e208a001c01b002e009c00a80f1000606e43f4803d177228c430d85430fea055422385c30b02061201ec01500061fa43ea82650e021bf42f38279146a1fdc2ef8053020e))))) (q (q (q (ReplayFast.packedGroup 6 0x364129822f11b60b843d086c50d861e8c146879d091e0fec33684f9084213c44748679150210ec44888ed0b1e2a82117c253020a0d0417b8001045e0b8427e879c845f109c0828409001a00d41a082f704fa019c00085eb0bd217942f380d906320bfc117885f09ee0b9c1de88df0f421b1436187a30cda19bc24783fb0d0a19e421d82ef0b06238a18cc341113d094e0828409091a003401a834100ce00042f485e509ea094c213845d045e29dc34282ff068a0d24337852f15aa23842eb857884a704141a082f7054a019c00088db05c20b4c3c4422f8812109c22e86850cde2b541de885e820b00341a082f700ce17ac2f485e5020a237420b84c309ea094c46d842714ee0d141a488e10af2175c4724105801a0d0417b806700020c641ba822f07d60f641a4878b0d920fc408288e687e300042f585e90bca03645d4841710c20fec23184c287d700041718797069222e2117c34105ee0c641ba800d0002109c1f582e3156e1e5c27d8349114e23dc11788f287d700341a0831906ea111c152806700020f641a482d30f150dd62f485e5083615e42df85d70bb223bc50f88f500022ea44334319801a0d0417b806700020e4c1ce835508360fac1fe83f106321e241ba879e8633000403383fd07e20c643c683750f5d0ff61b5878906321e321f8c0010bce0fc41fe840106321eaa200c5e70b0e0c643d943fd8f46161c3cc43f1883617ac2f283f10992063445485e7155222821f8c5e711ce2aa44f943eb868a17ac2f285e7084e29dc27a84c311ea175c31243e1884e13f453643d9800223cc5d48864879f118c31143cb8f421b143cb83fb0a9e11943cf43c58bca1e2c3c9854f0f22176c47243bd80620f2a129c51511c90416208800110c60bfc451400d801a0d0443983bd05ee019c0008393073a0d5420d8253020a21d21dec00105c20b8c43b8ba910a9094e2ec85e70f121e7c3d1836b0f322aa42c3887c820b17ac2f28427020a215455b84f509fa130c43b410580020bfc437400d86820bdc43983bd0bd2179400685790bae21fa006c34110e60a9403380010bd617a412485e504a6036443d821306b2041400683fb05a60c042198878877b000412483930bca094c1ce841708362db443b887b06aa0b843cb87a10ab21e0a098c4d709a21b4c09887a6875f062c043439b89e217ac2f485e70d821e541fd84430876223c46584d915f50d663c9878b0ab21e021a0c3411182149444c43478bd6179c0e084ea86130c2442843419182179c2f28628867b094c109432b91ce043c4504309821e2112102c46507f5019e15b830900ce18fc195833d040a0d1a19ec33d05820af4462433d909a0ae4424432b856e019c31f832b0612212c46182c711a60bee10288d880cf0c2419582b700ce2bc417b8341040b17942f3820485ef00041cf839305ee2ea417a42058bb6147c311406786120adc000824904a6019c23e82fb0c7208141848001056e019c23e82fb17520cac1cf839305ea147c1a042fb80020e7c1c982fb15be0bdc28b82fc80cf0c240008393073a019c5708ac280cf0924129806685f709541cf8249072612e417d852303410c2619e832b056e0004124825306120d64570433d86560adc000839b15c22bc419e839b8736212c15d884886a7034c263432b86560adc4568af100022b8419ec24904a6081211bc237009e0d4a195c2ad0592211a156c8b302970364208814a846f17ac2f3843d046e144c274404180820eba14fc02b15a907e620b88a2828f17ac2f4828503f1000600081471131009653685bf09ea009211bc5eb04aa093c2f3843d15820724279422f8a120ef20a5c5eb0bd20a144404085806e062c042410f8a3a0ef2012c33d1181006e2f38b06800304d41278253045e22640a58847111a22cc0218429004a22f41568001115a006c20185e90bce29b422f84f50b7e0ef451b83cf1169006e3438237075d0006423814b11660ab409a85eb073e0e641c980d905061074195801b087622bc45b810f0d0e08dc1808001116219fc42d410f865610ec45b839901b20a0c1c985eb073e107400d88af0076211c0a588b3055a10a409a85e90bca0a7c45c810f01de063407888b50b7e296214fc42908020c0422e88b109ee0a7c45a410f952e09242f282530b9e0d4408742ad85920b0c45688af08820caa012c847111a010c4418899029622cc09a824904a610bc32f8237004a0ab415b82c9115a2a5c1acc20515e10ab65598870804b22640a588b3111a04d4441842f09e21a0c32d866f0852211c0ed818d031622d442d8025115a0ab415b82c315e222bc1a883c5117222dc2e08358855b0ffc4468883085e13c4341858108520ab422e83c5079f13dc45b4025804a0ffc5cb43cb85ce0a321dec5eb0bca0ef21e2c5eb0bce2ec21dec18d09890ebe1648aba87370b0c16488c286b30ffc27b845a868f234415e88528683236442382bd11590cf62f285e70c450ab64468883115e0ab445e433b887a2292195c5eb0bd20364141841d07f50c2646a88c7057a213a177c40305762a6a175c3a517a5053e137814e854710c454242a184ce0f14304409181221fca135c3b3079d08e625a8222845312d430e85fa84471884081421f89562bb2080c4bb0ae2180a02fc3bd07a1001607f8101000a0f7c02f4219827a1012074c25d01d1) (ReplayFast.packedGroup 6 0xa1414383f7051202d4395837906de1d1c39a80250e9e0edc2f283a1079a0a9c3ab85b30b0e278a02cc62b000500ae2898088804b00ac15b83ed07ca0a1406b8025058e0ae41628929124e176c23c8521121d00961ea8024809f0b244924025809e016406a802481af0a0c02c80d714060a144fd802b056e0fb41f2891d058628042ed84790a42272a06bc02b050a0a0c06b810513fa043e165891a820b0a1414180d713fe00ac15b83ed07ca176c23c85211391035e01582830582248c01582bf05820a0c48f802b05820adc1f282830bb62b341808920810b0ed41aa4059810a01643a383b30cd600d206acbb70d69016602c808506f21caa042c31707a9019e06a80d70481016618b83d5009d00c60eb8ae4805700c4015404f938600d2018c031077e09aa015c02b006a270c0274031806200aa027c3770e5500c6018831705062efc5d0806f091a0be40278a5506f61c82027c3770e290096395871d076a0092020c3bf07a100d635a80150e0500c60b78bbe805700ac1df871280570ecc1e88712804b2ca45c6401b8aea2cf2006c00d0f5e20e422a8814801b00343d684510f190036229845710250006012837b001a009400d800115c20e7c1248399072617940158293032100ae0068ba5004b09240068af106a2000419e8ae0803700341b8836f15e10036087800d009e111457c864e801b043c0a588b3115a003400d84fd108e019c14f866f0d0a1954446401b821e052c1428847001a0c5c17b80670bd617a406c802500362324473802b05c6218c01888f1087a0fec20d88f3006a224c09d804311460214436809b00b2190c337840d10ed00d600d810f006223c4000804f0d2e228a018c01b1192043c0a588e7080609ec006831700ce00042f285e701b2132c27d84230062224c0a3841b11e600d4102852b14da1e3c3dc87b70d0a29341b58130806b006c464800d021e00c4449804f000229142228aeb004a0b8c4318037031603fc527836715cd00c600d800d004a23241718863021e052c473884700560c5c17b8067027606bc43680851145006e012800d062e0bdc0008ba9003600d4006831705ee0102012c00d062e0bdc0c6810f0296003418b82f7004a211c015810f001a0c5c17b8067080629e4338866f0c8e1a141178031020a07e427a812e806308bc0188846845f003418b82f7040a006c45a4205821e052c42380d91142228c09d8417028e222a0fcc285001a0c5c17b85eb0bd2036420b801b06760fea0c6c8c90083006c44d402591ce006c450400d804a22c4006804111aa003417d4041855a0096087802511620b3c11b88b6804b2264458810f004a211c0c6866f004a0ffc03388ad00560ef45d6804110b5063627b80670d0a195444682cf0c9d043e00688ae80830b7c1d74025801a009446b810f113900960a5832b050a17ac2f485e701b2009421e83fb09d2105c28788f4804b009408788b4804b0364012804103f2051a020c88b02760c22012c025113500c60208884804b00c42018067114a108c012845e8063019c00086850cde228c5d4885900622eb416f81050a3222aa006c341116217ac2f38205001a10cc274850d0a1622aa006c205115a063417082e3045e00040068ba90a0e219a006c00d115a063417088a2801b0814456818d05c200341a082f70bd6179c00d828d051e239a117c34105ee00042f3810511ce218c1178a3b05fd06361028253031a22842f3824f038613ba127c30310d50636129834105ee0a94033818d040a094c127834706820bdc082800d09fa0a3e449813b10a1093e1298205045f08bc2f58255049e179c27484ef087e0722117c0010d2a222c117800c84a70814006825311810a360e0843f09e5094e18180010a2222844348695111608be09d8844840b0c0445b418d85a62032082c5eb0bca0bc201ac2e310b1006e2f585e5082e0634264400d8682003417b85eb0bca006c46484170992063444d401b8682003446282f700ce00042f585e90bca179c06c848d0036231c21383ff09fa117434181050d821e4c3c4878f09320b943bd885d031614ac102839b1502233c01a888e840b019c00083930bca0e7420d80fb06aa0d64466410580360d0415282d2806b19cc278827d01a62a8415185910b2619e43dd84910f45006e006834100ce000406c8411003623142f585e90d820fec2198204803710441a0800d118a00042f585e901b208bc01a810509f2232c219801b07f500d606c80010682003420888c505ee00d4172885d05fe226a117c8c511a2142c102c3011195041608286d5040a1ed2082c47108c61b5c1fd40358b7e17ac2f485e50bce1b141fd83cf11a100361a082f704fa019c00085eb0bd217942f380d9001a00d40828409045e104412982e10f121e8436286c30f460a341fd866d08421194219843508c61e7c3ce84f9091e23e42c1867884a708bc20881050812003401a834105ee019c00080d904a60b9c1a2828f0ce2191c34c884c85cf17a42f285d90af1094e2f585e9072617941ce835511c20f141a483cb0f521b2424a83fb08c61e9a117c105001a00d41a082f700ce00041c985e5073a08bc20d835504a6109c17388e106921ea43cb849514ed0b9e56a8a1b07c1094e46d88eb05c20d243cb422f820a1024006803506820bdc13e8067000217ac2f485e50bce)) (q (ReplayFast.packedGroup 6 0x17c17086b1002a18b41bc83548017017c009800b0c520b8400c86bb0eba1d64196818a80330bac06e86bc8017004c005805f06320964086801905c21d2c040c0cf0c590066005831900be09640868013003218b41d380cf040a1aea00cc3f507de13b404440138102004c00c8c848103017c04086bd0eba03743a9408180be020406483470e95032602f800b064a02042f084f502e22edc5df8a25143a2e840388543080e0d0408682010482120c24e868904da18c2040c26d0d41002e02f800b0032077c0988081074e05242f9848d0192017c09883a701ba052635d8a170dd104c602f86f10dc21ac400a8b870ea6097c18c40c9874a1a7c1df85f301920f4c24c86ab063e0c3435440dd874a081206dc259029103261d583450d45017e00e805f01921ae413882790d4a1af458486b08193017c00e86b104c2036c13a8271019209e435086a50d7a06342f083c10d46079c2548241035a06ac4aa405f803a017c35b81310d61017e06e81d9003a004c00c80950d620e9c53a805f0d59037617e85e501ba078413a8a3481bb0bf400e869d0bca037451a42fd803a1a7406d800b01be036400c825d04b607740f1869f01021a8c0718889126e01ec35484b5131a05d43298bc30d7a1a9413383a881bb09d418c827103ba1a8435280dd02160cec31082fc86771a9435e83ef01b60fe435c85b50b1226b2193c27500a90c3602886a681e703cc4cd43018772180a17dc59b03ee08ca178c1d714650b160cf8ae105f10aee13489a8809f0b14027418d84b60632158c61d05f5095613b82f08037096c00d410187720402124c24d04a900061248000822312bc60840d381a60442152c3b517b108ee11d830c85470f0c656419b84ba066a12ac2550549082630f82a283db0f2452f821f0085070e30e80ec80ab179402a419184ee095a0c6c0df01b22d8a0c4c1e70411035612e80d481bb037406c825d096e068a00ec5e5003a097451a82b1003a097406e80d904ea070c15d8189034613040c881ed031a2edc37641ed976e1c8a0c8cbb70e3d062613a82b10576007412e8c25077213040f681910312078215dc1c3003a097406e80d9096e068c03783a70189070e15881c30ea50ac600e825d063100760058019010200720e1c26d0de1064630086030baa18aa00ec191003a0ee41f780130386005437082e1096a17ec03b835500a21c3c158835105f224ec4a389450a460aec4a541c3864e2e040c883a701b6004c06c8019155a1bac0448197012a070c0a6830083230cec1ac819117021b9a1acc6e1067601dc1f783f907ce0fd45318329143211343a9433b81b6037c30e862106761b843a98743078e2e1c17686f10e1609d45aa8b488677187419d834787820e9c19383d286772e04375401d803a2e045db86da803b002c009801d00321b845c98718864b099c13286f685ff155c2a583dc819f17b40fe80ce825709cc11840cf86f2033a086c0cf0dfe04341b68bcb0df5043637f83a7019e1c1402f836f0675033e06782ff021a1bfc1928706821b033c17f83e707f215fc1a3810d145a1cba086c0b512cd033e1f383f90afe0d54067872f13861c1a067c0cf17960dcc37d40cf93860434363812b13861a6c2ef80db019e037c06c8a13177e0c945d080b3015e155c2a5820117861aac3848b8100e2098c36e824101f2120c0ea81110ddd04360958a1313861a6c2ef80db019e037c06c80b3015e0d644c78201177e2e845e186ab0e122e0403882630482120c086435984060c92095c0db01b225f409589aa821b042c0868ae286ab1bfc4e18726868f1c144e1872c868b036419e434181be0364555420f84b2083a19ec9d5143908a61dc822886771cc437d8737074a19aa195c07701810c961d285f08633179c13c8a3486130dfc50b43039836142c5e2420f81be03641074301920e1afa17fc2ff0eb61c1c2aa872e85ff0bfc37c854f0e090bfe2a885590e5907b6260825d03d902f606d80d901790bf600580190102002461240d583ae035217dc4a505f6185c1c68397148e091c24542fb84860934523839109150bde14f896e85af0c6c16b42f189c61862177c7750ef216243b442e7802a1daa172c1cf15460b2a171c3c306460a9c189421f82da087a021c5ad0b4e08ba014c029026e010c32c811a85c3000c35842df8bfe0e3430a8a350459053e21d8a47090a08da012c025029d05f6012817c832b00940ca42cf804a2ffa165c02518ad0ab60128ad6854b009462d42a3804a120214fc025182d0a4e0128b4e845b0094116428f804a2d32146c02517450a260128bf2850f00945f34285804a2e2a141c025171109ae0128a8884a70094540424f804a29ba11bc02514cd08be01283fa804300940104205864e28520d0c025034206740318a5a83f3038c0bf41d1904a20740838820813b009404e8bfe835f18840764191865a0f520c6c3c107c504f60998137027a26d2000c2550001043e15f810e83170e9c556416f81c624d20a5c92312520aec498402580820092000c0010339051e12d8b5682630e9c192412f85862472020c3a70081041613c81d081af097425b85fc806b097458d4025806a0fcc1f683e5050e0fdc14180250e9e1ad406180c1176e0e8c03780770e3a0bf42608c5281ab12dc5f04035806a03541bb80b50e550356389803507da) (q (ReplayFast.packedGroup 6 0x88a073c07f01ce0b12104c25d0aca0ab2102c565004107b618f86028323179c0b38190835b306c2888bc48297306c5608196825f121c1b241138d2a2982088c92b009e04bc4fd40d584ea082202ac1ed029500ce25580de805f081401780dd0526015400a87f101aa1f7c00086530f9620dc1e38077022220cc1768a17095220041d684cb104e087c5a483050b02044c01980c88227044c1bb824510222f6c02b87aa822308e44e1882681ab023c06a87cb02b604445b988368223187404484cb19010356132825d03862c5441b4055840a0a4c5db881c806f188412e84b701ae03a42ad81ac800328c406a841b04ba12d4178803702ce000413a8ae900aa2f3c29c811702220082017c20510620c94102829301ba00bc3e5807707b620c20bcc26502b605e45b2402f802a1fc4001883104ba00bc02c8bb7103a13044e18a6b104d00be12e80150fe2186c4198bb71386207441384c1146204042a18561005e1f7c106814d01922f043d584531866170a017c0150fe22edc40e8a310a860994194808f09aa0f5c48884ff014606d42298451005e2d6a19cc61b01122f141798338867f186c074808906722f1219ec41b03450cee2298503152a170a19cc59902990cb626a8a98864b286441b431f897a12b401042d789aa0b5a098cbc109c609dc239861f180e184c2cc813085ef114417b40dd81ba20d4102c3a7040a0a4a18cc501189a170a06ec0dd052600543f88a2d13863124419431588da2e5206ec0dd05250c36069822685b7095416d401783b6005a185c66505c10bfe24e868b05c10bf61738650829f053c17f42f7829e18d2175c14f167d0ba60a7863c81a7053c06942e7829e18ba170c14f0ccd0b6e0a78668859f053c1ee42cd829e19e212ac14f0c7508ae0a78632800309d425c825902ce075c1b1803116fe000403f811718fa0b920ddc16703ae09d42f383cd1792095427181bb04ae28fc29e822b0b710b260f38c4685872eec066801103f50076098801c85270a4c1df877085271a443b8428f88a20c841eb428182ce0b6a13ec61d006909ee220827a829f09f4348814e84ff0edc06485fa84fb0efc0a7427b949e0136026819684bf16845af8395045e165c22c84df09b603645a28020845f07dc5cd414f829e1d5412f874504f61c6c11783ad07661ca43a6823914321cf2117c22f029e1d5413f82810bc20e2a12fc14f0eaa0f1c0a787550bc20a0413f810707161ccc1d6828e845f053c1e38754842f0edc2ff85fb048a12ec255813d031a2a2c0a6414f829e1ccc1e1828104fa09fc0cb835d0116160460e8314829f053c60d82930a8608bc3a682170c361d1430e873d05861ca41b5825f0e210a4e1498217099608bc3a6861d0e7a0b2424684ff06521aca165c33f0a810a4e0a7829305121ca2149c22f0e9a085c12d87010c360a4c3a242c986021c6c13dcbb70d65085e5e2814f8b62167c3a285a70b5a08bc3a6827b04fe0dbc39483ad042e2a3c164804305261c0412d8b05019e053c37185fd0772123438d807b05d10a4e1d6855505250b2654784db00061aca10bc36f0e520eb4117874d05920e441dc871b018a2e4c03786e313861c0410b816b095a122a10bc25d0b5a010c06784bd01f6085a164c22f0e9a0dbc39485ad0596010c4e1870102fa12ec25e82c8859708bc3a689c30e02096c16185430c0612b425582c98dc62e4c38d42c3875a09ec140834a8563136c15842ad897a180a14fc5b104a908be35983b30bbe0a0413f829f18360ab43a2859f045e1cca156c015145a1c0214fc0150e02132c14f8a2d0e890a7e14f80150e02270c394827d04fe187c39e832906da1ccc1e1830a853f00543808279079a185430b84cb053e28b4399859f0e890a7e13e827f0786268418a429384f60a0405a834c851f0dbc394428d8c5a000a0a7c60d029d0a261e4833904f2306c066836906d62b02143c2550c590a1613c8a748507150c51842618c52000a12fc27b04fa114419082cc849f156c08b42378b020d72117c3c3071508b60f78b6e841f0534012420982920332100c0150eed00760b3824503ea06741788037003907b60f68a05057a282a0f6c2c9058627fa0d6c16703ae045c5fd8c28835712ac0104047808e1fd44158559107d068617387ea832b10d42e884788017002c0f6418d80160bda021c00b0085053e005814e8317002c0d0409d80160272012c00b004905f60058194829b002c167414980160b2a0a1c00b041104f6005829e8277002c1494133801608b2098c00b051d045e005828c821b002c14440df80160a1a06cc00b0509033e00582828193002c12740bd801608da010c00b045d0076010800b801602f400e408181c62f7a02fc3b9022d0076005814d003a1b6402f86cd01021afa00ec01d0d39017e00580d901f100662908142802704f4099897f0276265a005c05f00161af41e386910d61002e00c800b0026075c1d98a1701ba1b8202fc05f0032002c00981d701be0fbc2f383e707f209dc156834504bd02065c0869c8033017c3a5800b0026017c0eb86e917021aea009c01900be004c35d83a70409006602f80d90032020418c833d04bd020631480d901020cf4086408181b2129a00cc05f01b20064314820f094e043200cc00b04ea017c1f783e707f2037c2f3817d021a036404084a68027) (ReplayFast.packedGroup 6 0x2d420e41ab897606aa160c3e713860f7a15cc2a90341083e201845508b20b241ea41ef82021584107413980862c62088c27306a9043e4d5813905ad013e0f78111009e043a0f7c11103de0b1c15c892683df247c16089fc81f7179c07d8c5903dd08f611e81b4862b00541fb43058822162420a424d86520c741e0417980ee2fd40bc83fa823b09bc08e81d917b609340fb8b59062a045a157c2a90609055615782b302a901961bc841280830104032424b8082092a130c04104c1011e0208046834301040d042ef80820bba0e8c04103a101660208058801b0104006409180820242001c0410005118e02084e088bf0104524445d80821b7a22dc0410d5d1166020876888ab01043b1444b80821ef2224c0410fc9111e0208738888b01043b94441808220ea21fc041107d10f6020882288770104410443980821db221bc0410e4910d602087d6886701043f4443180821ff2217c0410ff510b60208804884f0104403442580822022211c041101d107e020876e883b010440d441b80821ffa20bc0410fb91056020882a882701044164411808220ba207c0411021103602088308813010437e440780821efa202c0410fd9100e0208764880301043f743fd80821fd21fdc0410fed0fe602087f887ef01043b043f580821f0a1f9c0410fa10fc602087c687df01043e643ed80821f221f5c0410f9d0f9e020878487cb01043be43e380821ec21f0c0410f650f7e02087a487bb01043cd43d980821eb21eac0410ebd0f4e02087ae87a301043ba43cf80821dda1e5c0410fb50f2602087e0878b01043f143c18082207a1dfc04110510ef602088028777010441c43b58082205a1d7c04110490ea60208842874f010442043a580821de21cfc0410fcd0e7602087d2873701044094399808220621cac04110150e4e020881486c301043b5430580821faa174c0410fb10b7e02087c485b701043f942d793660b7c4ca40538966014a161c04101f21fda15bc0df0469069602082b10b2606943fc42b180821fa44e187fe8557010442187f9075620ba154c0411386203a046c0410eca02343bb429d8ab617d46008020851b01041b885c908a21daa100c041051902fe0f180be82370104100401580820052046c3ab0edd016e15b805a80c301046074049878613540478329065a0b5c27f855f145e1404266831300c20ffc2508049011a046a134c0c300ce0ba20c5c245031501b613c861b14d2097419f8bc50b3209a2031c59501760b6a01ec06d00c600f2079c06f06090276079809c846f023c11b41f583ea035204ec045023a0272134c3cd0585034e13480d28267037c5f64105820a3114099429588d60cbc14a420b848a082a0c6c2730562185c154818d071a12c42fd426b84f62f120fdc2ab13cd01a61e6808900d218b205ec25d096e187413580bc83330f0c1b04157853a055a093c25103310076093801c817b187405e40ab80821f5203ec0ab03f501b603e806c861b09a4186411f84ba047a00ec1d700390e2e0718ca880670ee42e985cf05e600cc2fd4389896a09fa1c2c5b116f50dd64e1876717aa1f02143c3cd050e2f121b5ca5d15610da6576802085ff096c0e14133879a04ca0fdc53f03f50b0e1618c2085c709ec5688c1a846f0a9c17182a309960e2411b8c1a82d3101c17f41338c360ee41bc82f301122f140998aa7120901b60b4806c860b0ddc182436786de00ba0a3c3b9028d0d961228ace85d7142428d808885bf04dc497415782ae0b7a126c24d15950b3e0118b5306de2e1457984ec85970ee431084b50bf6156c076824305e60ac40998b2500410aa6209818c84ff18741588bc5011210ec13f41e98c3a0ac415481e884971e140f38786842f070410f41f383e6085c25584bb0ac205340c641f3841a085c13f857109ce06320bec3cd095612ec1258025178a05342fa8ad882f30314060838502f1002e00584ab09760c9402185630595002e1dc81f3041a05f42b984e70015092e25584bb027908960ad817a82c709040ac8162817b0ac42ce8b79071a02f20f4c2b10c3a09fc06484b106ca03620c1c2e9059e0bac0f4820680d309cc034416384ba060a089c113049615b2069c5df03ce02bc2a58557048208940b180d286cb04f456c42ab94ae0aac23d434d84b60d321b1c3c316f90d6613281e716c90d5609e8618800f001c17242df95ea068a0ccc19918510aae12e84bd081e180a079c25d097a03ca154c3df09be06320cec2a905560b6a0c1c19d0306180a0f7c25916a104c630f84e3026232ec1dd411384b2179c30d8569168e03a425682de819f187406b82b1178a022421d80ce81f703bc12c827303de2eec07d813d1836044c0cb434598362a2c26f8344842307bc13882591776084406f8a7e86a329c414f862c839b297c32281cc869b09bc54140fd8aee03f201bc4a3006d08be2cd822e84bf187412f42df8c360b7a172c27505c90d2e12e84b70c050d1e12c8346851316c41444347965231921a2c4db00410bf60968b35087214a2068c2fd01a109ae52385fd076e2e1200ec1f702520072011c3c90045055621b8154831709ac0c543418096055214ac29505a5005e239801682d705ac10e43278b0206b20bec3b902f90c960a6800a860b0d44503429f87920a7a015c52500550bc63108008858b059c19342ad896e)))) (q (q (ReplayFast.packedGroup 6 0x42c4d6896d015a08844e1831d00ba0ff2048c463022200f406081148107041c1fc4061802a12d411c827f06de118c01780610b6e27cc45d809106ee020c4c88111021a05cc120824b00ae245a048c00101ce2c341fc839f05920f82028c01f01fa003c028801501ba02443298001022202a4030836f01832f54056c305083502a606e80910ca60004088827503b2069c09a80ad0212118c08a83f9084a0dd403b866301ca030420880a902b20574059836f03920d4c2db836b13a102b60888463022a0fe40568424822b0c24304411187ea0e7417683ea821b0e641c982ed085d024606e84b5077202240ed827d1462150c00a846701ce043404840e781ce1092086c1e7012e058c070823f033e01bc0724089802a043430e838901122f141148b85099614d42dc828501161194640840713860fb2086c01501ce04061fc839f136e0e7206ec62106f20374165814706e600bc0d2831d1446119206ec4b50c4211cc179805f0ab60432028c0fd001e007c028801506f22edc1aa405180a20374075cbb7086210ec17683ae81bb1874329808909962edc1e589c3011e107464083b703360fc2028c015176e101200fc0fd001e03ac00f811b07f5007e028843f084e0bb40fe89c308260ddc1da81e704c60ea41e68323003e0fcc03b81790142112404581d909c6073200fc9c308260ea41bb83b503b6007c22480dd078608da00fc27902ce0a1c271801f039503761b780dc81d703ac028c11b00a20fea075c00f01fa109c08083f302360fec07583e30232109c22481b905920c9c62140eb887e0ea431389c701d6075c2244101887e046c1f183fb13860e2c20940fd879e003c07e81010c3a02fa080c00f020202fc01a83b7083e033c163410188b2003c080841f0cee100c0f380bf07ee098c329838904fe1154043807b05d6215c5b24101801e0fdc05f8b93138610e417f840281fb03f407fc40313860de420f40fd8c42128c18a8677028e0dec20f8439010e01ec0d983610516251205fc3a505de027e1e38b4881230ff4042c2ed07f1010603c807b07e100f61ba8410801f1114088800f00820802007c01505b62edc4e183c1077e021400783ef146203cc0488003022200f41de801505b6186c5db83c1001e0fbc5188543012e03840c480b304ba02141dd89c3077e079c2f380c501ca0e040ac81a3017e09e412b819715ee022c5778011013e269c0ea813707b102fe1e083ef146215842a1825d020217b401e83bd088e120c0a8840b0d1e1a2c0de8a7b026a0784106832501921034210858d0a660b82007c085007a0ef400181110c360eec00a82db13860efc1318bb7078202440f385ed088e05c403b89b703c6077c07280c102be057405980af001e05cc04b85530a8e126c34482e7059a162c08a8226801f083409a8171129a05fc007820313e20dbc17180c913c204841a989a6810b00f41de80030222005416d89c3077e2edc1e080910bda179c24685f50bf2130422f81df00ee09dc07280c102fe05641018377129e19d412b807d0109024608884450006010410085ed002a0b6c5db83c10122123422f807716d60304101817e8123111408880410402005416d803d077a098c5db83c10772079c44b89bf0482058c1f7807702e624ec4c08c3d032d010600a80030c36110416d83ab01fd00f607e82db088a270c1df803d06f2080201ec0fd05b602fc1e48111088a26dc1f789c3077e065c045827104762edc1e083cd14d209740488445000609742608a31020200f42a18041040e048c070823502a60ddc0ca40bf822203f416d8bc7088a065c100808b13860efc05f809d07de01dc1bb80a106460e6a05fc11101fa0b6c5e389c3077e111410083cd07b22edc1e081cf07de020c05f4111888a016407e82db138603fe1bc83be81fb00542224041879202540478197008213bc4ae40918792111400181e10c5a0edc2f683d904e6040453280fd0c0628c4246845f0122089207ec10101160edc00185e70bea03f416c83a1069e30ec17a806f062e028207ec561027a0444129812b1206009c09380fe81e309440e24093838e25d411a403b978e0a1c2d480fd008a080400a809303ea0b8c06e818107fa0ecc52a8a170802101c59881d7037604ec0a482c3176e064c01d80f1179a10120c0c5df09c607dc0eb83b3078627044dc8971060e06020fbcbf5029b28b41f540fd879e179c5e3828707a216bc2d48a55083e2cc40a48a2d080628a407e83f7029a04f4124867d00d2087421c41f5978e0d420f7c261039f000c518807f039e016203fc167058a09742608a31067e07dc0fa820d03de01fc19e857c839f172c518855b07720824260825d058a08d45bd8129024e085c010411983ae0a02073c26d086a0bb41e24045802a0fec022805193860192022c01507f6098423584f504de2edc4e1843d08262cc414f845f07e6075c022816705ca0f8c0e7807f01ce022c028831702320ed214fc01507f6270c209843f053e0ea4151c10706cd0a7e00a8a1707060fec4e1841304c20a7c0cb802f01160a8c1bb83b487170ddc1c583b484c309845e3820088d7132c27184d30751039613181e701c90ec61d88a1680f701dc03d843888cf099c132839e88cb02ac4e1841686ab02d41d6841c863b0fe44e1841085af107c163c9c3080502d65db80c3080a) (q (ReplayFast.packedGroup 6 0x84007801f004b01dc1ed4021803e0d840108bf5076900861cc806106c2007c1cc80090726041c5ea840f06de108a00fc36105be00741da801f073200845db839504da0004174402183420d8402c8bb7072a06dc154401f803a0ed416f8361003e0ba4010800f176e0e542608a31004a0e0c1bf8329158d00960d089c3084603cc062402184ba0d8400a827d03860e8c1db80b4803f06841b08015067e0e4c05e8bb7072a130451889c3041a150c21180c9178200342e4401d834228b41c98361002a0de4157400989ea17b40028009096e12d425284b104e20adc17d80d9024a04a40ee802480130074310801f01d200c401a839118020084230852701ae002408182d106e60dec15b82b300aa0ae200fc6210062007c00e802d05e603b41228243048e2bb401080df026608c409281dc805b0074310802d0522149a016c6210062007c00e846908c211cc01680208063156c117838f0bf500b60ee826f02da122c1c885fb148e173459b401f8c420074296852908e2007c012846108d20074310805f01da156c1238368803f18840048330803b18842f684f5000a097c4af801d08c211cc286801f004a00dc08f848909e5007e00e86210bb2017a00ec5ed09ea0014310801d01da00cc105401d8c420074016852f003e076c0ec85ed09ea00141b9837b0206257c12f84cb0072159414d8ac5009e00c201cc467020617ec2fe838d048a090c5e180cd0212022c01c855f089500e654c80ab082e031c1e5403185be2e4c1ca401f8bda13d4002802d0c420074297803103ba007c0e085fd048a2f0a018c5ed09ea001431080d7006a173c1c68271046a1a54066402d8a1212dc25a8025800e021c020893a803b17b427a8005003a188414880ed048a090c2e78232803b0dec00e401f8aca093a00ec62100be0cc200dc015000d005e1bc84108017001c0058015086616fc02c84f5145a0012005c5bf000e005402c84f5000a002c2a88084801716fc003805909ea28740024007802e0fdc0058271000e0f4400d8167003a0f340cb803b01b6194c04e840300fe003c1ea89c308720ccc229841f06360edc0fd401d80160e941e38b490b022b7400e401b88aa005c1fb800b000e0f4400f801b001e009420f828f007900964e18c130805007e13683a48037006c06781e905ad006e1e883cf145a2874201854301f5005e00b800b00360e9416b83c715ba16045a4401b802e107c00581970116007c00d8454803f002c0cb85e7007603c44e1834d0805006e132815b0362270c08481850805005e0b8800b000e005c007801b1726125c00e8439079e065c045801f08aa077c44b8984803f0dbc1e68b3102fa05240f9820d0532024c01283770ae20cd415240178016001c1e8801b080600740f480168037002c138801b15ba1c5c2c08109003e027c1d2401f8016065c01d808b17ca1152005c00707a2116c22c8263003e002c27a80050bbe28b452a8a1d17422efc5128403083e150c246806f189600c41fb807b06ee08745e68361052e00b2018c00707a2116400584f5000a2efc0378ba1091a295420f8a2d080601a4018867b011611541ea8039057500b6016817500e609040f281eb068a02dc2c080430c920a4c17380bb0331002e00383d108b2003c028800707a2003c22c805d07ee125c1e78b9308720ee400f83cd04b6002c149858d03fe0d841bb841f075a06a42a18301042a084c24680e1031e05ec16a823f06c5002e007845900ba0fdc24b83cf172610e400f8263050a002c045832d08a90176007800707a2116402e825900da00bc1b7841f075a295406183cf06e20a341b083350a860d241908a311896055c4ed406d8b1a06a42a18b39042a03bc1ea4069832e007a02ec00707a21164028c4031386107c01c81ff007b0ddc1b040398b1a0d9a00fc007017d00761d2800707a20a8c16b4017945a0f3a003c00700ba00f400e81310286187c0dc8017178a1604627820e803b0f3400e83cf143a150c1bc808d04b231cc6348b21068e07c406a81e0803b044c0364007800e29a402883a4800f017401c83a5000e01840eb801e800f00e41d2805d04ce0f1c108840304e2270c20f8b490c162cc42c084cb046608d450c8445003e0944003801c80732f1c48c85a1032e01a422a8235011600e202ec05d001e0fdc24b83cf01122e4c30d843906720412044c3a500c32864007405d89ea0fdc01e8bc9079a09e40a1861f1232115430a845901fa16042ef83590806065c04580f705760f5201ec3a5007a0146028829301fe2b742c082a080a308b41b682d6807b0e9422c8373161a0a4a00fc26d08a90016028800f01fa007c01e8015000a017420289c3083a0edc156827d01d501765db80fc800b0054044809100ba021c020806102de2bf400280a681130224048c3e507620f72044c1dd0ca6005402e804100c20ec421883af03f2270c246841d0446031421d837f161501865db83f080bb10141d88406807b003c07e801f00a212d400a806100ba188417881af05e60b2c02f8243048e118c2ad803d0112045c10f802108c2149c18b832f05820ac415c8057014602940458a7503a600bc08484430b2604fc4f9822702ee079c2034089858211940ee82b102160bf44cc405d87720174329827d0111017600a80610122000451882c1130e2e14158812d08ca) (ReplayFast.packedGroup 6 0x840038059002200041d3801b001a04041bb811d07c2008c029400d800e004401083a700360fe451683a906de00bc02c83b70696150c006808907c100361bb81db006602a2000c00d000200840038bb700220dbc0e84001800e008400d805900220dbc017810700d20004016837700ee26dc1e2811d07a6017c00e80a48003000413683c4801b099c2f08021000e016427a8bb700ce003450e83c709a6004c5a4400d801a001a010c3790021006620383ed16460faa008c009000e007c02c827105f600d4314801113d60334017838d072e006427780370466082c11a8251149a008409281e1004d0086010860309160812010c0350bb6008201bc009000e007c01a85d300b10086003800f03560c7c19981df0082021c4a0401984e200440668009006a27ac01780070036007c02c82fb0c5200642c082a10639006601a802f041608d407a8b7b149a04a40138397071a078c34b804f03d900460048007003e01641b98009000e007c02c827105f600d4314802f006e00441a180cb0042006411a40218bca006c003804b012a00841d183b9016900de0048035005e001c00f80590c52006411a8a4d037e009a00ccbb70b02172c1508411075e0eb45188a1707390036022806a80130034003801b001200dc27a800507f2102400c8432806f13d400480050bda006c003800d0556270c21b841b00332edc04d40098012006c006801913860fe413680aa8033104413684168013006c006831d023a006c00384f5003200245db8355000212d401d89c300720fb401b8309169100ee2008bd5080d00e64e183df07da01dc04040378b02150c1808365021200dc5ea832b082a10041ef85c10406050201bc3eb07da1554203401984ce178402283b30be22edc1e380671692182c009c5310125003600d8007003e13d4002801317920ecc2f680b508ca2fd45df806f001a0232009c3b30bda011c2f8400d803612e427a800d000a17b41d9801305f201e401585f1008e187c1b9826b00a9004e27a800d000a17b40d381b9003612e401b82c115c2067c00c81ad0076106401c861f002500ee27a80050bda050c0418039808e043c4c7403789ea003400285ed003600f40a18047143900a61b9862c804f26e44b8835b0ba62712011c39d07c2038c1fc401f800e029c00681970116008c126801e8047008c00680a700fe017c02e8171013201ea011c0a7001a00ec0cb824d0116007e5db80a100ee01ea006c0a7000e007c0078027005200dc0118385099614041b8800c806f009c003801f003600dc1e681ee806f00dc003801b003e00a40cb808b014201dc20389c3015900de003801f005e00a419a8033009a277a014c329001d009e003801f001e0ca400f80a7000e08040138a31007200bc2a185ed001e006c10d803704ca00a201bc01f014e001c10080271462150c007801b078a119418c837700a100a604784d507ae012401b80a3047a0ff410c8206804f029c003801f001e006c10d8329004e099404780730142028c06182b509aa133428084ff07fe2a642af81b507d61174203842902c200a40c14027800e007c0078329004e112a00fc007003600ec00f805d062e010c02f89c300ae02b61bb83ec80af001c00d89b717ea11940f480568087101c055808f1902132c021817880bb001c00d805d080e02ac03b891080bb029c4e1802707d60fb451681e907e5009e00380770899007e01d80a7032e009c00880b700ba05ac00c802b035a16c409e827b003e0a5c1be405d80ba16c413d8091815a00ba02ec14b060602444dd89bd00ba26e205bc4b902d609cc05b81ad060602f41a0818b046502f65a08c1a816f16c409e827b052902b601989b8815305544dc40a780362f1c2d08197183608d404584cb0212157c1bc8464813f01442e3403b832e194c01d404d809a0b8a02ac9cd13a60154489409d88a60c6204dc3c704ce2d24305858f012710ac26b8a1d17422fd40b44053803a014c0a2407f86f6001c04c807b17aa0ddc20e407b80fe10ea03cc32f012601ec03c807f06f610ea03cc00700f2024e1978093065e05c404c807f08762efc004843c81332edc0034093810e24ec292895081232f142878c1a811b101c1f683ab07e5002e2f6801b001610b41d38a1d161a0d9c023408986ee014c2e4408586f20ac2041c535003615f203fc07d145a006c202407d87e216fc21e801b000e01fc007805906aa01f410d8329032e0a24045802f0146020c1e5809d07ba0ddc00e408384ca012203ec007001e16fc02c82790036101421881e704c6001c1aa825d0bca0dbc017858d007e02e40cb808b010601f40c8825707960564266818701ca178c03a8071061a113c2a985c88107065c1e68279076e17942df83a1004204bc30c83e905b901fe21e84f5000a01fc00d80070b7e07441b7835480ff006c20281e913861072039c38306fe0c42036c03313bd01ae224826d075101a604183fc80af0114224401d80ae007202fc3230039017615f801c80ab0af400e405388ae0072028c4510039013e2b2829c808718740c6403d83b6014a01cc373059d00de1898387061d00d60018006806324540188901126500ce153801c8063026c04c88fe805b0fac083839c80430e8403580cc803f0b4c027801d86c2007c010801d076a00b427a800503d22f54211402d86c2))) (q (ReplayFast.packedGroup 4 0xc27a8001000a0044009817100122edc5df8ba1143a01ec037848d0a860ddc5e6801d00be2b8405180f9011600ac01840138002002a008c00d000613d40008005001f0ecc50b814d080d003600183790011000e001800f001a00a4316802f00020054008840908660fec1d985f10be6124c2478a25177e01d4038837908020cdc2a480b1078606741af806306b90046001800d0c5a0054000808500060034014862d005e003c4e1806504c6079c2ef8a1d1742125c1d98a25177e019c120854b0aae123c05980af00e2004405d826904aa053c0b285950619004605985570a96079c13185df0482198c0698595061500360078003001a186c5db85ed002210ec012807c8023003c001800d0c3609e40008329002200bc53a836f01160284051807700ea01c415a80131386105420d843707da28c42a18189012e0c6404e80af01a1004e001861b0036003c20483fd080200ec1d68a310186150c0588319013a0bda008c00f0036000c006861b0002004421983fd0b1a027c00d83770b8a0a0c01d4011801a0d5c026800f06520ee40088377066a01b2008c01b001e000c006861b1386000420a841b086e163401f809f089a02e405d807700ea01c40cb822b0032022c321825d01460cec02d400d8036000c315806107f2270c00b4001803e) (q (ReplayFast.packedGroup 1 0x1ec1bb800b02d6004c09c814a8027000c27a8001000a0044006800f03b600241bb836f01210046006800309ea00441f383d3145a00040024011801a) (ReplayFast.packedGroup 0 0x38015001a000c27a8001000a003c0088bbf00de00f40048bf5176e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21864 : (runProg 6 (evenMask 217) (s21864,get4 s21864 0) p21864).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1.H1 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h28 h32 h39 h64 h76 h79 h80 h103 h108
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u78 := (R u14 Z671 14)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u72 := (R u80 (R u79 (R u76 Z808 76) 79) 80)
  have u96 := (R u80 (R u79 (R u76 Z809 76) 79) 80)
  have u112 := (R u80 (R u79 (R u76 Z810 76) 79) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u32 (R u29 (R u14 Z1503 14) 29) 32)
  have u160 := (R (R u32 (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) 32) u64 64)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u206 := (R u160 Z3614 160)
  have u208 := (R u160 Z3615 160)
  have u210 := (R u160 Z3616 160)
  have u212 := (R u160 Z3617 160)
  have u215 := (R u160 Z3619 160)
  have u216 := (R u215 Z3620 215)
  have u164 := (R Z3660 u216 216)
  have u166 := (R Z3679 u216 216)
  have u167 := (R Z3688 u216 216)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3832 u216 216)
  have u185 := (R Z3841 u216 216)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3864 u216 216)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3879 u216 216)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3886 u216 216)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u136 := (R Z3395 u211 211)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3510 u209 209)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have good : Claims4 f s21864 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5693 u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1317,Z7742,Z1317,Z1317⟩,(R u49 Z2524 49),Z3208⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R (R Z6251 u28 28) u75 75) u92 92),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,(R u49 (R u1 Z1679 1) 49),(R u49 Z2682 49),Z3774⟩,⟨⟨Z931,(R (R (R Z6737 u28 28) u68 68) u92 92),Z931,Z931⟩,(R u39 Z1983 39),(R (R (R Z2865 u24 24) u64 64) u184 184),(R Z4451 u112 112)⟩,⟨⟨Z1122,(R (R (R Z7501 u24 24) u28 28) u92 92),Z1122,Z1122⟩,(R u45 Z2298 45),Z2999,Z5342⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5808 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1376,Z2575,Z3301⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u136 136),(R Z6472 u24 24),(R (R (R Z377 u16 16) u24 24) u136 136),(R (R (R Z377 u16 16) u24 24) u136 136)⟩,Z1762,Z2759,(R Z3994 u72 72)⟩,⟨⟨Z969,(R Z6844 u68 68),Z969,Z969⟩,(R u39 Z2036 39),Z2884,Z4612⟩,⟨⟨Z1145,(R (R Z7579 u28 28) u92 92),Z1145,Z1145⟩,(R u109 (R Z2328 u77 77) 109),Z3032,Z5388⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5867 u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u157 157),(R u113 Z2615 113),Z3351⟩,⟨⟨(R (R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30) u142 142),(R (R (R Z6532 u28 28) u64 64) u92 92),(R (R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30) u142 142),(R (R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30) u142 142)⟩,Z1825,Z2780,Z4276⟩,⟨⟨(R (R (R Z1011 u24 24) u28 28) u148 148),(R Z6978 u24 24),(R (R (R Z1011 u24 24) u28 28) u148 148),(R (R (R Z1011 u24 24) u28 28) u148 148)⟩,(R u109 Z2128 109),Z2942,(R Z4697 u112 112)⟩,⟨⟨Z1181,(R (R (R Z7639 u24 24) u28 28) u92 92),Z1181,Z1181⟩,(R u45 Z2385 45),Z3054,Z5442⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6080,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1553,Z2659,Z3506⟩,⟨⟨Z883,Z6620,Z883,Z883⟩,Z1936,Z2820,(R Z4350 u112 112)⟩,⟨⟨(R u29 Z1056 29),(R (R (R Z7127 u28 28) u64 64) u92 92),(R u29 Z1056 29),(R u29 Z1056 29)⟩,(R (R Z2214 u44 44) u171 171),Z2978,(R (R Z4808 u72 72) u112 112)⟩,⟨⟨(R (R Z1252 u72 72) u96 96),(R (R Z7700 u28 28) u92 92),(R (R Z1252 u72 72) u96 96),(R (R Z1252 u72 72) u96 96)⟩,(R u113 Z2507 113),(R u45 (R u29 Z3121 29) 45),(R Z5577 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5701 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z1330 u28 28) u30 30) u154 154),(R Z7775 u64 64),(R (R (R Z1330 u28 28) u30 30) u154 154),(R (R (R Z1330 u28 28) u30 30) u154 154)⟩,(R u49 Z2528 49),(R (R Z3234 u64 64) u191 191)⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R (R Z6359 u28 28) u92 92),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,(R u113 (R u65 Z1705 65) 113),(R u113 Z2720 113),Z3810⟩,⟨⟨Z936,(R (R (R Z6807 u28 28) u68 68) u92 92),Z936,Z936⟩,(R u39 Z1996 39),Z2870,Z4486⟩,⟨⟨Z1132,(R (R Z7513 u28 28) u92 92),Z1132,Z1132⟩,(R u45 Z2306 45),Z3006,Z5373⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5843 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1383 u28 28) u155 155),(R u49 Z2579 49),(R (R Z3314 u96 96) u112 112)⟩,⟨⟨(R u1 Z408 1),(R Z6488 u24 24),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u39 Z1782 39),Z2764,(R Z4014 u72 72)⟩,⟨⟨Z980,(R (R Z6855 u64 64) u68 68),Z980,Z980⟩,(R u39 Z2040 39),Z2888,(R Z4655 u112 112)⟩,⟨⟨Z1160,(R (R Z7584 u28 28) u92 92),Z1160,Z1160⟩,(R u45 Z2334 45),Z3038,Z5401⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5992 u68 68),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u93 Z1488 93),Z2633,Z3412⟩,⟨⟨(R u80 (R u79 Z758 79) 80),Z6552,(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,Z1834,Z2785,Z4288⟩,⟨⟨Z1019,(R (R Z6984 u28 28) u92 92),Z1019,Z1019⟩,Z2156,Z2952,(R Z4701 u112 112)⟩,⟨⟨Z1195,(R Z7643 u24 24),Z1195,Z1195⟩,(R u109 Z2420 109),(R (R (R (R Z3078 u28 28) u44 44) u64 64) u188 188),(R Z5489 u112 112)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z6124 u24 24),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u29 Z1564 29),Z2665,Z3525⟩,⟨⟨Z904,Z6660,Z904,Z904⟩,(R Z1949 u166 166),(R Z2834 u103 103),Z4362⟩,⟨⟨(R u93 Z1076 93),(R (R Z7271 u64 64) u74 74),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R Z2241 u75 75),Z2985,(R (R Z4844 u72 72) u112 112)⟩,⟨⟨(R u29 Z1261 29),(R (R Z7707 u28 28) u92 92),(R u29 Z1261 29),(R u29 Z1261 29)⟩,(R u113 Z2511 113),(R u109 (R u93 Z3150 93) 109),(R Z5593 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5774 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1355 u92 92),(R Z7817 u64 64),(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u113 Z2552 113),Z3255⟩,⟨⟨(R u79 Z340 79),Z6428,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1737,Z2742,Z3823⟩,⟨⟨Z953,(R (R Z6823 u24 24) u68 68),Z953,Z953⟩,(R (R u39 Z2001 39) u167 167),Z2875,(R Z4571 u112 112)⟩,⟨⟨Z1136,(R (R Z7520 u28 28) u92 92),Z1136,Z1136⟩,(R u109 Z2315 109),Z3015,Z5379⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5853 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1408 u92 92),(R u49 Z2591 49),Z3318⟩,⟨⟨(R u14 Z466 14),(R (R Z6504 u28 28) u92 92),(R u14 Z466 14),(R u14 Z466 14)⟩,(R Z1814 u103 103),Z2771,(R (R Z4030 u72 72) u112 112)⟩,⟨⟨Z986,(R (R Z6873 u64 64) u68 68),Z986,Z986⟩,(R (R (R Z2078 u72 72) u103 103) u112 112),(R u49 Z2895 49),(R Z4674 u112 112)⟩,⟨⟨(R (R Z1169 u24 24) u151 151),(R Z7611 u64 64),(R (R Z1169 u24 24) u151 151),(R (R Z1169 u24 24) u151 151)⟩,(R u45 (R u14 Z2338 14) 45),Z3044,(R Z5410 u112 112)⟩⟩,⟨⟨⟨Z147,(R Z6012 u68 68),Z147,Z147⟩,(R u93 Z1493 93),Z2645,Z3488⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6568 u64 64),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u108 Z1855 108),(R u39 Z2795 39),(R Z4296 u112 112)⟩,⟨⟨(R Z1038 u68 68),(R (R (R Z6991 u28 28) u64 64) u92 92),(R Z1038 u68 68),(R Z1038 u68 68)⟩,(R u108 Z2176 108),Z2959,(R Z4705 u112 112)⟩,⟨⟨Z1199,(R Z7658 u24 24),Z1199,Z1199⟩,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3083,(R Z5501 u112 112)⟩⟩,⟨⟨⟨(R u14 Z249 14),(R (R (R Z6192 u28 28) u74 74) u92 92),(R u14 Z249 14),(R u14 Z249 14)⟩,(R u93 (R u79 Z1591 79) 93),Z2671,Z3641⟩,⟨⟨Z921,Z6676,Z921,Z921⟩,Z1965,(R Z2838 u103 103),(R Z4402 u112 112)⟩,⟨⟨Z1095,(R (R (R (R Z7332 u24 24) u28 28) u75 75) u92 92),Z1095,Z1095⟩,(R u108 (R u76 Z2277 76) 108),Z2989,(R (R Z4889 u72 72) u112 112)⟩,⟨⟨(R u93 Z1286 93),(R (R Z7724 u28 28) u92 92),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u113 Z2515 113),(R (R (R Z3181 u30 30) u64 64) u190 190),(R Z5638 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5782 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1359 u74 74) u92 92),(R u113 Z2556 113),Z3263⟩,⟨⟨Z357,(R (R (R Z6452 u24 24) u28 28) u92 92),Z357,Z357⟩,Z1756,Z2754,Z3868⟩,⟨⟨Z959,(R (R (R (R Z6838 u28 28) u64 64) u68 68) u92 92),Z959,Z959⟩,(R u39 Z2032 39),Z2880,(R Z4602 u112 112)⟩,⟨⟨Z1141,(R (R (R Z7567 u24 24) u28 28) u92 92),Z1141,Z1141⟩,(R u109 Z2320 109),Z3026,Z5384⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5863 u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1412 u75 75),(R u113 Z2605 113),Z3323⟩,⟨⟨Z528,(R (R Z6524 u28 28) u92 92),Z528,Z528⟩,Z1819,Z2776,(R Z4038 u72 72)⟩,⟨⟨Z993,(R Z6959 u24 24),Z993,Z993⟩,(R u109 Z2110 109),(R u113 Z2928 113),(R Z4693 u112 112)⟩,⟨⟨Z1175,(R (R (R Z7634 u24 24) u28 28) u92 92),Z1175,Z1175⟩,(R u109 Z2363 109),Z3049,Z5414⟩⟩,⟨⟨⟨Z164,(R Z6056 u24 24),Z164,Z164⟩,(R u93 Z1531 93),Z2649,Z3498⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6600 u64 64),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u109 Z1905 109),(R u39 Z2807 39),Z4306⟩,⟨⟨Z1042,(R (R Z7118 u28 28) u92 92),Z1042,Z1042⟩,Z2204,Z2965,Z4714⟩,⟨⟨Z1234,(R (R Z7687 u24 24) u64 64),Z1234,Z1234⟩,(R u49 Z2491 49),(R u108 Z3092 108),(R Z5546 u112 112)⟩⟩,⟨⟨⟨(R u14 Z262 14),(R Z6220 u74 74),(R u14 Z262 14),(R u14 Z262 14)⟩,(R u93 (R u79 Z1595 79) 93),Z2675,Z3765⟩,⟨⟨Z926,Z6696,Z926,Z926⟩,Z1973,Z2843,Z4442⟩,⟨⟨(R (R (R Z1116 u24 24) u30 30) u150 150),(R (R Z7376 u64 64) u75 75),(R (R (R Z1116 u24 24) u30 30) u150 150),(R (R (R Z1116 u24 24) u30 30) u150 150)⟩,(R u108 (R u76 Z2284 76) 108),Z2993,(R (R Z4897 u72 72) u112 112)⟩,⟨⟨(R u93 Z1299 93),(R (R (R Z7732 u28 28) u64 64) u92 92),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u113 Z2519 113),Z3199,(R Z5646 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5698 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1327,(R Z7747 u64 64),Z1327,Z1327⟩,(R u49 Z2525 49),Z3209⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R (R Z6252 u28 28) u75 75) u92 92),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,(R u113 (R u65 Z1695 65) 113),(R u49 Z2688 49),Z3793⟩,⟨⟨Z932,(R (R Z6794 u24 24) u68 68),Z932,Z932⟩,(R u39 Z1984 39),(R (R (R Z2866 u24 24) u64 64) u184 184),(R Z4452 u112 112)⟩,⟨⟨Z1124,(R Z7506 u24 24),Z1124,Z1124⟩,(R u45 Z2299 45),Z3000,Z5343⟩⟩,⟨⟨⟨Z35,(R Z5809 u112 112),Z35,Z35⟩,Z1380,(R u49 Z2576 49),(R Z3311 u112 112)⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u136 136),(R Z6476 u24 24),(R (R (R Z378 u16 16) u24 24) u136 136),(R (R (R Z378 u16 16) u24 24) u136 136)⟩,Z1763,Z2760,(R Z3998 u72 72)⟩,⟨⟨Z970,(R (R Z6847 u64 64) u68 68),Z970,Z970⟩,(R u39 Z2037 39),Z2885,Z4618⟩,⟨⟨Z1146,(R (R Z7580 u28 28) u92 92),Z1146,Z1146⟩,Z2329,Z3034,Z5389⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5868 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u93 Z1484 93),(R u113 Z2616 113),Z3352⟩,⟨⟨(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u142 142),Z6536,(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u142 142),(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u142 142)⟩,Z1828,Z2781,Z4277⟩,⟨⟨(R (R (R Z1014 u24 24) u28 28) u148 148),(R (R Z6981 u24 24) u64 64),(R (R (R Z1014 u24 24) u28 28) u148 148),(R (R (R Z1014 u24 24) u28 28) u148 148)⟩,Z2133,Z2946,(R Z4698 u112 112)⟩,⟨⟨Z1184,(R (R (R Z7640 u24 24) u28 28) u92 92),Z1184,Z1184⟩,(R u45 (R u39 Z2393 39) 45),(R (R (R Z3074 u28 28) u64 64) u188 188),(R Z5449 u112 112)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6084,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u32 (R u29 Z1554 29) 32),Z2660,Z3517⟩,⟨⟨Z894,Z6624,Z894,Z894⟩,Z1937,Z2822,(R Z4351 u112 112)⟩,⟨⟨(R u29 Z1057 29),(R (R (R Z7216 u28 28) u74 74) u92 92),(R u29 Z1057 29),(R u29 Z1057 29)⟩,(R u108 Z2218 108),Z2979,(R (R Z4821 u72 72) u112 112)⟩,⟨⟨(R (R Z1253 u72 72) u96 96),(R (R Z7703 u28 28) u92 92),(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,(R u113 Z2508 113),(R u45 (R u29 Z3124 29) 45),(R Z5578 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5756 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1333 u28 28) u30 30) u154 154),(R Z7786 u64 64),(R (R (R Z1333 u28 28) u30 30) u154 154),(R (R (R Z1333 u28 28) u30 30) u154 154)⟩,(R u49 Z2529 49),(R (R Z3235 u64 64) u191 191)⟩,⟨⟨Z300,(R Z6404 u24 24),Z300,Z300⟩,Z1723,Z2731,Z3813⟩,⟨⟨Z941,(R (R Z6817 u64 64) u68 68),Z941,Z941⟩,(R (R u39 Z1998 39) u167 167),Z2871,(R Z4494 u112 112)⟩,⟨⟨Z1133,(R (R Z7514 u28 28) u92 92),Z1133,Z1133⟩,(R (R u45 (R Z2312 u13 13) 45) u173 173),Z3008,Z5375⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5844 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1401,(R u49 Z2586 49),(R (R Z3315 u96 96) u112 112)⟩,⟨⟨(R u65 Z452 65),(R (R Z6492 u24 24) u64 64),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u39 Z1783 39),Z2768,(R Z4022 u72 72)⟩,⟨⟨Z983,(R Z6857 u68 68),Z983,Z983⟩,Z2049,Z2889,(R Z4656 u112 112)⟩,⟨⟨Z1161,(R (R Z7585 u28 28) u92 92),Z1161,Z1161⟩,(R u45 Z2335 45),Z3041,(R Z5403 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5996 u68 68),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u93 Z1489 93),Z2634,Z3417⟩,⟨⟨(R u80 (R u79 Z759 79) 80),Z6556,(R u80 (R u79 Z759 79) 80),(R u80 (R u79 Z759 79) 80)⟩,Z1837,Z2787,(R Z4293 u112 112)⟩,⟨⟨Z1028,(R (R Z6986 u28 28) u92 92),Z1028,Z1028⟩,(R (R Z2157 u44 44) u170 170),Z2953,(R Z4702 u112 112)⟩,⟨⟨Z1196,(R Z7644 u24 24),Z1196,Z1196⟩,(R u109 (R u79 Z2421 79) 109),Z3079,(R Z5494 u112 112)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6148,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u29 Z1566 29),Z2666,Z3613⟩,⟨⟨Z906,Z6664,Z906,Z906⟩,Z1954,Z2835,Z4366⟩,⟨⟨(R u93 Z1077 93),(R (R (R Z7309 u28 28) u75 75) u92 92),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u108 Z2270 108),Z2986,(R (R Z4863 u72 72) u112 112)⟩,⟨⟨(R u29 Z1266 29),(R (R Z7708 u28 28) u92 92),(R u29 Z1266 29),(R u29 Z1266 29)⟩,(R u113 Z2512 113),(R u109 (R u93 Z3151 93) 109),(R Z5612 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5779 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1356 u74 74) u92 92),(R u113 Z2553 113),Z3259⟩,⟨⟨(R u79 Z343 79),Z6432,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1749,Z2745,Z3850⟩,⟨⟨Z954,(R (R (R Z6828 u24 24) u64 64) u68 68),Z954,Z954⟩,(R (R u39 Z2002 39) u167 167),Z2876,(R Z4572 u112 112)⟩,⟨⟨Z1138,(R (R (R Z7521 u28 28) u64 64) u92 92),Z1138,Z1138⟩,(R u109 Z2316 109),Z3018,Z5380⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5854 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1409 u75 75) u92 92),(R u113 Z2602 113),Z3319⟩,⟨⟨(R u14 Z476 14),(R (R Z6512 u28 28) u92 92),(R u14 Z476 14),(R u14 Z476 14)⟩,Z1815,Z2773,(R (R Z4031 u72 72) u112 112)⟩,⟨⟨Z988,(R (R Z6890 u28 28) u92 92),Z988,Z988⟩,(R (R (R Z2080 u72 72) u103 103) u112 112),(R Z2916 u185 185),(R Z4675 u112 112)⟩,⟨⟨(R (R Z1170 u24 24) u151 151),Z7620,(R (R Z1170 u24 24) u151 151),(R (R Z1170 u24 24) u151 151)⟩,(R u45 (R u14 Z2339 14) 45),Z3046,(R Z5411 u112 112)⟩⟩,⟨⟨⟨Z148,(R (R Z6028 u64 64) u68 68),Z148,Z148⟩,(R u93 Z1495 93),Z2646,Z3493⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6572,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R Z1867 u68 68),Z2796,Z4297⟩,⟨⟨(R (R Z1039 u68 68) u92 92),(R Z7015 u64 64),(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,Z2179,Z2961,(R Z4706 u112 112)⟩,⟨⟨Z1200,(R (R Z7659 u24 24) u64 64),Z1200,Z1200⟩,(R (R (R Z2459 u16 16) u64 64) u176 176),(R u108 Z3084 108),(R Z5502 u112 112)⟩⟩,⟨⟨⟨(R u14 Z255 14),(R Z6204 u74 74),(R u14 Z255 14),(R u14 Z255 14)⟩,(R u93 Z1592 93),Z2672,Z3642⟩,⟨⟨Z922,Z6680,Z922,Z922⟩,Z1969,(R Z2839 u103 103),(R Z4403 u112 112)⟩,⟨⟨Z1102,(R (R (R Z7342 u24 24) u64 64) u75 75),Z1102,Z1102⟩,(R u108 (R u76 Z2278 76) 108),Z2990,(R (R Z4894 u72 72) u112 112)⟩,⟨⟨(R u93 Z1287 93),(R (R Z7725 u28 28) u92 92),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u113 Z2516 113),(R (R (R Z3182 u30 30) u64 64) u190 190),(R Z5643 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5797 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1360,(R u113 Z2557 113),Z3291⟩,⟨⟨Z360,(R Z6456 u24 24),Z360,Z360⟩,Z1759,Z2755,Z3947⟩,⟨⟨Z960,(R Z6839 u68 68),Z960,Z960⟩,(R u39 Z2033 39),Z2881,(R Z4603 u112 112)⟩,⟨⟨Z1142,(R Z7572 u24 24),Z1142,Z1142⟩,(R u109 Z2322 109),Z3029,(R Z5385 u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5864 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u29 Z1473 29),(R u113 Z2612 113),Z3325⟩,⟨⟨Z532,(R (R Z6527 u28 28) u92 92),Z532,Z532⟩,Z1821,Z2777,(R Z4042 u72 72)⟩,⟨⟨Z999,(R (R (R Z6971 u24 24) u28 28) u92 92),Z999,Z999⟩,(R u109 Z2115 109),(R u113 Z2933 113),(R Z4694 u112 112)⟩,⟨⟨Z1177,(R (R (R Z7635 u24 24) u28 28) u92 92),Z1177,Z1177⟩,Z2382,Z3050,Z5417⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z6060 u28 28) u92 92),(R Z165 u12 12),(R Z165 u12 12)⟩,(R u93 Z1533 93),Z2650,Z3500⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6608,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u109 Z1906 109),Z2815,Z4334⟩,⟨⟨(R u29 Z1044 29),(R (R Z7120 u28 28) u92 92),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2209,Z2973,Z4722⟩,⟨⟨Z1240,(R (R Z7689 u28 28) u92 92),Z1240,Z1240⟩,(R u49 Z2497 49),(R u108 Z3095 108),(R Z5554 u112 112)⟩⟩,⟨⟨⟨(R u14 Z267 14),(R Z6224 u74 74),(R u14 Z267 14),(R u14 Z267 14)⟩,(R u49 (R u1 Z1669 1) 49),Z2676,Z3767⟩,⟨⟨Z927,(R Z6712 u64 64),Z927,Z927⟩,Z1974,Z2846,Z4446⟩,⟨⟨(R (R (R Z1117 u24 24) u30 30) u150 150),(R Z7489 u24 24),(R (R (R Z1117 u24 24) u30 30) u150 150),(R (R (R Z1117 u24 24) u30 30) u150 150)⟩,(R u108 (R u76 Z2288 76) 108),Z2994,Z5317⟩,⟨⟨Z1304,Z7733,Z1304,Z1304⟩,(R u113 Z2521 113),Z3205,(R Z5667 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5699 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z1328 u28 28) u30 30) u154 154),(R Z7758 u64 64),(R (R (R Z1328 u28 28) u30 30) u154 154),(R (R (R Z1328 u28 28) u30 30) u154 154)⟩,(R u49 Z2526 49),Z3211⟩,⟨⟨(R Z296 u72 72),(R Z6276 u75 75),(R Z296 u72 72),(R Z296 u72 72)⟩,(R u113 (R u65 Z1701 65) 113),(R u113 Z2708 113),Z3794⟩,⟨⟨Z933,(R (R Z6805 u64 64) u68 68),Z933,Z933⟩,(R u39 Z1987 39),Z2867,Z4458⟩,⟨⟨Z1125,(R (R Z7511 u24 24) u64 64),Z1125,Z1125⟩,(R u45 Z2300 45),Z3003,(R Z5347 u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5810 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z1381 u28 28) u155 155),(R u49 Z2577 49),(R Z3312 u96 96)⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u136 136),(R Z6480 u24 24),(R (R (R Z379 u16 16) u24 24) u136 136),(R (R (R Z379 u16 16) u24 24) u136 136)⟩,Z1765,Z2762,(R Z4002 u72 72)⟩,⟨⟨Z971,(R Z6848 u68 68),Z971,Z971⟩,(R u39 Z2038 39),Z2886,(R Z4653 u112 112)⟩,⟨⟨Z1147,(R (R Z7582 u28 28) u92 92),Z1147,Z1147⟩,(R u45 Z2332 45),Z3035,(R Z5398 u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5984 u24 24) u68 68),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u93 Z1485 93),(R u113 Z2617 113),Z3357⟩,⟨⟨(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u142 142),Z6540,(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u142 142),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u142 142)⟩,Z1830,Z2782,Z4280⟩,⟨⟨(R (R (R Z1015 u24 24) u28 28) u148 148),(R (R Z6982 u28 28) u92 92),(R (R (R Z1015 u24 24) u28 28) u148 148),(R (R (R Z1015 u24 24) u28 28) u148 148)⟩,Z2136,Z2947,(R Z4699 u112 112)⟩,⟨⟨Z1186,(R (R (R Z7641 u24 24) u28 28) u92 92),Z1186,Z1186⟩,(R u45 Z2394 45),(R (R (R (R Z3075 u28 28) u44 44) u64 64) u188 188),(R Z5468 u112 112)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z6092,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u32 (R u29 Z1555 29) 32),Z2662,Z3521⟩,⟨⟨Z900,(R Z6628 u64 64),Z900,Z900⟩,Z1940,Z2828,(R Z4352 u112 112)⟩,⟨⟨Z1065,(R (R (R Z7237 u24 24) u64 64) u74 74),Z1065,Z1065⟩,(R u108 Z2221 108),Z2983,(R (R Z4833 u72 72) u112 112)⟩,⟨⟨Z1254,(R (R (R Z7704 u28 28) u64 64) u92 92),Z1254,Z1254⟩,(R u113 Z2509 113),(R u109 (R u93 Z3141 93) 109),(R Z5579 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5757,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1342,(R Z7807 u64 64),Z1342,Z1342⟩,(R u49 Z2530 49),Z3242⟩,⟨⟨Z306,(R (R Z6408 u28 28) u92 92),Z306,Z306⟩,Z1735,Z2734,Z3814⟩,⟨⟨Z944,(R (R (R (R Z6818 u24 24) u28 28) u68 68) u92 92),Z944,Z944⟩,(R (R u39 Z1999 39) u167 167),Z2873,(R Z4496 u112 112)⟩,⟨⟨Z1134,(R (R Z7517 u28 28) u92 92),Z1134,Z1134⟩,(R u109 Z2313 109),Z3009,(R Z5377 u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5845 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1404,(R u49 Z2588 49),(R (R Z3316 u96 96) u112 112)⟩,⟨⟨(R (R (R Z455 u74 74) u75 75) u77 77),(R (R Z6496 u28 28) u92 92),(R (R (R Z455 u74 74) u75 75) u77 77),(R (R (R Z455 u74 74) u75 75) u77 77)⟩,Z1789,Z2769,(R Z4026 u72 72)⟩,⟨⟨Z984,(R (R Z6862 u64 64) u68 68),Z984,Z984⟩,Z2050,Z2890,Z4662⟩,⟨⟨Z1164,(R (R Z7586 u28 28) u92 92),Z1164,Z1164⟩,(R u45 (R u14 Z2336 14) 45),Z3042,(R Z5408 u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6000 u68 68),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u93 Z1490 93),Z2635,Z3422⟩,⟨⟨(R u79 (R (R Z776 u75 75) u77 77) 79),Z6560,(R u79 (R (R Z776 u75 75) u77 77) 79),(R u79 (R (R Z776 u75 75) u77 77) 79)⟩,(R (R Z1839 u44 44) u164 164),Z2791,(R Z4294 u112 112)⟩,⟨⟨(R (R Z1036 u68 68) u92 92),(R (R Z6987 u28 28) u92 92),(R (R Z1036 u68 68) u92 92),(R (R Z1036 u68 68) u92 92)⟩,(R Z2161 u170 170),Z2957,(R Z4703 u112 112)⟩,⟨⟨Z1197,(R (R Z7651 u24 24) u64 64),Z1197,Z1197⟩,(R u109 (R u79 Z2424 79) 109),Z3080,(R Z5499 u112 112)⟩⟩,⟨⟨⟨(R Z244 u77 77),Z6152,(R Z244 u77 77),(R Z244 u77 77)⟩,(R u29 Z1568 29),Z2667,Z3632⟩,⟨⟨Z907,Z6668,Z907,Z907⟩,Z1962,(R Z2836 u103 103),Z4386⟩,⟨⟨(R u93 Z1083 93),(R (R (R Z7321 u28 28) u75 75) u92 92),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u108 Z2271 108),Z2987,(R (R Z4871 u72 72) u112 112)⟩,⟨⟨(R u29 Z1267 29),(R (R (R Z7711 u28 28) u64 64) u92 92),(R u29 Z1267 29),(R u29 Z1267 29)⟩,(R u113 Z2513 113),Z3158,(R Z5620 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5780 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1357 u74 74) u92 92),(R u113 Z2554 113),Z3260⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z6448 u64 64),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,Z1750,Z2748,Z3854⟩,⟨⟨Z956,(R (R (R Z6831 u28 28) u68 68) u92 92),Z956,Z956⟩,(R (R u39 Z2003 39) u167 167),Z2877,Z4596⟩,⟨⟨Z1139,Z7554,Z1139,Z1139⟩,(R u109 Z2318 109),Z3019,Z5381⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5855 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1410 u75 75) u92 92),(R u113 Z2603 113),Z3320⟩,⟨⟨(R u14 Z478 14),(R (R Z6516 u28 28) u92 92),(R u14 Z478 14),(R u14 Z478 14)⟩,(R Z1817 u103 103),Z2774,(R (R Z4032 u72 72) u112 112)⟩,⟨⟨Z989,(R Z6947 u24 24),Z989,Z989⟩,(R (R (R Z2081 u72 72) u103 103) u112 112),(R u113 Z2921 113),(R Z4676 u112 112)⟩,⟨⟨(R (R Z1172 u24 24) u151 151),(R Z7622 u64 64),(R (R Z1172 u24 24) u151 151),(R (R Z1172 u24 24) u151 151)⟩,(R u109 Z2360 109),Z3047,Z5412⟩⟩,⟨⟨⟨Z154,(R Z6036 u74 74),Z154,Z154⟩,(R u93 Z1497 93),Z2647,Z3495⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6580,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1871,(R u39 Z2797 39),Z4300⟩,⟨⟨(R (R Z1040 u68 68) u92 92),(R (R Z7096 u28 28) u92 92),(R (R Z1040 u68 68) u92 92),(R (R Z1040 u68 68) u92 92)⟩,(R Z2187 u74 74),Z2962,(R Z4707 u112 112)⟩,⟨⟨Z1228,(R Z7663 u24 24),Z1228,Z1228⟩,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3089,(R Z5516 u112 112)⟩⟩,⟨⟨⟨(R u14 Z258 14),(R Z6212 u74 74),(R u14 Z258 14),(R u14 Z258 14)⟩,(R u93 (R u79 Z1593 79) 93),Z2673,Z3649⟩,⟨⟨Z923,(R Z6688 u64 64),Z923,Z923⟩,Z1971,Z2840,(R Z4404 u112 112)⟩,⟨⟨Z1105,(R (R (R Z7344 u28 28) u75 75) u92 92),Z1105,Z1105⟩,(R u108 Z2282 108),Z2991,(R (R Z4895 u72 72) u112 112)⟩,⟨⟨(R u93 Z1292 93),(R (R (R Z7729 u28 28) u64 64) u92 92),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u113 Z2517 113),Z3195,(R Z5644 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5802 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1374,(R u113 Z2558 113),Z3292⟩,⟨⟨Z366,(R Z6460 u24 24),Z366,Z366⟩,Z1760,Z2757,(R Z3986 u72 72)⟩,⟨⟨Z967,(R Z6840 u68 68),Z967,Z967⟩,(R u39 Z2034 39),Z2882,(R Z4604 u112 112)⟩,⟨⟨Z1143,(R (R Z7577 u24 24) u64 64),Z1143,Z1143⟩,(R u109 Z2323 109),Z3030,Z5386⟩⟩,⟨⟨⟨Z88,(R Z5865 u112 112),Z88,Z88⟩,(R u29 Z1477 29),(R u113 Z2613 113),Z3327⟩,⟨⟨(R (R Z533 u12 12) u15 15),(R (R Z6528 u28 28) u92 92),(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,Z1822,Z2778,(R Z4046 u72 72)⟩,⟨⟨Z1005,(R Z6974 u24 24),Z1005,Z1005⟩,(R u109 Z2116 109),(R u113 Z2934 113),(R Z4695 u112 112)⟩,⟨⟨Z1179,(R (R (R Z7637 u24 24) u28 28) u92 92),Z1179,Z1179⟩,(R u45 Z2383 45),Z3051,(R Z5426 u112 112)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z6064,(R Z166 u12 12),(R Z166 u12 12)⟩,(R u93 Z1535 93),Z2651,Z3503⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6612,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R Z1920 u103 103),Z2817,Z4342⟩,⟨⟨(R u29 Z1050 29),(R (R Z7124 u28 28) u92 92),(R u29 Z1050 29),(R u29 Z1050 29)⟩,(R (R Z2210 u44 44) u171 171),Z2975,Z4730⟩,⟨⟨(R (R Z1248 u72 72) u96 96),(R (R (R Z7696 u28 28) u64 64) u92 92),(R (R Z1248 u72 72) u96 96),(R (R Z1248 u72 72) u96 96)⟩,(R u49 Z2505 49),(R Z3100 u92 92),(R Z5567 u112 112)⟩⟩,⟨⟨⟨Z283,(R Z6228 u74 74),Z283,Z283⟩,(R u49 (R u1 Z1675 1) 49),Z2679,Z3769⟩,⟨⟨Z929,(R (R Z6719 u24 24) u68 68),Z929,Z929⟩,Z1975,Z2852,(R Z4449 u112 112)⟩,⟨⟨(R (R (R Z1119 u24 24) u30 30) u150 150),(R (R Z7490 u28 28) u92 92),(R (R (R Z1119 u24 24) u30 30) u150 150),(R (R (R Z1119 u24 24) u30 30) u150 150)⟩,(R (R u108 Z2289 108) u112 112),Z2996,(R Z5322 u112 112)⟩,⟨⟨Z1307,Z7735,Z1307,Z1307⟩,Z2522,Z3206,(R Z5675 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5700 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z1329 u28 28) u30 30) u154 154),Z7770,(R (R (R Z1329 u28 28) u30 30) u154 154),(R (R (R Z1329 u28 28) u30 30) u154 154)⟩,(R u49 Z2527 49),(R (R Z3233 u64 64) u191 191)⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R (R Z6292 u64 64) u75 75),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,(R u113 (R u65 Z1704 65) 113),(R u113 Z2719 113),Z3799⟩,⟨⟨Z934,(R (R Z6806 u24 24) u68 68),Z934,Z934⟩,(R u39 Z1989 39),Z2868,Z4462⟩,⟨⟨Z1131,(R (R Z7512 u28 28) u92 92),Z1131,Z1131⟩,(R u45 Z2303 45),Z3005,(R Z5358 u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5838 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1382 u28 28) u155 155),(R u49 Z2578 49),(R (R Z3313 u96 96) u112 112)⟩,⟨⟨Z406,(R Z6484 u24 24),Z406,Z406⟩,(R u39 Z1770 39),Z2763,(R Z4010 u72 72)⟩,⟨⟨Z979,(R Z6850 u68 68),Z979,Z979⟩,(R u39 Z2039 39),Z2887,(R Z4654 u112 112)⟩,⟨⟨Z1148,(R (R Z7583 u28 28) u92 92),Z1148,Z1148⟩,(R u45 (R u14 Z2333 14) 45),Z3037,Z5399⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z5988 u28 28) u68 68) u92 92),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u93 Z1486 93),Z2628,Z3359⟩,⟨⟨(R (R (R u14 (R Z696 u13 13) 14) u30 30) u142 142),Z6548,(R (R (R u14 (R Z696 u13 13) 14) u30 30) u142 142),(R (R (R u14 (R Z696 u13 13) 14) u30 30) u142 142)⟩,Z1831,Z2783,Z4286⟩,⟨⟨Z1016,(R (R Z6983 u28 28) u92 92),Z1016,Z1016⟩,Z2155,Z2950,(R Z4700 u112 112)⟩,⟨⟨Z1193,(R (R (R (R Z7642 u24 24) u28 28) u64 64) u92 92),Z1193,Z1193⟩,(R u45 (R u39 Z2396 39) 45),(R (R (R (R Z3077 u28 28) u44 44) u64 64) u188 188),(R Z5476 u112 112)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z6100 u64 64),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u32 (R u29 Z1557 29) 32),Z2663,Z3524⟩,⟨⟨Z901,Z6656,Z901,Z901⟩,Z1943,Z2831,Z4354⟩,⟨⟨(R u93 Z1070 93),(R (R (R Z7245 u28 28) u74 74) u92 92),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u108 Z2223 108),Z2984,(R Z4837 u72 72)⟩,⟨⟨(R u29 Z1255 29),(R (R Z7706 u28 28) u92 92),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u113 Z2510 113),(R u109 (R u93 Z3147 93) 109),(R Z5580 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5769 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1354 u74 74) u92 92),(R Z7816 u64 64),(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,(R u113 Z2550 113),Z3254⟩,⟨⟨(R u39 Z310 39),Z6412,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1736,Z2736,Z3817⟩,⟨⟨Z945,(R (R Z6820 u24 24) u68 68),Z945,Z945⟩,(R (R u39 Z2000 39) u167 167),Z2874,(R Z4570 u112 112)⟩,⟨⟨Z1135,(R (R Z7519 u28 28) u92 92),Z1135,Z1135⟩,(R u109 Z2314 109),Z3012,Z5378⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5846 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z1407 u75 75) u92 92),(R u49 Z2589 49),Z3317⟩,⟨⟨(R u14 Z465 14),(R (R Z6500 u28 28) u92 92),(R u14 Z465 14),(R u14 Z465 14)⟩,(R Z1812 u103 103),Z2770,(R (R Z4029 u72 72) u112 112)⟩,⟨⟨Z985,(R Z6871 u68 68),Z985,Z985⟩,Z2068,Z2892,Z4666⟩,⟨⟨Z1167,(R (R (R Z7587 u28 28) u64 64) u92 92),Z1167,Z1167⟩,(R u45 Z2337 45),Z3043,(R Z5409 u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6008 u68 68),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u93 Z1492 93),Z2639,Z3427⟩,⟨⟨Z830,Z6564,Z830,Z830⟩,(R u108 Z1849 108),Z2794,(R Z4295 u112 112)⟩,⟨⟨(R Z1037 u92 92),(R (R Z6989 u28 28) u92 92),(R Z1037 u92 92),(R Z1037 u92 92)⟩,Z2170,Z2958,(R Z4704 u112 112)⟩,⟨⟨Z1198,(R Z7652 u24 24),Z1198,Z1198⟩,(R (R (R Z2456 u44 44) u64 64) u176 176),(R u108 Z3081 108),(R Z5500 u112 112)⟩⟩,⟨⟨⟨Z247,(R (R Z6188 u24 24) u74 74),Z247,Z247⟩,(R u93 Z1590 93),Z2669,Z3633⟩,⟨⟨Z920,(R Z6672 u64 64),Z920,Z920⟩,Z1963,(R Z2837 u103 103),Z4394⟩,⟨⟨Z1091,(R Z7324 u75 75),Z1091,Z1091⟩,(R u108 (R u76 Z2272 76) 108),Z2988,(R (R Z4884 u72 72) u112 112)⟩,⟨⟨(R u93 Z1281 93),(R (R (R Z7722 u28 28) u64 64) u92 92),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u113 Z2514 113),(R (R (R Z3180 u30 30) u64 64) u190 190),(R Z5633 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5781 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1358 u74 74),(R u113 Z2555 113),Z3261⟩,⟨⟨Z354,(R (R (R Z6451 u24 24) u28 28) u92 92),Z354,Z354⟩,Z1755,Z2749,Z3866⟩,⟨⟨Z957,(R (R (R Z6837 u28 28) u68 68) u92 92),Z957,Z957⟩,Z2030,Z2878,(R Z4601 u112 112)⟩,⟨⟨Z1140,(R Z7556 u64 64),Z1140,Z1140⟩,(R u109 Z2319 109),Z3021,Z5383⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5856 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1411 u75 75) u92 92),(R u113 Z2604 113),Z3321⟩,⟨⟨(R Z483 u12 12),(R (R Z6520 u28 28) u92 92),(R Z483 u12 12),(R Z483 u12 12)⟩,Z1818,Z2775,(R Z4034 u72 72)⟩,⟨⟨Z992,(R (R Z6948 u28 28) u92 92),Z992,Z992⟩,(R u45 Z2084 45),(R u113 Z2927 113),Z4686⟩,⟨⟨(R (R Z1173 u24 24) u151 151),(R (R (R Z7633 u24 24) u28 28) u92 92),(R (R Z1173 u24 24) u151 151),(R (R Z1173 u24 24) u151 151)⟩,(R u109 Z2361 109),Z3048,Z5413⟩⟩,⟨⟨⟨Z160,(R Z6055 u24 24),Z160,Z160⟩,(R u93 (R Z1499 u77 77) 93),Z2648,Z3496⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6584,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u45 (R u39 Z1873 39) 45),(R u39 Z2801 39),Z4304⟩,⟨⟨(R (R Z1041 u68 68) u92 92),(R (R (R Z7107 u24 24) u28 28) u92 92),(R (R Z1041 u68 68) u92 92),(R (R Z1041 u68 68) u92 92)⟩,Z2189,Z2964,(R Z4708 u112 112)⟩,⟨⟨Z1231,(R (R Z7666 u24 24) u64 64),Z1231,Z1231⟩,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),(R u108 Z3090 108),(R Z5527 u112 112)⟩⟩,⟨⟨⟨(R u14 Z261 14),(R Z6216 u74 74),(R u14 Z261 14),(R u14 Z261 14)⟩,(R u93 Z1594 93),Z2674,Z3756⟩,⟨⟨Z924,Z6692,Z924,Z924⟩,Z1972,Z2841,Z4418⟩,⟨⟨Z1114,(R (R (R (R Z7352 u28 28) u64 64) u75 75) u92 92),Z1114,Z1114⟩,(R u108 (R u76 Z2283 76) 108),Z2992,(R (R Z4896 u72 72) u112 112)⟩,⟨⟨(R u93 Z1293 93),(R (R (R Z7731 u28 28) u64 64) u92 92),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u113 Z2518 113),Z3198,(R Z5645 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5807 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1375,Z2574,Z3295⟩,⟨⟨(R (R (R Z374 u16 16) u24 24) u136 136),(R Z6464 u24 24),(R (R (R Z374 u16 16) u24 24) u136 136),(R (R (R Z374 u16 16) u24 24) u136 136)⟩,Z1761,Z2758,(R Z3990 u72 72)⟩,⟨⟨Z968,(R Z6842 u68 68),Z968,Z968⟩,(R u39 Z2035 39),Z2883,Z4606⟩,⟨⟨Z1144,(R (R Z7578 u28 28) u92 92),Z1144,Z1144⟩,(R u109 Z2325 109),Z3031,Z5387⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5866 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u29 Z1481 29),(R u113 Z2614 113),Z3328⟩,⟨⟨(R Z536 u12 12),(R (R (R Z6531 u28 28) u64 64) u92 92),(R Z536 u12 12),(R Z536 u12 12)⟩,Z1824,Z2779,Z4254⟩,⟨⟨(R (R (R Z1010 u24 24) u28 28) u148 148),(R Z6976 u24 24),(R (R (R Z1010 u24 24) u28 28) u148 148),(R (R (R Z1010 u24 24) u28 28) u148 148)⟩,(R u109 Z2121 109),(R u113 Z2939 113),(R Z4696 u112 112)⟩,⟨⟨Z1180,(R (R (R Z7638 u24 24) u28 28) u92 92),Z1180,Z1180⟩,(R u45 (R u39 Z2384 39) 45),Z3052,(R Z5438 u112 112)⟩⟩,⟨⟨⟨(R Z167 u12 12),Z6072,(R Z167 u12 12),(R Z167 u12 12)⟩,(R (R Z1552 u78 78) u96 96),Z2652,Z3505⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6616,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1924,Z2818,(R Z4349 u112 112)⟩,⟨⟨(R u29 Z1051 29),(R (R Z7125 u28 28) u92 92),(R u29 Z1051 29),(R u29 Z1051 29)⟩,(R (R Z2211 u44 44) u171 171),Z2976,(R (R Z4794 u72 72) u112 112)⟩,⟨⟨(R (R Z1251 u72 72) u96 96),(R (R Z7697 u28 28) u92 92),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,(R u113 Z2506 113),(R u45 (R u29 Z3115 29) 45),(R Z5572 u112 112)⟩⟩,⟨⟨⟨Z292,(R (R Z6232 u64 64) u74 74),Z292,Z292⟩,(R u49 (R u1 Z1678 1) 49),Z2680,Z3773⟩,⟨⟨Z930,(R (R (R Z6720 u28 28) u68 68) u92 92),Z930,Z930⟩,Z1976,(R (R (R Z2864 u24 24) u64 64) u184 184),(R Z4450 u112 112)⟩,⟨⟨(R (R (R Z1121 u24 24) u30 30) u150 150),(R Z7500 u64 64),(R (R (R Z1121 u24 24) u30 30) u150 150),(R (R (R Z1121 u24 24) u30 30) u150 150)⟩,(R u45 Z2297 45),Z2997,(R Z5335 u112 112)⟩,⟨⟨Z1315,(R Z7740 u64 64),Z1315,Z1315⟩,(R u49 Z2523 49),Z3207,(R Z5688 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21864 ok21864)
