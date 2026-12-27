import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s22889 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963886881576763476) (lf 57349) (lf 57349)) (node (lf 1564843) (lf 9371765743541136310324) (lf 1564843) (lf 1564843)) (node (lf 17248821457) (lf 1130533264412213352) (lf 17248821457) (lf 17248821457)) (lf 3326211)) (node (node (lf 94567463469188) (lf 963875883977457694) (lf 94567463469188) (lf 94567463469188)) (node (lf 15503794375) (lf 1144037463540351072) (lf 15503794375) (lf 15503794375)) (node (lf 136904835915977) (lf 1153035863346249742) (lf 136904835915977) (lf 136904835915977)) (lf 3342663)) (node (node (lf 417827) (lf 1008918477992099916) (lf 417827) (lf 417827)) (node (lf 14027415695) (lf 85221546852364) (lf 14027415695) (lf 14027415695)) (lf 68727329415253) (lf 107213659291678)) (node (node (lf 96218744414351) (lf 1117010366875762774) (lf 96218744414351) (lf 96218744414351)) (node (lf 16711950551) (lf 1062940781927301158) (lf 16711950551) (lf 16711950551)) (lf 1693419988264583224) (lf 13087801518))) (node (node (node (lf 1597587) (lf 1144050657881211000) (lf 1597587) (lf 1597587)) (node (lf 12685058221) (lf 9150548929844295155764) (lf 12685058221) (lf 12685058221)) (node (lf 1925315) (lf 140754334679156) (lf 1925315) (lf 1925315)) (lf 3293463)) (node (node (lf 783713206178758790) (lf 9150593953745941037086) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 57729796874249) (lf 9372081008709192351820) (lf 57729796874249) (lf 57729796874249)) (node (lf 1941613) (lf 9002947946860493013028) (lf 1941613) (lf 1941613)) (lf 3424599)) (node (node (lf 125905424130181) (lf 12886327468) (lf 125905424130181) (lf 125905424130181)) (node (lf 1071978770662473870) (lf 936833944174329870) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 136905641205941) (lf 1008913529518686238)) (node (node (lf 16308920467) (lf 1116991675312308276) (lf 16308920467) (lf 16308920467)) (node (lf 778315) (lf 891820488761327684) (lf 778315) (lf 778315)) (lf 2072827) (lf 107215270084660))) (node (node (node (lf 107763146522757) (lf 963864888861179934) (lf 107763146522757) (lf 107763146522757)) (node (lf 17114325151) (lf 8265042165009354391606) (lf 17114325151) (lf 17114325151)) (node (lf 16443580645) (lf 1044942872669356040) (lf 16443580645) (lf 16443580645)) (lf 3309861)) (node (node (lf 5704687637) (lf 117659422490710) (lf 5704687637) (lf 5704687637)) (node (lf 12175328511995280900106) (lf 10402037768) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1957999) (lf 140753998102584) (lf 1957999) (lf 1957999)) (lf 3342691)) (node (node (lf 127004935774343) (lf 1135006073687605300) (lf 127004935774343) (lf 127004935774343)) (node (lf 16309199059) (lf 138004547862548) (lf 16309199059) (lf 16309199059)) (lf 69826975260759) (lf 117660831776854)) (node (node (lf 1098981675319574692) (lf 138551351427196) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 9224371956932425629850) (lf 1130538759554515012) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 2089087) (lf 1135007169977540662))) (node (node (node (lf 4899020807) (lf 864790095105261598) (lf 4899020807) (lf 4899020807)) (node (lf 117111747322053) (lf 1117002671636545608) (lf 117111747322053) (lf 117111747322053)) (node (lf 7986798631) (lf 936825693676175372) (lf 7986798631) (lf 7986798631)) (lf 3277113)) (node (node (lf 19059408916) (lf 963870387090407478) (lf 19059408916) (lf 19059408916)) (node (lf 130305886871693) (lf 138004279394312) (lf 130305886871693) (lf 130305886871693)) (node (lf 909417) (lf 1153049061915164752) (lf 909417) (lf 909417)) (lf 3449251)) (node (node (lf 15570641060) (lf 138551351410812) (lf 15570641060) (lf 15570641060)) (node (lf 1761367) (lf 1130512369127571492) (lf 1761367) (lf 1761367)) (lf 140204310323415) (lf 116561320181844)) (node (node (lf 135252212596902) (lf 1008923975952891990) (lf 135252212596902) (lf 135252212596902)) (node (lf 1827031) (lf 1107994368239648838) (lf 1827031) (lf 1827031)) (lf 141304358969537) (lf 139650862964862)))) (node (node (node (node (lf 1106053) (lf 1144030866671910996) (lf 1106053) (lf 1106053)) (node (lf 1466523) (lf 963875885453852724) (lf 1466523) (lf 1466523)) (node (lf 843877) (lf 1108013062084804712) (lf 843877) (lf 843877)) (lf 3482023)) (node (node (lf 918828891447050372) (lf 7896125284738862252062) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 15503777927) (lf 9298077857433082495048) (lf 15503777927) (lf 15503777927)) (node (lf 1117020816129425608) (lf 140751447654420) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3244363)) (node (node (lf 1466531) (lf 1135023665605214292) (lf 1466531) (lf 1466531)) (node (lf 16040730767) (lf 936833944040112140) (lf 16040730767) (lf 16040730767)) (lf 66528305913909) (lf 105564056305694)) (node (node (lf 1071961176664260774) (lf 1135030262943416416) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15101239497) (lf 1130538757541249062) (lf 15101239497) (lf 15101239497)) (lf 136905775554793) (lf 117659421818915))) (node (node (node (lf 1409359877) (lf 819747501761806366) (lf 1409359877) (lf 1409359877)) (node (lf 4228309023) (lf 9298167918430513791028) (lf 4228309023) (lf 4228309023)) (node (lf 1876069) (lf 936825693675814920) (lf 1876069) (lf 1876069)) (lf 3440925)) (node (node (lf 5435940873) (lf 98967590600756) (lf 5435940873) (lf 5435940873)) (node (lf 114912455614661) (lf 9372062998708729348180) (lf 114912455614661) (lf 114912455614661)) (node (lf 139104127639757) (lf 1153029267886997542) (lf 139104127639757) (lf 139104127639757)) (lf 3440987)) (node (node (lf 8412526040113757855906) (lf 117659422523478) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 6510223437) (lf 1130533258372415502) (lf 6510223437) (lf 6510223437)) (lf 139104664330421) (lf 1135014319085289502)) (node (node (lf 31339638464533) (lf 954863188238303286) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810635) (lf 1130517868833275972) (lf 1810635) (lf 1810635)) (lf 2072701) (lf 963877534721294388))) (node (node (node (lf 2617319431) (lf 1144008873956327454) (lf 2617319431) (lf 2617319431)) (node (lf 581699) (lf 9298113876334496874550) (lf 581699) (lf 581699)) (node (lf 15906676933) (lf 140750776483848) (lf 15906676933) (lf 15906676933)) (lf 3260711)) (node (node (lf 30238650327047) (lf 139649655046270) (lf 30238650327047) (lf 30238650327047)) (node (lf 1925323) (lf 90170355646472) (lf 1925323) (lf 1925323)) (node (lf 17114718443) (lf 8560226106682844512324) (lf 17114718443) (lf 17114718443)) (lf 3285391)) (node (node (lf 127005875298439) (lf 954863188104085558) (lf 127005875298439) (lf 127005875298439)) (node (lf 8929188018558074372242) (lf 137999849668630) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 113038991888536552793096246) (lf 139651064332414)) (node (node (lf 65424767508519) (lf 1135017068938100808) (lf 65424767508519) (lf 65424767508519)) (node (lf 16980353237) (lf 936857584546742342) (lf 16980353237) (lf 16980353237)) (lf 14093884496544365527102) (lf 109964250579016))) (node (node (node (lf 9597722763) (lf 9150395795362336374814) (lf 9597722763) (lf 9597722763)) (node (lf 125907840311429) (lf 963882483328925772) (lf 125907840311429) (lf 125907840311429)) (node (lf 15638257863) (lf 8560226075896518934540) (lf 15638257863) (lf 15638257863)) (lf 3506491)) (node (node (lf 1288063580368977934) (lf 1144014372185554998) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 130306960662733) (lf 138004682096648) (lf 130306960662733) (lf 130306960662733)) (node (lf 893009) (lf 1153056758496673872) (lf 893009) (lf 893009)) (lf 3391869)) (node (node (lf 11611234443) (lf 1135017068803883080) (lf 11611234443) (lf 11611234443)) (node (lf 12617996332616565440534) (lf 1071946881670430756) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 9372063017957968363734) (lf 123156845822019)) (node (node (lf 171527639580724) (lf 1117015864568119392) (lf 171527639580724) (lf 171527639580724)) (node (lf 1826975) (lf 140754334302278) (lf 1826975) (lf 1826975)) (lf 141304224555201) (lf 954873085252239432)))) (node (node (node (node (lf 1597573) (lf 1144031966183538774) (lf 1597573) (lf 1597573)) (node (lf 2056347) (lf 8265042163909842763828) (lf 2056347) (lf 2056347)) (node (lf 1990885) (lf 1130534364192292972) (lf 1990885) (lf 1990885)) (lf 3211529)) (node (node (lf 2080497671) (lf 8265096195010743402526) (lf 2080497671) (lf 2080497671)) (node (lf 57729259987013) (lf 9372081006510169096264) (lf 57729259987013) (lf 57729259987013)) (node (lf 1117020816129196200) (lf 140751447654422) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3391821)) (node (node (lf 1315106069256880132) (lf 1144031964371599446) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 14966907023) (lf 1130533258238197772) (lf 14966907023) (lf 14966907023)) (lf 112434676543674628493180980) (lf 900827138461597726)) (node (node (lf 8781505959233624260750) (lf 1144052855360962684) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1745097) (lf 114359611818040) (lf 1745097) (lf 1745097)) (lf 16712130793) (lf 123156980588640))) (node (node (node (lf 2483134469) (lf 1144006674933071902) (lf 2483134469) (lf 2483134469)) (node (lf 12953575599) (lf 900825490804768822) (lf 12953575599) (lf 12953575599)) (node (lf 7047258149) (lf 936838887815544840) (lf 7047258149) (lf 7047258149)) (lf 3359007)) (node (node (lf 663565) (lf 123156846411872) (lf 663565) (lf 663565)) (node (lf 128107132035271) (lf 9371954913417183887446) (lf 128107132035271) (lf 128107132035271)) (node (lf 139104127590573) (lf 140750642249784) (lf 139104127590573) (lf 139104127590573)) (lf 3440993)) (node (node (lf 1368103) (lf 139649655079038) (lf 1368103) (lf 1368103)) (node (lf 6510223433) (lf 90170355646484) (lf 6510223433) (lf 6510223433)) (lf 9150688575524852891828) (lf 13087637672)) (node (node (lf 93089501971846011145191444) (lf 1135007173333450806) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1827019) (lf 1062957274601717828) (lf 1827019) (lf 1827019)) (lf 141304224719085) (lf 1144021519816441908))) (node (node (node (lf 4764852231) (lf 918829992099020830) (lf 4764852231) (lf 4764852231)) (node (lf 1630403) (lf 9150593966940080570422) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 140753058463752) (lf 15369543845) (lf 15369543845)) (lf 3326251)) (node (node (lf 10256777044239291965458) (lf 918833291304992820) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 44535388872717) (lf 16844783624) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773452463) (lf 1153049061109858372) (lf 140203773452463) (lf 140203773452463)) (lf 3482023)) (node (node (lf 8486322021408760414342) (lf 1135007173199233078) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1531287650685304900) (lf 138004279394326) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 140204444672231) (lf 98967589650467)) (node (node (lf 65424633159703) (lf 1008918478394753100) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510338135) (lf 1044943973456347206) (lf 6510338135) (lf 6510338135)) (lf 9445881521099734106334) (lf 117660629778499))) (node (node (node (lf 7453250302387237781643) (lf 7527091324072197799966) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8412670170696942895236) (lf 1117009268706312276) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911015) (lf 1153035863212032012) (lf 16040911015) (lf 16040911015)) (lf 3178821)) (node (node (lf 999903581552459918) (lf 136352328122488) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8707854109071898132676) (lf 138005219033096) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577896691) (lf 9076870070726705397868) (lf 16577896691) (lf 16577896691)) (lf 3506557)) (node (node (lf 95119232770189) (lf 1117004869317623884) (lf 95119232770189) (lf 95119232770189)) (node (lf 16577650899) (lf 91269867438118) (lf 16577650899) (lf 16577650899)) (lf 9372063017957162926262) (lf 138551552737404)) (node (node (lf 1007679) (lf 1144050656471924856) (lf 1007679) (lf 1007679)) (node (lf 193520556818512) (lf 1130533262801600592) (lf 193520556818512) (lf 193520556818512)) (lf 1157564758855778496) (lf 1135017070347386952)))) (node (node (node (node (lf 1597575) (lf 1135030264486920288) (lf 1597575) (lf 1597575)) (node (lf 1024061) (lf 9371864822732938641460) (lf 1024061) (lf 1024061)) (node (lf 1990887) (lf 1108016360619688046) (lf 1990887) (lf 1990887)) (lf 3326229)) (node (node (lf 96217938911367) (lf 8265105202209998159902) (lf 96217938911367) (lf 96217938911367)) (node (lf 57729259986953) (lf 9371909871923351961676) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742795) (lf 7674737337554715590692) (lf 7315742795) (lf 7315742795)) (lf 3424597)) (node (node (lf 95119098552453) (lf 1144050656069271672) (lf 95119098552453) (lf 95119098552453)) (node (lf 999913480043151502) (lf 738675560569667598) (lf 999913480043151502) (lf 999913480043151502)) (lf 139104664576181) (lf 963857187447791646)) (node (node (lf 12148170899) (lf 918833291707646004) (lf 12148170899) (lf 12148170899)) (node (lf 2040033) (lf 138004682096696) (lf 2040033) (lf 2040033)) (lf 17249018089) (lf 138550143377532))) (node (node (node (lf 4630814725) (lf 105564660285470) (lf 4630814725) (lf 4630814725)) (node (lf 12819292319) (lf 1008911881861857334) (lf 12819292319) (lf 12819292319)) (node (lf 7852564549) (lf 127550328602632) (lf 7852564549) (lf 7852564549)) (lf 3522847)) (node (node (lf 3556941843) (lf 100067236446262) (lf 3556941843) (lf 3556941843)) (node (lf 15638012101) (lf 9372081019704308629600) (lf 15638012101) (lf 15638012101)) (node (lf 1135037413930598572) (lf 1071971067906097208) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3162467)) (node (node (lf 96218610196615) (lf 954862088592457780) (lf 96218610196615) (lf 96218610196615)) (node (lf 15101206733) (lf 114359611818004) (lf 15101206733) (lf 15101206733)) (lf 69827109511255) (lf 109964250382408)) (node (node (lf 103366241173668) (lf 116561118871636) (lf 103366241173668) (lf 103366241173668)) (node (lf 2056403) (lf 1098986071620747332) (lf 2056403) (lf 2056403)) (lf 9445872513900345131196) (lf 918834384642531382))) (node (node (node (lf 11208351879) (lf 1116988375703683102) (lf 11208351879) (lf 11208351879)) (node (lf 46734412161093) (lf 918844288031883336) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986864231) (lf 7674584201973245181964) (lf 7986864231) (lf 7986864231)) (lf 3359031)) (node (node (lf 1269907) (lf 1144013272673927220) (lf 1269907) (lf 1269907)) (node (lf 12248998395249496195084) (lf 138001997414408) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7449976937) (lf 8781587036667273412678) (lf 7449976937) (lf 7449976937)) (lf 3252619)) (node (node (lf 127554691580068) (lf 116561118855252) (lf 127554691580068) (lf 127554691580068)) (node (lf 16443482325) (lf 17181925398) (lf 16443482325) (lf 16443482325)) (lf 136905775308983) (lf 13087801516)) (node (node (lf 135802505322663) (lf 1008922876441264212) (lf 135802505322663) (lf 135802505322663)) (node (lf 6376054815) (lf 1071965573368102982) (lf 6376054815) (lf 6376054815)) (lf 141304359002361) (lf 136352327729219))) (node (node (node (lf 630797) (lf 9297978755151535980574) (lf 630797) (lf 630797)) (node (lf 12027736542807803314182) (lf 1117010368217940054) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9076870068535266164902) (lf 7674584203072756809742) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162439)) (node (node (lf 15033958558) (lf 1117002670025932872) (lf 15033958558) (lf 15033958558)) (node (lf 8707854107422429315212) (lf 85221546557452) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16577880243) (lf 3408255)) (node (node (lf 1062944631225090188) (lf 1117009267364134996) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15101255893) (lf 1130512369261789222) (lf 15101255893) (lf 15101255893)) (lf 66528440393785) (lf 100067235618870)) (node (node (lf 1548459) (lf 7527091336166825705524) (lf 1548459) (lf 1548459)) (node (lf 1843423) (lf 1107999867945271376) (lf 1843423) (lf 1843423)) (lf 3219847) (lf 1008918477656555596))))) (node (node (node (node (node (lf 155655) (lf 1008922877850550356) (lf 155655) (lf 155655)) (node (lf 1564827) (lf 900825490670551092) (lf 1564827) (lf 1564827)) (node (lf 1843409) (lf 1071984265065775208) (lf 1843409) (lf 1843409)) (lf 3350935)) (node (node (lf 112159649513604) (lf 1008911880251244574) (lf 112159649513604) (lf 112159649513604)) (node (lf 13490512007) (lf 1135043458425127032) (lf 13490512007) (lf 13490512007)) (node (lf 136904835915945) (lf 9076861011850404134926) (lf 136904835915945) (lf 136904835915945)) (lf 3375433)) (node (node (lf 1351843) (lf 1117004869049188428) (lf 1351843) (lf 1351843)) (node (lf 16040730823) (lf 882790748511567884) (lf 16040730823) (lf 16040730823)) (lf 68727329415221) (lf 94568603475998)) (node (node (lf 131403384938639) (lf 1135024765385277526) (lf 131403384938639) (lf 131403384938639)) (node (lf 1843415) (lf 1130533259983028262) (lf 1843415) (lf 1843415)) (lf 1693419988264484920) (lf 109962841055304))) (node (node (node (lf 7158066364012550996100) (lf 1144052856904466556) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16980091061) (lf 9298122882434240004148) (lf 16980091061) (lf 16980091061)) (node (lf 1925283) (lf 140754334695542) (lf 1925283) (lf 1925283)) (lf 3326231)) (node (node (lf 1006739465) (lf 9298167906335885885470) (lf 1006739465) (lf 1006739465)) (node (lf 12101532530700077023300) (lf 9150593983432754987092) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 8389501035) (lf 9076734923155465437220) (lf 8389501035) (lf 8389501035)) (lf 3539287)) (node (node (lf 99517413499013) (lf 109962841129032) (lf 99517413499013) (lf 99517413499013)) (node (lf 1712209) (lf 1044920335231418382) (lf 1712209) (lf 1712209)) (lf 136905641074869) (lf 1116979577060089886)) (node (node (lf 8929043885775664726162) (lf 1135006073821823028) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1558312547588390986) (lf 891820486613844036) (lf 1558312547588390986) (lf 1558312547588390986)) (lf 2089211) (lf 900827139937992756))) (node (node (node (lf 1105927) (lf 1008900885134966814) (lf 1105927) (lf 1105927)) (node (lf 17248559295) (lf 7896125297933001785398) (lf 17248559295) (lf 17248559295)) (node (lf 15638241477) (lf 140750642249736) (lf 15638241477) (lf 15638241477)) (lf 3326245)) (node (node (lf 10182981059645083369476) (lf 123156980629600) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1679563) (lf 16844488712) (lf 1679563) (lf 1679563)) (node (lf 8523735147) (lf 7674737355146901635140) (lf 8523735147) (lf 8523735147)) (lf 3178857)) (node (node (lf 100617059360903) (lf 1144013272942362676) (lf 100617059360903) (lf 100617059360903)) (node (lf 14295916691) (lf 138005084798996) (lf 14295916691) (lf 14295916691)) (lf 69826975260727) (lf 123156577935456)) (node (node (lf 134153036538020) (lf 139650863054974) (lf 134153036538020) (lf 134153036538020)) (node (lf 15101305037) (lf 140750642962500) (lf 15101305037) (lf 15101305037)) (lf 14093884496544902529118) (lf 1135014320695902262))) (node (node (node (lf 1188989884648439812) (lf 7527082316872943042590) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 112713432342661) (lf 1135017070146060360) (lf 112713432342661) (lf 112713432342661)) (node (lf 6912794663) (lf 1071933684510556172) (lf 6912794663) (lf 6912794663)) (lf 3309881)) (node (node (lf 19059408908) (lf 1008906383364194358) (lf 19059408908) (lf 19059408908)) (node (lf 121510062301381) (lf 129752774836232) (lf 121510062301381) (lf 121510062301381)) (node (lf 909393) (lf 9076861048134287851600) (lf 909393) (lf 909393)) (lf 3187075)) (node (node (lf 1400875) (lf 139650863038590) (lf 1400875) (lf 1400875)) (node (lf 65426781003799) (lf 1044925283906158628) (lf 65426781003799) (lf 65426781003799)) (lf 140204310323383) (lf 117659287601187)) (node (node (lf 135252682399910) (lf 1117010367009980502) (lf 135252682399910) (lf 135252682399910)) (node (lf 17114587351) (lf 1130538759688732742) (lf 17114587351) (lf 17114587351)) (lf 141304358772929) (lf 139650862661699)))) (node (node (node (node (lf 1138821) (lf 1008923977362178134) (lf 1138821) (lf 1138821)) (node (lf 2056371) (lf 1116998272784728116) (lf 2056371) (lf 2056371)) (node (lf 106994141370981130044981282) (lf 1130538761970434152) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3514795)) (node (node (lf 112161729912964) (lf 8265060166213724373022) (lf 112161729912964) (lf 112161729912964)) (node (lf 8486466154191170060422) (lf 9371900862525073948744) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1117020816129425576) (lf 936838887815544854) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3293515)) (node (node (lf 1351717) (lf 1008923975550238806) (lf 1351717) (lf 1351717)) (node (lf 16040681671) (lf 1044920335097200652) (lf 16040681671) (lf 16040681671)) (lf 68727329300533) (lf 105563720015902)) (node (node (lf 1071952929991475342) (lf 1144037462198173792) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16711950549) (lf 140754334040102) (lf 16711950549) (lf 16711950549)) (lf 16712130805) (lf 117659421818947))) (node (node (node (lf 2483101701) (lf 918826693564137502) (lf 2483101701) (lf 2483101701)) (node (lf 8523341879) (lf 9371954894725486215220) (lf 8523341879) (lf 8523341879)) (node (lf 7315726437) (lf 140746883694600) (lf 7315726437) (lf 7315726437)) (lf 3473693)) (node (node (lf 663567) (lf 100067102228534) (lf 663567) (lf 663567)) (node (lf 13490512069) (lf 9372081013107238862932) (lf 13490512069) (lf 13490512069)) (node (lf 139104127639725) (lf 8560226090190170095654) (lf 139104127639725) (lf 139104127639725)) (lf 3318163)) (node (node (lf 8412490009117514285188) (lf 123156980662368) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6510223437) (lf 1071941932995690510) (lf 6510223437) (lf 6510223437)) (lf 9298276040563618513108) (lf 1144001175226966046)) (node (node (lf 64325255864357) (lf 963870387493060662) (lf 64325255864357) (lf 64325255864357)) (node (lf 2056413) (lf 1044942876092203076) (lf 2056413) (lf 2056413)) (lf 14020088513050675347516) (lf 1008905283517022260))) (node (node (node (lf 4764803079) (lf 810743601041932318) (lf 4764803079) (lf 4764803079)) (node (lf 614467) (lf 9371900852629469298742) (lf 614467) (lf 614467)) (node (lf 15906676901) (lf 1044949469739221000) (lf 15906676901) (lf 15906676901)) (lf 3309863)) (node (node (lf 47832447049751) (lf 819754099502661684) (lf 47832447049751) (lf 47832447049751)) (node (lf 1663115) (lf 91269867290632) (lf 1663115) (lf 1663115)) (node (lf 140203773485231) (lf 9002947964452679057476) (lf 140203773485231) (lf 140203773485231)) (lf 3342703)) (node (node (lf 6715398561535624495238) (lf 963870387358842934) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1744981) (lf 16844783638) (lf 1744981) (lf 1744981)) (lf 140204444672243) (lf 11678351395)) (node (node (lf 65424767508503) (lf 1144024268192858184) (lf 65424767508503) (lf 65424767508503)) (node (lf 16980353229) (lf 936857582399258694) (lf 16980353229) (lf 16980353229)) (lf 115457101795695841518534718) (lf 112163071557699))) (node (node (node (lf 13624254603) (lf 9297969747952281223198) (lf 13624254603) (lf 13624254603)) (node (lf 8412670172896167502018) (lf 1117004870659801164) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257831) (lf 8707800028486463782924) (lf 15638257831) (lf 15638257831)) (lf 3522875)) (node (node (lf 1288081172555022350) (lf 116561118822484) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 121510062301325) (lf 134150821412872) (lf 121510062301325) (lf 121510062301325)) (node (lf 860241) (lf 9076861061328427384936) (lf 860241) (lf 860241)) (lf 3416479)) (node (node (lf 15772000427) (lf 1144024268058640456) (lf 15772000427) (lf 15772000427)) (node (lf 12618104422856248672278) (lf 1130537657895387172) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 9372063017957968363702) (lf 123158389948512)) (node (node (lf 1405189058262908980) (lf 1135030263077634144) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 17114587295) (lf 1044949473161969744) (lf 17114587295) (lf 17114587295)) (lf 141303956119745) (lf 963880284506996808)))) (node (node (node (node (lf 1138823) (lf 1117015863829921888) (lf 1138823) (lf 1138823)) (node (lf 9224227824150015983770) (lf 9298059832039456702516) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1876163) (lf 1099008061853302892) (lf 1876163) (lf 1876163)) (lf 3293449)) (node (node (lf 96217938911371) (lf 9150539910550412492830) (lf 96217938911371) (lf 96217938911371)) (node (lf 40136939708425) (lf 9371900864724097204300) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117020815994978472) (lf 7674593222366639472676) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3457357)) (node (node (lf 10773348927598900822020) (lf 1117015864165466208) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 16040648847) (lf 1071941932861472780) (lf 16040648847) (lf 16040648847)) (lf 139104933028083) (lf 918821190502998046)) (node (node (lf 1466419) (lf 819754099905314868) (lf 1466419) (lf 1466419)) (node (lf 2040021) (lf 138002668585016) (lf 2040021) (lf 2040021)) (lf 141303956283625) (lf 123156980039747))) (node (node (node (lf 4630618117) (lf 95669055635486) (lf 4630618117) (lf 4630618117)) (node (lf 12953575583) (lf 918839889314283574) (lf 12953575583) (lf 12953575583)) (node (lf 7852630117) (lf 107756703383560) (lf 7852630117) (lf 7852630117)) (lf 3408159)) (node (node (lf 663561) (lf 136350985945208) (lf 663561) (lf 663561)) (node (lf 15638012103) (lf 9372081014206750490710) (lf 15638012103) (lf 15638012103)) (node (lf 130307497500845) (lf 140750776483896) (lf 130307497500845) (lf 130307497500845)) (lf 3473761)) (node (node (lf 1324114368157466630) (lf 819754099771097140) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 663625) (lf 137999715434516) (lf 663625) (lf 663625)) (lf 9298276040562678857908) (lf 11678318755)) (node (node (lf 93091568025198314593337380) (lf 1144014372588208182) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 2056415) (lf 1130533261996294212) (lf 2056415) (lf 2056415)) (lf 141304224653533) (lf 105565330628662))) (node (node (node (lf 2617434119) (lf 954858789118050334) (lf 2617434119) (lf 2617434119)) (node (lf 1663171) (lf 9298167919530025418806) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 1108015258624950280) (lf 1892455) (lf 1892455)) (lf 3375413)) (node (node (lf 10256777044238822162438) (lf 954862088324022324) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 59928820162573) (lf 107762541953032) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911023) (lf 9076861041537218084932) (lf 16040911023) (lf 16040911023)) (lf 3277173)) (node (node (lf 8486322024707295297670) (lf 1144014372453990454) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1531287650685304852) (lf 129752774836246) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 140204444672215) (lf 107214464712756)) (node (node (lf 93696104730989123407855654) (lf 1117004869451841612) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8523620447) (lf 1130531063107223622) (lf 8523620447) (lf 8523620447)) (lf 9445881521099733975230) (lf 117660831973462))) (node (node (node (lf 1155085) (lf 7896026205547059920926) (lf 1155085) (lf 1155085)) (node (lf 8412670172895966150788) (lf 1135023667215827028) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781959) (lf 8781695091172493295628) (lf 16577781959) (lf 16577781959)) (lf 3195205)) (node (node (lf 1581215) (lf 918844286421270600) (lf 1581215) (lf 1581215)) (node (lf 8117504253868195217548) (lf 17181138952) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16443662547) (lf 1153056760912593012) (lf 16443662547) (lf 16443662547)) (lf 3539325)) (node (node (lf 130303739076749) (lf 1135019267827138636) (lf 130303739076749) (lf 130303739076749)) (node (lf 14967038151) (lf 137999849816102) (lf 14967038151) (lf 14967038151)) (lf 9372058511608756486326) (lf 139649520484387)) (node (node (lf 11585104751533025017898) (lf 1144052855495180412) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 23623114846) (lf 1071971070926241872) (lf 23623114846) (lf 23623114846)) (lf 1157563659344150720) (lf 1144024269602144328)))) (node (node (node (node (lf 1204363) (lf 1144037461594194016) (lf 1204363) (lf 1204363)) (node (lf 12953559221) (lf 8265096207105371308084) (lf 12953559221) (lf 12953559221)) (node (lf 1892547) (lf 1130538762373087342) (lf 1892547) (lf 1892547)) (lf 3162391)) (node (node (lf 10671480967) (lf 9150548917749667250206) (lf 10671480967) (lf 10671480967)) (node (lf 57729796874309) (lf 9150593979034708475980) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315742763) (lf 8560226089090658467876) (lf 7315742763) (lf 7315742763)) (lf 3539285)) (node (node (lf 125905692598437) (lf 1144052855092527228) (lf 125905692598437) (lf 125905692598437)) (node (lf 1071971074081079438) (lf 747682759824424974) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 139104933028069) (lf 963877533244899358)) (node (node (lf 16308936883) (lf 954862088726675508) (lf 16308936883) (lf 16308936883)) (node (lf 2040009) (lf 138005084799032) (lf 2040009) (lf 2040009)) (lf 1153058410315284712) (lf 138551552753788))) (node (node (node (lf 11074117765) (lf 900814494077878302) (lf 11074117765) (lf 11074117765)) (node (lf 17114325175) (lf 1116998272918945846) (lf 17114325175) (lf 17114325175)) (node (lf 7852564517) (lf 17180327944) (lf 7852564517) (lf 7852564517)) (lf 3178789)) (node (node (lf 5704425491) (lf 12886327464) (lf 5704425491) (lf 5704425491)) (node (lf 15638077641) (lf 85221546491912) (lf 15638077641) (lf 15638077641)) (node (lf 1067481769849749676) (lf 140751447654456) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3195235)) (node (node (lf 127005338443943) (lf 963869287847215156) (lf 127005338443943) (lf 127005338443943)) (node (lf 123159329734856) (lf 138002668584980) (lf 123159329734856) (lf 123159329734856)) (lf 69827109511223) (lf 112161460944931)) (node (node (lf 1098981675319574692) (lf 117660630499414) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1728667) (lf 1098986069473263684) (lf 1728667) (lf 1728667)) (lf 9445872513900345000124) (lf 963877534855512118))) (node (node (node (lf 13355835527) (lf 1135002774213197854) (lf 13355835527) (lf 13355835527)) (node (lf 97926681079912863791333380) (lf 954873085050912840) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927751) (lf 8560027917512914272268) (lf 7449927751) (lf 7449927751)) (lf 3424567)) (node (node (lf 1269899) (lf 900819992307105846) (lf 1269899) (lf 1269899)) (node (lf 12249124497688531386380) (lf 114359611817992) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7449976913) (lf 1153035867104346182) (lf 7449976913) (lf 7449976913)) (lf 3342711)) (node (node (lf 127554691580068) (lf 117660630483030) (lf 127554691580068) (lf 127554691580068)) (node (lf 16443416773) (lf 1130494776941264932) (lf 16443416773) (lf 16443416773)) (lf 140204310421719) (lf 109964250415176)) (node (node (lf 104465887019174) (lf 1117009267498352724) (lf 104465887019174) (lf 104465887019174)) (node (lf 8523603999) (lf 1071965571220619334) (lf 8523603999) (lf 8523603999)) (lf 141304359002337) (lf 138551351337084))) (node (node (node (lf 5167489029) (lf 900825489194156062) (lf 5167489029) (lf 5167489029)) (node (lf 98531217821732469624815622) (lf 1135024766727454806) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 936826793187803150) (lf 1908841) (lf 1908841)) (lf 3211591)) (node (node (lf 303139) (lf 1135017068535447624) (lf 303139) (lf 303139)) (node (lf 8707854109071898083468) (lf 137998104690700) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16309182643) (lf 3441023)) (node (node (lf 1062952877763674252) (lf 1135023665873649748) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14430150857) (lf 936839992360697894) (lf 14430150857) (lf 14430150857)) (lf 66528440295481) (lf 107214598946870)) (node (node (lf 1548443) (lf 7896026217641687826484) (lf 1548443) (lf 1548443)) (node (lf 15101321425) (lf 140751448268880) (lf 15101321425) (lf 15101321425)) (lf 3260675) (lf 1008918479804039244))))) (node (node (node (node (node (lf 286739) (lf 1117009268907638868) (lf 286739) (lf 286739)) (node (lf 2056383) (lf 918839889180065844) (lf 2056383) (lf 2056383)) (node (lf 2105569) (lf 1130534363923857512) (lf 2105569) (lf 2105569)) (lf 3416479)) (node (node (lf 918828891447050372) (lf 1135012669817847838) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 15503909063) (lf 1144050657679884408) (lf 15503909063) (lf 15503909063)) (node (lf 136904835899561) (lf 936838887815544852) (lf 136904835899561) (lf 136904835899561)) (lf 3424585)) (node (node (lf 1368227) (lf 1135019267558703180) (lf 1368227) (lf 1368227)) (node (lf 14027382927) (lf 891797947766325260) (lf 14027382927) (lf 14027382927)) (lf 68727597867093) (lf 107213927727134)) (node (node (lf 131404458745999) (lf 1144031964640034902) (lf 131404458745999) (lf 131404458745999)) (node (lf 1761481) (lf 1130534359494672422) (lf 1761481) (lf 1761481)) (lf 1693419988130267192) (lf 112163273687116))) (node (node (node (lf 1089541) (lf 94569275572254) (lf 1089541) (lf 1089541)) (node (lf 16980091053) (lf 9371909858729212428340) (lf 16980091053) (lf 16980091053)) (node (lf 1990851) (lf 639588113840177160) (lf 1990851) (lf 1990851)) (lf 3375389)) (node (node (lf 122893) (lf 9371954882630858309662) (lf 122893) (lf 122893)) (node (lf 12101532530700077023240) (lf 9298167936022699835476) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 8389501029) (lf 1153035864822644772) (lf 8389501029) (lf 8389501029)) (lf 3359067)) (node (node (lf 125906229502117) (lf 112161864384588) (lf 125906229502117) (lf 125906229502117)) (node (lf 53331750395977) (lf 1130531059349127182) (lf 53331750395977) (lf 53331750395977)) (lf 139104664461525) (lf 1116999920575774750)) (node (node (lf 1482805) (lf 1144013273076580404) (lf 1482805) (lf 1482805)) (node (lf 1827037) (lf 1130512371275055172) (lf 1827037) (lf 1827037)) (lf 2056435) (lf 918841538447507508))) (node (node (node (lf 1006706695) (lf 1116987276192055326) (lf 1006706695) (lf 1006706695)) (node (lf 140750441922748) (lf 8265060179407863906358) (lf 140750441922748) (lf 140750441922748)) (node (lf 15638241445) (lf 936857579513495560) (lf 15638241445) (lf 15638241445)) (lf 3162407)) (node (node (lf 30238650327059) (lf 136351120162936) (lf 30238650327059) (lf 30238650327059)) (node (lf 15772262603) (lf 10402054152) (lf 15772262603) (lf 15772262603)) (node (lf 8523735143) (lf 8560181070686570725444) (lf 8523735143) (lf 8523735143)) (lf 3211625)) (node (node (lf 127005875364007) (lf 105565331488822) (lf 127005875364007) (lf 127005875364007)) (node (lf 16309215443) (lf 138005219033108) (lf 16309215443) (lf 16309215443)) (lf 69826975162423) (lf 123158389915744)) (node (node (lf 1499191) (lf 1008916279371497544) (lf 1499191) (lf 1499191)) (node (lf 16980386013) (lf 140750642700356) (lf 16980386013) (lf 16980386013)) (lf 14093884496544902529086) (lf 1144021519950659638))) (node (node (node (lf 1006739467) (lf 7896017198347805163550) (lf 1006739467) (lf 1006739467)) (node (lf 125908377247941) (lf 1144024269400817736) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040927463) (lf 140746884055052) (lf 16040927463) (lf 16040927463)) (lf 3359035)) (node (node (lf 1302559) (lf 1116992774421282870) (lf 1302559) (lf 1302559)) (node (lf 130306155323589) (lf 138004547862536) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315726417) (lf 9076897076931306881104) (lf 7315726417) (lf 7315726417)) (lf 3219847)) (node (node (lf 1342130965958639626) (lf 963880282963492936) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 65426780905495) (lf 1130531060825522212) (lf 65426780905495) (lf 65426780905495)) (lf 140204310192311) (lf 123156845821987)) (node (node (lf 1107989974220161190) (lf 1135024765519495254) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14967038111) (lf 140750777180230) (lf 14967038111) (lf 14967038111)) (lf 141304224751841) (lf 139651064529022)))) (node (node (node (node (lf 1204357) (lf 1117010368419266646) (lf 1204357) (lf 1204357)) (node (lf 1400987) (lf 1135012671294242868) (lf 1400987) (lf 1400987)) (node (lf 1892581) (lf 140754334580840) (lf 1892581) (lf 1892581)) (lf 3383707)) (node (node (lf 1171471) (lf 9298077834343338311710) (lf 1171471) (lf 1171471)) (node (lf 1646665) (lf 9150593976835685220424) (lf 1646665) (lf 1646665)) (node (lf 1049465172316979368) (lf 140750642249750) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3342667)) (node (node (lf 1315079680977813508) (lf 1117010366607327318) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 13624729743) (lf 1130531059214909452) (lf 13624729743) (lf 13624729743)) (lf 68727329169461) (lf 107215269904414)) (node (node (lf 1071961176664260750) (lf 1135043457082949752) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1843413) (lf 138001863180344) (lf 1843413) (lf 1843413)) (lf 141303956300009) (lf 117660831826006))) (node (node (node (lf 4630585349) (lf 1008898686111711262) (lf 4630585349) (lf 4630585349)) (node (lf 8523341855) (lf 9372062981116543303732) (lf 8523341855) (lf 8523341855)) (node (lf 7852597349) (lf 936826793187459080) (lf 7852597349) (lf 7852597349)) (lf 3490077)) (node (node (lf 106505) (lf 12886311080) (lf 106505) (lf 106505)) (node (lf 128106595147973) (lf 9150593984532266614870) (lf 128106595147973) (lf 128106595147973)) (node (lf 130307900154029) (lf 1153035864956862502) (lf 130307900154029) (lf 130307900154029)) (lf 3375457)) (node (node (lf 8412526037914533249156) (lf 136351120195704) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 663629) (lf 1130534357884059662) (lf 663629) (lf 663629)) (lf 9298276040563618513076) (lf 1144021518340046878)) (node (node (lf 64325255864341) (lf 1008906383766847542) (lf 64325255864341) (lf 64325255864341)) (node (lf 1810587) (lf 1044942873944719428) (lf 1810587) (lf 1810587)) (lf 1711436586065756220) (lf 1008913530995081268))) (node (node (node (lf 1543626759) (lf 819750800296689694) (lf 1543626759) (lf 1543626759)) (node (lf 680003) (lf 8265105215404137693238) (lf 680003) (lf 680003)) (node (lf 16443547845) (lf 1107999865461932040) (lf 16443547845) (lf 16443547845)) (lf 3326247)) (node (node (lf 10256632915856606773254) (lf 105565197238324) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1679437) (lf 137999849668616) (lf 1679437) (lf 1679437)) (node (lf 16040943791) (lf 9076734940747651481668) (lf 16040943791) (lf 16040943791)) (lf 3408241)) (node (node (lf 8486322024707362447522) (lf 1008906383632629814) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 64327135158293) (lf 138001863180310) (lf 64327135158293) (lf 64327135158293)) (lf 136905775538391) (lf 11678351523)) (node (node (lf 65424633258007) (lf 954875282866208844) (lf 65424633258007) (lf 65424633258007)) (node (lf 1135030266232471756) (lf 1130517868967493702) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 141304358953199) (lf 116561118134339))) (node (node (node (lf 11476787339) (lf 9371756724247253647390) (lf 11476787339) (lf 11476787339)) (node (lf 7822338331541218279556) (lf 1144026468424073292) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577847527) (lf 8781587004781436207116) (lf 16577847527) (lf 16577847527)) (lf 3350935)) (node (node (lf 1288081174635470870) (lf 117660630450262) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 130306155323533) (lf 138005084798984) (lf 130306155323533) (lf 130306155323533)) (node (lf 1657385143260479568) (lf 1153055660595642472) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 3441021)) (node (node (lf 11745452171) (lf 963882481986748492) (lf 11745452171) (lf 11745452171)) (node (lf 103367511432038389123694614) (lf 1130538757407031332) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 9372063017957968232630) (lf 136350985551907)) (node (node (lf 516157) (lf 1144037462332391520) (lf 516157) (lf 516157)) (node (lf 1843297) (lf 1130531063778312272) (lf 1843297) (lf 1843297)) (lf 1157564759124410592) (lf 1008916280780783688)))) (node (node (node (node (lf 1204359) (lf 1117015865977405536) (lf 1204359) (lf 1204359)) (node (lf 499765) (lf 9371846808334429126708) (lf 499765) (lf 499765)) (node (lf 1876131) (lf 1130537662727225452) (lf 1876131) (lf 1876131)) (lf 3326217)) (node (node (lf 10671480971) (lf 9298113863140357341214) (lf 10671480971) (lf 10671480971)) (node (lf 57729796874311) (lf 8265105227498765598796) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925227) (lf 936838887815708708) (lf 1925227) (lf 1925227)) (lf 3490125)) (node (node (lf 10773348927598900822020) (lf 1135030262674980960) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 16040845455) (lf 1098963530625744908) (lf 16040845455) (lf 16040845455)) (lf 136905641320629) (lf 918841536971112478)) (node (node (lf 3691421747) (lf 105565197287476) (lf 3691421747) (lf 3691421747)) (node (lf 16711950537) (lf 138004279394360) (lf 16711950537) (lf 16711950537)) (lf 17249018101) (lf 123158389964896))) (node (node (node (lf 2483200005) (lf 810742501530304542) (lf 2483200005) (lf 2483200005)) (node (lf 17114341567) (lf 954868686333313078) (lf 17114341567) (lf 17114341567)) (node (lf 7315693637) (lf 108856349229064) (lf 7315693637) (lf 7315693637)) (lf 3440927)) (node (node (lf 1543675923) (lf 139649520828542) (lf 1543675923) (lf 1543675923)) (node (lf 14027399365) (lf 9298276029010826690656) (lf 14027399365) (lf 14027399365)) (node (lf 139104127393965) (lf 1044949469739221048) (lf 139104127393965) (lf 139104127393965)) (lf 3490145)) (node (node (lf 10847144912192639614982) (lf 900818893063913524) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 794705) (lf 16844783636) (lf 794705) (lf 794705)) (lf 2023543) (lf 12886278307)) (node (node (lf 93091568025198314593337364) (lf 109964049104968) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1826971) (lf 1071964473856475204) (lf 1826971) (lf 1826971)) (lf 139104664527069) (lf 107215270101046))) (node (node (node (lf 4764917767) (lf 963865988372807710) (lf 4764917767) (lf 4764917767)) (node (lf 1728707) (lf 9371954895824997842998) (lf 1728707) (lf 1728707)) (node (lf 7047274567) (lf 7674485122781442850828) (lf 7047274567) (lf 7047274567)) (lf 3424565)) (node (node (lf 10256777044239291965446) (lf 1008905283852566580) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 59928551661581) (lf 138001863180296) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114718383) (lf 1153055658179723332) (lf 17114718383) (lf 17114718383)) (lf 3309941)) (node (node (lf 128104447402149) (lf 109964049088584) (lf 128104447402149) (lf 128104447402149)) (node (lf 16443416787) (lf 135250333057046) (lf 16443416787) (lf 16443416787)) (lf 140204444672183) (lf 107214598930486)) (node (node (lf 93696104730989123407855638) (lf 1135019267961356364) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510338079) (lf 1062958374113345606) (lf 6510338079) (lf 6510338079)) (lf 9445881521099197104318) (lf 123158188548192))) (node (node (node (lf 106507) (lf 8264961087021922041886) (lf 106507) (lf 106507)) (node (lf 1630279) (lf 1144030866470584404) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 9076861010750892507148) (lf 16577781927) (lf 16577781927)) (lf 3293509)) (node (node (lf 1843359) (lf 954873083440300104) (lf 1843359) (lf 1843359)) (node (lf 8707800064226900869260) (lf 17181925384) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16443662515) (lf 3359103)) (node (node (lf 846771849111306380) (lf 1144026467081896012) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16577650887) (lf 1130511269750145062) (lf 16577650887) (lf 16577650887)) (lf 2039929) (lf 139651064365182)) (node (node (lf 1564861) (lf 864791196093300788) (lf 1564861) (lf 1564861)) (node (lf 193520556818512) (lf 1130534362313244752) (lf 193520556818512) (lf 193520556818512)) (lf 3187075) (lf 954875284275494988)))) (node (node (node (node (lf 1335435) (lf 1144037463741677664) (lf 1335435) (lf 1335435)) (node (lf 12953559213) (lf 9371900851529957670964) (lf 12953559213) (lf 12953559213)) (node (lf 1892515) (lf 140754334629998) (lf 1892515) (lf 1892515)) (lf 3211543)) (node (node (lf 11745222791) (lf 9298122870339612098590) (lf 11745222791) (lf 11745222791)) (node (lf 44535120437257) (lf 9298167931624653324364) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040960235) (lf 8707800041680603316260) (lf 16040960235) (lf 16040960235)) (lf 3359063)) (node (node (lf 99517145063557) (lf 98967724851252) (lf 99517145063557) (lf 99517145063557)) (node (lf 1071978771065159822) (lf 882790748645785614) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 139104933028053) (lf 1008895937332641822)) (node (node (lf 12282388627) (lf 963869287981432884) (lf 12282388627) (lf 12282388627)) (node (lf 1117015867253227720) (lf 138005219033144) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 1024123) (lf 139651064381566))) (node (node (node (lf 13221601413) (lf 918828892587393054) (lf 13221601413) (lf 13221601413)) (node (lf 12819226783) (lf 1135012671428460598) (lf 12819226783) (lf 12819226783)) (node (lf 6778560549) (lf 891820483057057800) (lf 6778560549) (lf 6778560549)) (lf 3195173)) (node (node (lf 3556941829) (lf 109962841096264) (lf 3556941829) (lf 3556941829)) (node (lf 1044949476249747652) (lf 85221680726024) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1135037413930401964) (lf 140753058463800) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3228003)) (node (node (lf 100616656707719) (lf 1008905284121002036) (lf 100616656707719) (lf 100616656707719)) (node (lf 5839167571) (lf 138004279394324) (lf 5839167571) (lf 5839167571)) (lf 66528440279095) (lf 112163273637964)) (node (node (lf 134153036538034) (lf 123158188638304) (lf 134153036538034) (lf 134153036538034)) (node (lf 2056395) (lf 1130537660042870852) (lf 2056395) (lf 2056395)) (lf 9445872513899808129212) (lf 1008913531129298998))) (node (node (node (lf 13356032135) (lf 1144009973467955230) (lf 13356032135) (lf 13356032135)) (node (lf 97926681115941660810297348) (lf 963880284305670216) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927719) (lf 9076536751577721241612) (lf 7449927719) (lf 7449927719)) (lf 3178809)) (node (node (lf 156134677839884) (lf 918834390816620598) (lf 156134677839884) (lf 156134677839884)) (node (lf 12249124497688531337228) (lf 138002668584968) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 909421) (lf 1153049061244076102) (lf 909421) (lf 909421)) (lf 3408249)) (node (node (lf 127554691580068) (lf 123158188621920) (lf 127554691580068) (lf 127554691580068)) (node (lf 134705007206597) (lf 137999715598372) (lf 134705007206597) (lf 134705007206597)) (lf 140204310421687) (lf 112163273670732)) (node (node (lf 1107989974220161190) (lf 1135023666007867476) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1843423) (lf 1130534361642156102) (lf 1843423) (lf 1843423)) (lf 141304359002305) (lf 138551351017539))) (node (node (node (lf 112711552835723) (lf 918839887703670814) (lf 112711552835723) (lf 112711552835723)) (node (lf 12027736550504384708614) (lf 1144031965982212182) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8121032777) (lf 8560226076996030562318) (lf 8121032777) (lf 8121032777)) (lf 3260743)) (node (node (lf 319523) (lf 954875282463555660) (lf 319523) (lf 319523)) (node (lf 14027415751) (lf 85221546573836) (lf 14027415751) (lf 14027415751)) (lf 9224480056519836713138) (lf 3506559)) (node (node (lf 8707709974640019669132) (lf 1144030865128407124) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16711868629) (lf 1130517866820010022) (lf 16711868629) (lf 16711868629)) (lf 66528306077753) (lf 12886327459)) (node (node (lf 2056381) (lf 8264961099116549947444) (lf 2056381) (lf 2056381)) (node (lf 15101305041) (lf 140754334384208) (lf 15101305041) (lf 15101305041)) (lf 3293443) (lf 1117004870861127756))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1135023667417153620) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1466539) (lf 954868686199095348) (lf 1466539) (lf 1466539)) (node (lf 17248821457) (lf 1130537662458789992) (lf 17248821457) (lf 17248821457)) (lf 3449251)) (node (node (lf 112161729912970) (lf 7822338308443889827870) (lf 112161729912970) (lf 112161729912970)) (node (lf 14430036103) (lf 1144052856703139964) (lf 14430036103) (lf 14430036103)) (node (lf 136904835670185) (lf 1044949469739221012) (lf 136904835670185) (lf 136904835670185)) (lf 3457353)) (node (node (lf 1400995) (lf 1144026466813460556) (lf 1400995) (lf 1400995)) (node (lf 16040845521) (lf 1130512367516958732) (lf 16040845521) (lf 16040845521)) (lf 68727597867061) (lf 107214061944862)) (node (node (lf 855780147877691534) (lf 1117015864433901664) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 2040023) (lf 1130537658029604902) (lf 2040023) (lf 2040023)) (lf 141303956300021) (lf 116561320198228))) (node (node (node (lf 872488965) (lf 95668787200030) (lf 872488965) (lf 872488965)) (node (lf 1564735) (lf 9150593965840568942644) (lf 1564735) (lf 1564735)) (node (lf 8929278100447367282850) (lf 891789696731021320) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391773)) (node (node (lf 122889) (lf 9372080983420424912926) (lf 122889) (lf 122889)) (node (lf 12101532530700077006856) (lf 9371954912317672259668) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 8389501005) (lf 936839987327336486) (lf 8389501005) (lf 8389501005)) (lf 3391835)) (node (node (lf 125905692565637) (lf 116559910895700) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436448841) (lf 1062934733740933134) (lf 5436448841) (lf 5436448841)) (lf 139104664461493) (lf 1134993975838007326)) (node (node (lf 64324987412501) (lf 105565331505206) (lf 64324987412501) (lf 64324987412501)) (node (lf 1810643) (lf 936856485035114564) (lf 1810643) (lf 1810643)) (lf 2056427) (lf 954870335466537012))) (node (node (node (lf 1543577607) (lf 1135001674701570078) (lf 1543577607) (lf 1543577607)) (node (lf 565315) (lf 9371864823832450269238) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 1044943972181000200) (lf 16443613413) (lf 16443613413)) (lf 3211559)) (node (node (lf 47830836371475) (lf 138550143418492) (lf 47830836371475) (lf 47830836371475)) (node (lf 13758980235) (lf 16844505096) (lf 13758980235) (lf 13758980235)) (node (lf 1648386740300103782) (lf 1153030369411907652) (lf 1648386740300103782) (lf 1648386740300103782)) (lf 3309929)) (node (node (lf 127005338427527) (lf 918834391085056054) (lf 127005338427527) (lf 127005338427527)) (node (lf 14430134419) (lf 17181925396) (lf 14430134419) (lf 14430134419)) (lf 69826975031351) (lf 138551552704636)) (node (node (lf 31339772698647) (lf 1117002670428586056) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832804045) (lf 140754334285892) (lf 14832804045) (lf 14832804045)) (lf 14093884496544902398014) (lf 109964048269379))) (node (node (node (lf 5033287691) (lf 8264952079822667284510) (lf 5033287691) (lf 5033287691)) (node (lf 117111747289221) (lf 954875284074168396) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577798375) (lf 7674737324360576057356) (lf 16577798375) (lf 16577798375)) (lf 3391803)) (node (node (lf 34636696838159) (lf 1135007172930797622) (lf 34636696838159) (lf 34636696838159)) (node (lf 114912724033677) (lf 130852286480392) (lf 114912724033677) (lf 114912724033677)) (node (lf 893033) (lf 1153055658985029712) (lf 893033) (lf 893033)) (lf 3375485)) (node (node (lf 11745468587) (lf 1117002670294368328) (lf 11745468587) (lf 11745468587)) (node (lf 12618104422856248672326) (lf 1062939682415673380) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 135805189939383) (lf 123156846370912)) (node (node (lf 66524279136309) (lf 1144031964774252630) (lf 66524279136309) (lf 66524279136309)) (node (lf 2089183) (lf 140750776918086) (lf 2089183) (lf 2089183)) (lf 141304224751809) (lf 918844288233209928)))) (node (node (node (node (lf 1335429) (lf 1135024766928781398) (lf 1335429) (lf 1335429)) (node (lf 2056363) (lf 1144019870549000244) (lf 2056363) (lf 2056363)) (node (lf 1925349) (lf 1071986464089030764) (lf 1925349) (lf 1925349)) (lf 3178761)) (node (node (lf 2080497675) (lf 9371864810638310735902) (lf 2080497675) (lf 2080497675)) (node (lf 44535120453701) (lf 9298167929425630068808) (lf 44535120453701) (lf 44535120453701)) (node (lf 9150634525732254580904) (lf 1044949469739221014) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3375437)) (node (node (lf 1315106070263537698) (lf 1135024765116842070) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 16040681615) (lf 1062934733606715404) (lf 16040681615) (lf 16040681615)) (lf 112434528969722038816768052) (lf 900806791725080606)) (node (node (lf 1071961176664227982) (lf 1144050656337707128) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16711852233) (lf 138001997414456) (lf 16711852233) (lf 16711852233)) (lf 17249018103) (lf 123156980039715))) (node (node (node (lf 1409392645) (lf 1116985077168799774) (lf 1409392645) (lf 1409392645)) (node (lf 12953575607) (lf 9372080995515052818484) (lf 12953575607) (lf 12953575607)) (node (lf 7047258181) (lf 140747017928712) (lf 7047258181) (lf 7047258181)) (lf 3522845)) (node (node (lf 5435924489) (lf 109962706878536) (lf 5435924489) (lf 5435924489)) (node (lf 14027399367) (lf 9298167937122211463254) (lf 14027399367) (lf 14027399367)) (node (lf 139104127590605) (lf 936856480001851448) (lf 139104127590605) (lf 139104127590605)) (lf 3408225)) (node (node (lf 8412526040113556504708) (lf 138550143451260) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6510223433) (lf 140754333843470) (lf 6510223433) (lf 6510223433)) (lf 9298276040563618382004) (lf 11544101027)) (node (node (lf 64324987297813) (lf 1116992774823936054) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827027) (lf 1130531062973005892) (lf 1827027) (lf 1827027)) (lf 1711436586065690684) (lf 1116999922052169780))) (node (node (node (lf 2617368583) (lf 900815593589506078) (lf 2617368583) (lf 2617368583)) (node (lf 1614019) (lf 9298122883533751631926) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 140751447654408) (lf 16443547813) (lf 16443547813)) (lf 3309867)) (node (node (lf 10256777031044682629126) (lf 900818892795478068) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 59928820162629) (lf 10402332680) (lf 59928820162629) (lf 59928820162629)) (node (lf 17114718439) (lf 1153035866970128452) (lf 17114718439) (lf 17114718439)) (lf 3457393)) (node (node (lf 8486285992611741450374) (lf 1116992774689718326) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 64327135043605) (lf 114359611818006) (lf 64327135043605) (lf 64327135043605)) (lf 136905775538359) (lf 13087654060)) (node (node (lf 65425170161703) (lf 963882482120966220) (lf 65425170161703) (lf 65425170161703)) (node (lf 1826911) (lf 1044943975603830854) (lf 1826911) (lf 1826911)) (lf 141304358887647) (lf 116561320345684))) (node (node (node (lf 13624270987) (lf 864791194616905758) (lf 13624270987) (lf 13624270987)) (node (lf 8412634141899923931268) (lf 963886881375436884) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911047) (lf 9076734909961325903884) (lf 16040911047) (lf 16040911047)) (lf 3547567)) (node (node (lf 1288081174635470862) (lf 123158188589152) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 130305886822541) (lf 135250333057032) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986913395) (lf 1153056760107286632) (lf 7986913395) (lf 7986913395)) (lf 3473789)) (node (node (lf 15772016811) (lf 1008918478260535372) (lf 15772016811) (lf 15772016811)) (node (lf 14430134471) (lf 140754334023716) (lf 14430134471) (lf 14430134471)) (lf 9150697582724241866934) (lf 136352529481848)) (node (node (lf 1007677) (lf 1135043457217167480) (lf 1007677) (lf 1007677)) (node (lf 193520556818512) (lf 1062963871671484496) (lf 193520556818512) (lf 193520556818512)) (lf 1157564759124213952) (lf 1117002671837872200)))) (node (node (node (node (lf 1335431) (lf 1135030262339436640) (lf 1335431) (lf 1335431)) (node (lf 8389107765) (lf 8265060178308352278580) (lf 8389107765) (lf 8389107765)) (node (lf 1925351) (lf 140754334613612) (lf 1925351) (lf 1925351)) (lf 3277077)) (node (node (lf 11745222795) (lf 9371900839435329765406) (lf 11745222795) (lf 11745222795)) (node (lf 44535120453641) (lf 9150548943038434689100) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449976939) (lf 7674728330355460833316) (lf 7449976939) (lf 7449976939)) (lf 3391829)) (node (node (lf 99517413531813) (lf 1144037461929738336) (lf 99517413531813) (lf 99517413531813)) (node (lf 1071978771065159878) (lf 140754333827084) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 139104664576213) (lf 954870333990141982)) (node (node (lf 12282405043) (lf 900818893198131252) (lf 12282405043) (lf 12282405043)) (node (lf 1843401) (lf 129752774836280) (lf 1843401) (lf 1843401)) (lf 16712114409) (lf 136352529498232))) (node (node (node (lf 4630683653) (lf 819749700785061918) (lf 4630683653) (lf 4630683653)) (node (lf 12819292335) (lf 963875885588070454) (lf 12819292335) (lf 12819292335)) (node (lf 7315693605) (lf 114354578456584) (lf 7315693605) (lf 7315693605)) (lf 3490079)) (node (node (lf 115460667555987) (lf 98967724818484) (lf 115460667555987) (lf 115460667555987)) (node (lf 128107132035269) (lf 9372063005305799114848) (lf 128107132035269) (lf 128107132035269)) (node (lf 1135037413930598604) (lf 1062963868517138488) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3514795)) (node (node (lf 100617059377319) (lf 918833291573428276) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027432137) (lf 138001863180308) (lf 14027432137) (lf 14027432137)) (lf 69827109511283) (lf 109962438402120)) (node (node (lf 134702322573477) (lf 112163072360524) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728715) (lf 1130534361507938372) (lf 1728715) (lf 1728715)) (lf 9445872513900345131228) (lf 900827140072210486))) (node (node (node (lf 4765048839) (lf 1008901984646594590) (lf 4765048839) (lf 4765048839)) (node (lf 1613893) (lf 9372080996614564446262) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 1152999579327774732) (lf 7047274535) (lf 7047274535)) (lf 3506485)) (node (node (lf 1302683) (lf 1116991674909655092) (lf 1302683) (lf 1302683)) (node (lf 12249124497688531386436) (lf 108862053597192) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1144045712696983726) (lf 8560226107782356140102) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3211639)) (node (node (lf 11342758052) (lf 112163072344140) (lf 11342758052) (lf 11342758052)) (node (lf 134704470319301) (lf 138005219033110) (lf 134704470319301) (lf 134704470319301)) (lf 136905775440055) (lf 12886311075)) (node (node (lf 135801968418983) (lf 1144026467216113740) (lf 135801968418983) (lf 135801968418983)) (node (lf 8523604055) (lf 1130533262130511942) (lf 8523604055) (lf 8523604055)) (lf 9408965512754617893054) (lf 123158390112352))) (node (node (node (lf 106501) (lf 9150404802561591132190) (lf 106501) (lf 106501)) (node (lf 12027664485213765386246) (lf 1008923977160851542) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15503777959) (lf 9076870017950147264524) (lf 15503777959) (lf 15503777959)) (lf 3342661)) (node (node (lf 1843393) (lf 1008916278968844360) (lf 1843393) (lf 1843393)) (node (lf 8707854109071898132620) (lf 698136016963354636) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16577880275) (lf 3383707)) (node (node (lf 1062952877763674276) (lf 1008922876307046484) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1108007568553951430) (lf 891803996086911014) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 66528440393833) (lf 107214464729140)) (node (node (lf 1548467) (lf 7379517383576880857140) (lf 1548467) (lf 1548467)) (node (lf 23623114832) (lf 1130537660848177232) (lf 23623114832) (lf 23623114832)) (lf 3195139) (lf 963882483530252364)))) (node (node (node (node (lf 1597579) (lf 1135043458626453624) (lf 1597579) (lf 1597579)) (node (lf 16980123837) (lf 8265105214304626065460) (lf 16980123837) (lf 16980123837)) (node (lf 1990891) (lf 1130538762775740532) (lf 1990891) (lf 1990891)) (lf 3277079)) (node (node (lf 11745353871) (lf 9371909846634584522782) (lf 11745353871) (lf 11745353871)) (node (lf 57729259970569) (lf 9371954907919625748556) (lf 57729259970569) (lf 57729259970569)) (node (lf 9224444023324234301610) (lf 8781587017975575740452) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3408215)) (node (node (lf 125906229469349) (lf 100067236479030) (lf 125906229469349) (lf 125906229469349)) (node (lf 1071978771065127054) (lf 891797947900542990) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 139104933028021) (lf 1008893184392585246)) (node (node (lf 16308953267) (lf 1008905284255219764) (lf 16308953267) (lf 16308953267)) (node (lf 778323) (lf 17181925432) (lf 778323) (lf 778323)) (lf 1040507) (lf 105565196410932))) (node (node (node (lf 13221798021) (lf 954857689606422558) (lf 13221798021) (lf 13221798021)) (node (lf 17114325167) (lf 7896107283534492270646) (lf 17114325167) (lf 17114325167)) (node (lf 15906709733) (lf 936856480001851400) (lf 15906709733) (lf 15906709733)) (lf 3260709)) (node (node (lf 5704425477) (lf 116559910862932) (lf 5704425477) (lf 5704425477)) (node (lf 1663051) (lf 137998238859272) (lf 1663051) (lf 1663051)) (node (lf 1135037413527748780) (lf 140753863868472) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3309923)) (node (node (lf 127005875314855) (lf 1116991675178090548) (lf 127005875314855) (lf 127005875314855)) (node (lf 14430150867) (lf 129752774836244) (lf 14430150867) (lf 14430150867)) (lf 66528440148023) (lf 116561320149076)) (node (node (lf 134152566751396) (lf 136352328171640) (lf 134152566751396) (lf 134152566751396)) (node (lf 1663131) (lf 1107993268728021060) (lf 1663131) (lf 1663131)) (lf 9335178535360133824700) (lf 1116999922186387510))) (node (node (node (lf 108862792384647) (lf 6715425577628246376478) (lf 108862792384647) (lf 108862792384647)) (node (lf 97926681115943859833552900) (lf 1008916280579457096) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986798663) (lf 891789696731381772) (lf 7986798663) (lf 7986798663)) (lf 3211577)) (node (node (lf 19059081228) (lf 954863187835650102) (lf 19059081228) (lf 19059081228)) (node (lf 112713566560397) (lf 127553751547912) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449944145) (lf 9076861042636729712710) (lf 7449944145) (lf 7449944145)) (lf 3424633)) (node (node (lf 15570641062) (lf 136352328155256) (lf 15570641062) (lf 15570641062)) (node (lf 1098999269653364932) (lf 882795697320525860) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 135805995245751) (lf 116559775957027)) (node (node (lf 135252682399922) (lf 1144030865262624852) (lf 135252682399922) (lf 135252682399922)) (node (lf 17114603743) (lf 1098987168984891462) (lf 17114603743) (lf 17114603743)) (lf 141304358969569) (lf 138551552901244))) (node (node (node (lf 112711552835717) (lf 954868684722700318) (lf 112711552835717) (lf 112711552835717)) (node (lf 14430052551) (lf 1135030264285593696) (lf 14430052551) (lf 14430052551)) (node (lf 13282196222757368004680) (lf 9076734911060837531662) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3293511)) (node (node (lf 352291) (lf 963882481718313036) (lf 352291) (lf 352291)) (node (lf 16040730827) (lf 747682759690207244) (lf 16040730827) (lf 16040730827)) (lf 2007157) (lf 3539327)) (node (node (lf 1062952877763625100) (lf 1008923975818674262) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1761493) (lf 1130531060959739942) (lf 1761493) (lf 1761493)) (lf 1693419988264583272) (lf 12886327363)) (node (node (lf 1564851) (lf 9150404814656219037748) (lf 1564851) (lf 1564851)) (node (lf 1843421) (lf 1062977065811017832) (lf 1843421) (lf 1843421)) (lf 3318163) (lf 1135019269370642508))))))
set_option maxRecDepth 524288 in
private def p22889 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x183c6f782798096018a12dc45f0a2103360668de882a70bbc13740cd9bde378c64a80a718f203340258063020a012c12484670c2a19b4340825b02a6060c64f845b04f1096e30986ab0cc6184437286730492071412d8df2819b03346f4c35d1931379e1f083c0819b03346f1cc93009237b46f7806298b31b4c6f18678819b32740668c99014e31e41898de686bb094423382b306b903360828c9d08ce03340a780a71bd231e2066c0a7015a31e462c8def193a119c0828deb0096071409b8c8b0ae20394031860f0dc6186c6fb80cc9c27012c2884e118a96109a707c4f5042507661f385d683af075c0ec82129c1b0ab424646758cda1b6a0a8c10502a117fe2ff86749c1716646524e098cf61b4a703c0fd0092369e2308da69c0b127425d4e03848e00b412e4df39bde10fc0f581a51be632840d68c849be713c46f9425b88d637bc2ba8249087e1ba464b825d04b60d2c1668e03194615e46508ca50b62375e6eb84b69c0711ac6f78249087e15d43748c9704ba0d2c6528e0119420d3c6424e0189e216c42954dff8c4e18ca6fec16f042537ee30786e30c3611a412882b305160dd46518c8b1bf6072c64a4dfb88d20944159828b1916011c1b08df981a637de05a8c849be714c41a5835b1be537d607e8463026937466e88c9e9be7097464b4df18d5e0fc26f7c029190937b630a866d0d021b4a6f5c1531bd3060c6f3c4dd193d37960048019089a0d6c1384dd59baa018a6f1c6e31bc3183c0314ddf8d56192a6d9c46d0b9a36cc20fc41f09ad3776215847e9bb711fc6ecc5111b1e1b0a6ebc41f0a55375630a866d0d0214426e9c1ad018537462e68ca484ef092413b4dcf807a02b462c4dcd89e211342134d03849e340a6e5c02d00c509ee22f836504f537266df804b0d8e371e03181e38d56184a0f0c1e103fe078a6e2c4410b2e123a32ec0fb0cb91b2607e80b5038e04d406986490c3f1b2430f41c3823a06fe0e181f7037d34e602e8d389a8b08fc6a24533856e110c244452f85860c6225fc533082214ba25ec4bf081e12f26e1c5070a1229ca6e0c31f062e01bc0504dbf88aa11fa6dec451025d36ee03480809b7313c42964db7847208f40a94cb9846e076a65bc40d081e135a26cccb51972136465b41118dc619e4288403181f600c40884db589e236ca2b8c069014115b62b684190ae13526082847502a51bfe1188d488cd71bfc0f9866f0cd5196e370865a9b6711b42e6856a82d305dc0bf8169010536c603480829b5f036c0414dad868213f26d5c10702d2008a6d4c5cd09ad369e0e481349b4b005c21346d388c614461248278822b10ec08a85110c7e1b243694da3832e084a6d0c10508e2109a6cfc6b90c1d18f631e86e50c21367635c86c29b370a8414a8ad89b33059c0c34d97973606a45a146998dc21a626cac4d501420c626c9c4270b4a13dc1e046e98572122236fc4650915181637486050d5e0fca303c6070dbd3646123825a9b1f1b8c33c4d8d875a0efc17948db8392236a6c5c0fb022116ae2ce82170b55361e2d28d869b13091c217829b04b5361e27983c08cbb06a42188035022519160f586450dc61972036c16700da0282045c3e501e1021e1f582410ba9002e043800b011536161e3826105e5178e2928517084d16f62d1823507be178c2e9846d043e0f142de849d1ae936061ef8d809b0716841e4851d0b7d36062d185e31aff08d42ea4d7d86d635ee69886349af30f2c2de4d778592169c1f384c90baa080424f4d758b4216ec2de84f1088e109a2fcc6110bef001c2fc85f69ae7168c2a585d3075e13f26b8c3f50b9235be37a86ac9adb08fc2eb4d6b888a05542464d69886204421aec37505150d5e1ab835d0781359e1f680f8830301b40c080a09acb067c1094d63832e077232fc6430cbd175e2d185d68cc31b243304273849e09ca6b0c24f020600fc011427384e60cdc1384d5f878e0f0236ac21b01f117fe2ff86d496572cb459583c09abb114401f826e9ab71aac33a46438dca18f2301c6030c8501c606d80709ab30f0c161833905e5354e08c80229a9b0c146a946319a9a18c26abc4c103191836318860d1aab1ab41fa4d53860606326a8c5a302a611c423a85d69a9f04140a94d4d8dee1ab26a5c09f1a93059c0c64d479a660fd26a2c5a307ce13542ea4d43820a11dc0a94d418bbe17842ec8a7e8c2f1b2430b4d3f89e214aa69ec5a10b7934ee37286729a7311dc0a84d378d5a1a7637b869c9a6b189c3574d339a021aba698c6070d4134be33a86ab0c8134b6079888e9a570f2c17c4d29843a3442693c6550dc218a2692c6730dca1b12691c6550dc21bb2690c1670311347e0b384b3023605da249c40d0ad51246248840d092534760ba82130216064c0d94d1b8c161bc268cc0731a2f128468846cf88da15aa304c6090d9d345637a86e69a1b085468641e583ca081c0c84d13820e04241094d1182ce05ea687c5a1044a12d42df45ad8b3a16b2686c59d0a0e16b2313c6eb0c4d342e08b822102e9342612982550781341e0cb8d0582ce08841094d03889a09c235cc6e30c8917d62fa86b90815340637586e899ff1bdc3184cfd8dfa18de35b86368deb1bdc37a4cfb80e605ea636c1f703b918b611081768c17182c3164c6b98d613746364cf980f225c267bc49f041a0f0267ac2c9062d) (ReplayFast.packedGroup 6 0x320e70b8c82887706ac21d4e198882164c2444e17814e314a70ac43d1b2110ee21d81129c17116c704c2930a210b16162849e8cbf065c0ef41eb8cbe07aa6f9cc531be60a4c01e8cd29c0b11dc0a74df398a60a3414b82931be5380601b81a9022537ee02981c7026937e6227812c9bef065c11b81de9beb08846884de7867e379a6f9cce319a6110c3554ded88ca1222675cded19d537be21e8d8b1a5e09726f6c4e119e137ae235844502a2053c0968c95025537a6228812c990b08040bd42fb88a204aa17ac2f507520bea370c46300ae1b822e0c42f0b8232126b4cd6905860e9418b46d983061b626edc23903bd374e28984269ba31ab41f94dcf845e09126e6c3f30cd21aba6e4c197037136f623a814e9abb067c6ae4db782de109a6d6cd6d1b39369e22a842f1bb536761f480f09b130b0c1784d8189e2161c3654d7f885a15f423f4c85806632126bcc43904b9162623385891bc535a616182f29aa311942464d3987d603c2163c2c700e1079611b81e499ef10fc24644c78b2e0d7a027c04f098d31b66368244993716642444c8585a23622370c6e10da51bde24285910b2e13f421343af875e0edc18c46eb8da6118c370c6810c9a04ca36cc471029d1b061d286c08c2f185c00346d188ee0a2a364c46905151b061d483188d7f0a646e4411581f6045235ec4571909186602486188d6f04146a846b58b4e33da355c24f193519960e48664863f012418f46a9849e373213dc05704f51a9e02b8d388d4b03ec6b445bd8b7a3602087c0fb021d043607d810c822703ec089425f848e097a2e2c59f0b89172e2cf85ca8b8f167c2e345c38b3e170a13ec24904f916be2ce85ae8b93167c2e4466f8b0e1b2231cc66f0c7118be337862e8d2b1adc35a466d8d6e1a522fdc66d0bf5180633686008c2b19b430a46518d5619422fec6ab0bf919fe355867e8c431aac31046938da21a4a343c6d10d0d1a1637086848cab1b8432a46698dd619a2327c6eb0c9d1a4637586908d131bdc34446598dee1962333c6d90ccd102e360840a8d1b1afc205468b8d7a102a1d1c6a907451a2635283a28cd31a9c1d142c18d1a0b02333c6890581194634582c083e719a40f9464f8cce07ca0b2c64f02c917ee3288164800f17ec00345fd8bfa001a300c601000d35c602b8df49adb04146db4d6b820636f26aec5a51b59350e21b80308da7015c369408b81ae022a692c5a11af1343e2d18d7e9a0f11ac6b5418180b2060205bc0d9016d13f62d284fc8ba3168c2e845d38b46174a2eac5a30ba9053e082814e829b04140a6412f820604ba096c103025904a608181288257040c095414b820a052a136c24f04d9127e2d3849e8b7716842dd45b98b4216e22dbc5a10b6d0a2e128828a834704240d1434984aa0d22078c0d701e116fe2d085be994708642d6426f849e09ba135c24f04d50ec61f383b0810f168c0434ca180ba350a64fc24f1ab932761e58d0e99370b9c1374c99840e08040ee417f8be214742f7417982f207e40bf4c9787520c720a9c44902a5325611b8d068c9b19b43264c9385860bda365c46d0d95322e1f18d6c990b15ec6528d9d08fd31e61db837698630fa4372c2c3062d1a5e37586968db70fa407c425d848e097209ac0fd02691b5e11182128d9717342b446c9888e380235dc4550a2119e601480628c27025c01140cd9862184c06686788d430d9c1d186a10dc21aa2263c457026501ae03583c0819b033418984c68c27184c64c467588aa3762309cc310096033414c84551b4d17066928dbe898f138464f43b189aa35b2188c311078109c602986c8819b326c70580cd19263254618804919360ec42208ca104e2328c18f8c8484e3326c21f8c9d0822325464580cd1926071c024827108d20dd42b485c11ba203f422e8497026a184c2634665809211842bc86748c470f4c6b840cd8c4630c464d827100ba322c0238c9506ba328c0e58469019a0a34128828b06c20ec42148443088210fc64b8ca1193a091c2778579000a327c1898678800b116400243b1993609c4066828d08d2122218fc1ad0af21862138c62304e10c6e18d83b1063d188e7058c9a8a1f10e41a7850e8c3307243228ca484e309c464c46138c9a19b436542718c2630c464a80cd051a326c1498157192e110c2478467194609c464546139862326c2358c790199152637b866503e5001624b85490dae1b6c372866d0d76188c205800501a509c61b2845f019a0a3464d82931bde325c12784430c26373c138461383960d6c3098ca10c3213bc2bc866d0db6152263cc293192e1ba622186e88c270d2c1ad8c85194202d46e940cd819a184c02d8c79014e30c2309c613019904ce07e81329bc713c42b44ddf887e3812309cc8b1862184c64c4d9f80c6367c69c4613992a010c6f780630c261aac3258d391926016433c4d39838e37d2066c0cd18611b8e0828d388ceb329427785490cea1932339c24f04e1186e33986e500ae3822204c6e30c35033664d8c95019a37bc234825105660d741458ca319160d8402381cb00c6183c371861b1bf1054e127803d02a5033664c80cd009610246d3cdef1ba9329607e8da6819b32942cc80cd008e322a066cdef00c603346fd8c988cf3029c63c466388361074011427b8492074413d8df51bbe19fa066c0cd1946012c12d86790dc6)) (q (ReplayFast.packedGroup 6 0x363c3698acb02aa1b6225ec12900620efc1da831703f608340858175161e3abc01882ad087e12742328ddf0972363425e82b919c7055c2464c83887e12742328ea9097112f6127846501b207ec1d682090776036c0828da10046098c25e84889627377c18b412980623abc09482ad96122b7a094c2b30252341c09482ad01b6036412881050082008a585c3db1c6d0ab658782ad025114ce101820909170d740ef42ad855a1b4421f8477091504a60188ed508d209441df80d9075a036c58581291ac20bcc2994129961e3b54585849d006210fc1df820d03f60eb40ba812905e612ea585c74d00622b6c2718ae68e9b00c4584453385662c3c21f820d01b207ec06d849d097612340ba81190206008a25ec51309fa16342dd412988d2055c6414115860a2c8a018ceaf1616045475b83bf076a00c42348320806304541068eb703f600c40ba8b0f087e04a408180d901b6094415880230232123224ac43f03f60eb42468491082e165c2cc85bb096d045606d81fb041a00c40ba8eb70406035c0508ed3031100c65878eb7022a00c40568ec916062c4c182802d160a012c149845b0a221a0430a8ea089170e1c2444129877e0ed41904115887e0b9425d84170a6500c675b8abb041a080c01881891d4a3aca018ceb7161e10fc55d8031097a12e420b8337091a036c06c8b0f087e12e4211842100460554020403195a610fc1068203006204540c48af30b622b3c56983ad07762bac094874d023a2b041af834f035a266a094c1fb041206f4094411583f608242358155091604a428f81bc80632b9c21f8ac91d4600c416684bb092a10f407d85a90066091c0fd820919c618ec5678af30b623af457581bb0bea06ac22d811515ae096415889349d7b16c457584ef15de163475e4ea39592114c235846915962b5c02b8ea319c500c621e8031087a00cc3208d5b1db2364275bced71d6d3b661468ea9891207ec1d68ea89daf0c247644ed59d5e2c2e58580ad15bd3b4e15d8d069da3083410184d70612061a767c4891d9b16645794ec386063b2c14f82991d853b2e56b829115a53ad675a829f05422e9a75acadb05362b4a5dac4e117692f662708bd89d5f3ad42708ecb1d5e2c4a765c0ad1d693b2605380ad15ed3b1e1df83b5062d3ad675a84e115cd3ad655d8eb51d8b13ac56d4ec386062e82750cea1161302b40598b089d8312746d0426f88920ad4172826e9d533754754466381b2036c3314ebf892a17d275ec43f1d593aee0078011087e08241dd8eb9893a122437b848c8a670ae40fd83ad05ca14cc6ea84bd1d5316642dd4b0f9d522c3a758c4e1181d3aa67588ea909d22b6a754ceb11d523ade55d8eb586123ace0528abc9bab11046ea4eb1815a3aa4757ceaf014e2bda757c0b306122c22590c0a716413ab615d84889d570c145f94e8b87aa3a2a754c4dd162602b45734ea786ea077a752c0db01ae0282099c46300ae04ca751c63b0d7204ca587cb0f015a2b8a3a6c0d901b61d3c3a680229d43018c053804b15ee0c145824e9f826e057a74ec3d30b3e19a274dc16d03193a66127825305e13a5e28c8527084d3a561e98e211d2735bc1f94e91883210342984e2184563882747cd3507e53a3669a83f49d1703bc744c63107e53a1e37a8cff045a39bc07784c1011a0c8263cc3e118f20c82119c233048217c2742c2c305f13a0e6648c4b0526335a740c29d0536314273fcccf18860a846684e7d87c20a1c190418f8aa60f8c2e9418b831e08040c54e7b8aa60ec273cc13703c139de2b281de9ceb04dc739cc99031139c611f85d4829b11d40a6414b80b2052a737c22d07b61722038c2cb00e1107e20c841e8cd7167c29d81950cd6171a27bc4f70691355e0468d569cdb0f9c6874e6b8b3e16745484e2187a63882691c50d1a4539a609c802285130a2418d4e678bca399628f85ba9cc7050c65c4e4787ae391a730c2170a1a16b2726c3c5044a0f7c2ed823b1a7a174c2ea84ab1c99387e1ec822d0a72387c7154e5f832e397608b81b89cb711ac2444e59887e05da72bc11702ad39560cb81bc9c470f6c711466d878a16ea16bc66d05ad394e09881d29a47085c69185ac9ca3053465084cf0635393e238814c9c9b11b46ba4e4b8dea1722724c343016d1a6e317869a9c8f14e42e34e4582ea112c0964e43843212842d74e418b6205da71fc117037538f614284269c7713fc0de4e3980b2008a71bc22d0b8e33f40774e3588da15a2719c073021605d2718c073094205ea2fdc5fb0815348e69181b49c5f081c0bb4e2d8a0a16b2715c5051945345668a85ac9c531a641a84e27846206321aac3550781075606581d49c4b151c2e34e238456388629d85c69c3f34542e3466d8cda1bc270ec53503bd383609b8186825311140944ce3887a00c2641c4431c1907ae21d81ab03d531d62208e1c98a731d46418c53061202cc67146d78a6214ac0cb86d69c3b11942c9848a9c370f7c2e94d79869e35e270bc451056a1aaa36cc0590db137ce0e381e89bd706a40864ceb88a233aa6eac597091109b601e826c99e315f401486be99d700fc3394cdf85fa334e1b9836f078131d66758c530166338c0568c75056e334c0168c83060a337c6f98cf108b6012c6ea4111822218ea15bc443056e1aae01e86aa862305546f5430d861a0c4222ec45d0265) (q (ReplayFast.packedGroup 6 0x16641ae85d295f30efc1da831d029e00f43994033807a00cc3248733029d00ce0198b13007a09445808af902522c8257cc05b16410a0e00b846904a210fc24e84d7084e0a0c58a8488806700cc013802915f2053c01e8033005600b458e8b0316bd2c760a7803d0c37036c0b98080806700f40a786490e66186c0194b0582aa04aa30dc64904ea053c022843f076a127458e84b709720b341768173163e14bc59180b316f6186c5824b2381b6035c0c1805901412c860598b20963f02cc0664b1d807a19240a780db010612d40404b1b8032369258cc337096d1bae00b8019087e0834101849d08ca109c2468489162a135c37583090272061a58ac3b5040608241dd854b0ba6386427e46eb877e0ed437584d693ef36446978d8a8dd7027418c411582e6055a030cb0f1b8e190201ec14f008a018401e800900620efc1da831705da0aec08a445b93ee1026176811588060cea01ec045007a11ac03080090062053c1df83b508b6060c18c82bb1d7500f601e814f008a04543758408822b002408a80a716351bae0048031093a119476884d508b500f6024813100c2053c022803d092a1bac589c0b317912b8e2328eba892b0024018803b05da0aec24a403d801200c401d803d051a27dc176849582ae12524fbc9f705260a745e449f797420a5c5d34115841a080c0c48ea480c30024022814f077e0ed42348061026204541598ebb02520c7222dc00f002210fc0fd83ad093a109c26b8ae3096e01fc25c4061808a0024106820308b601846a68533194101860308045001200c401d89f6961f10f470049f7801207ec104835d056606e429980b3167203345fc8b4f17221a960d481cb13ed116e022814f022a10260598b7a822b11a4004803100760ac42044061808a0024018803b00c20452204c15719ed018614e828d0d92053c2048061167110262348381887e0bb4244838106750186030829d051a1b241b080cd06ba10f45fc8b4f016a2e4470081cb0c7610240694115801200c401e80b3014e1a945d34045829e1924022828d02a6045414f8eb51d862ed208ac0450c92053c146815317560a4c08a8bce8223040c01d8022808b01143248111022b02cc053811517d504460a78bcf02222d8c01d8b128223012c5878bab005a10f405980a717d62c8c1848c0308b604446c54b1381661ccc5f54b0f829e2c2601e8b0385de36ba352c3051639011627580451606029c3524b0386260c0c59046a589c20efc1da83ad07763aac59540458c922c240228025005a00ac01484eb029e036c582808902e62cc2022c14f01b6011427580830e66020435281730cee2c3c06646a5859a2c0c58240458076002402286430d4a029c0598b1906120332022c0450cf6029c05986bb163e0c245e4404581b6035c0258049008a2ddc58f818301412c3e30186a4961319240a780b317b2012c22a84e117e61ccc012803b16d204443524b0585da0bbc5d34ae3960a2b8c6ba4b05876a080c10483bb09fa16c42e94b03885e3642571c49d1b510aa61548ae295ff351c2d74ae385ca327a095c03b025517fe158831c8a1f17fc28748af979e0a4c5d5412b889605cc095473385da36ba15bc0d901b610842118022829f2bfc5f7814f056e0aec5ff42b795c6053c57f8bef056e0abc5ea42b788aa012c3998bb1005a053c1468de100961ccc15b8bb0829f053c5d8873395fe2fbc4578648829f053c5818ae300b21cca581cb05029e2b8c0168b0316a62e045718bd50086367c5cb4b0396062b8a582cae305262f54581c14f00b61cce0538b26829f2c3c0a78bff15fe2fbc3998bd506063ac2457c03d05ce36ba399c14f17fe2bfc5f7873905ce2ec41488aff17de1ce41738bb1059a053c5ff8ae3085e115401687331b211ce610681fb01b6020c005803b02ed1cce0258671056f363c704414f95c62bfc5f78b0f056e2ec4581814f170201243998bd505261baa399caff17de083406c81fb0406082406d8251060a0c0c23481910e66008c01d8dc516ce2cfc60981c1035e22da0a7cb0315fe2fbc106820308d6053c6a68b03020a2bfc5f78b0f056e2ec45ea8293041a03640fd80db0e72008c01d8177115d2c0e57f8bef161e0adc5d88b3f16062d9c21e8b971c0218ec6c780a7164e0c141848bd5181e012c7054b0395fe2fbc15b8bb1005a036406d8103007605540118b8104a201245ea829318b1186e30d8e149603036406d810500ba008a57fc0b315c52bf61ed80ee95ef08642d74abd8196151c5aa4abb80ba38123a6c0d701f11b4e21f8017003208241dd84651d71185e1b281d11355030e30b80c28d4f3b2c56f46498c9202940538aba8c9300c43698abb15ee016c02c8b0515fe2bf458086a70c92192c33081e31602010c57c8df3005206b40318b15051a0a4c6f28b028da702b455e80ad0062016456580fd00b62b5c1248ac500862b0456780b5005e1a9c32380750bed1886310864b026912f61288316855b17642dd4129841a080c06d80d701420c4c0c4403384ea3b1a018c03100662c2456d403380622c2401982cd1d5e00c409482ad161e0efc10680d903f60ed406d8abb05a22b4c6b08175162500ce5878eaf006204a4156843f077e03641da83ad01b61d3455d8ad7097a2b246b082f315a600cc1478ec7093a12dc18c8af30b622bac21c8d910ce2) (ReplayFast.packedGroup 6 0x387453f85ed022e38425e7c5a5179d29fe70e811714fe206440b82210b4608d46a0815702c211ac4f58167013205dc68584a1087e00cc2448e09179e186c2568cf70722080a70ec11714fe08841228e1583fe06e2708c1610b2606fa706c4d50c3533f667e8e6e9c1308fc70442d385a616ba5ffc3eb04822ffa705c5650bad2c9e1108b270371382626884cb179d381608f81be9c030b0c17c8b3f19d50a2626980230c260a226f9c32d15292ec64bf83d9176137be2df8e971bd705bc24f4de1823a06e26efc23f09a2062423a8b769bb716c40df4dd788122a6a6e3c20703320474309818c9a97352c4a64ac983fe081c5644db799fa03b26d4ce1d15d5369e6758da5874e0edc17c4bd582122f52480cb2b1201367e0a28d209aaf39bc6ab8afc9afb2b2c07c4d7980e612526b9cd010c4e2c0c2d78073094237d25ecc4d517b135ae680862704422b9c58185af040e38c26b0c5a702d6084a290c221024a14840dd4d4b930e388c4214d498aaa2fe269cc5150379300e04d8c029a5f045c0ac4b5596aa2b02309c09d0c25026606c81991a09024e04c809299ef048c0df4ce382963942645cd1b194529162048a44990710244e84c598a5606f2609c207031109861e38260981f0f1c6844c03812a008a5ffc6b700b20e025fcc3e70ba52ec64a6897f1762210a5f9c20703f208345d540938126008a580c19b09f9143e2878b0097df1d9c3b5842697d7066c28a8d7297b308fc6a545538aa6322a24fc2c9093d2f560cc8022979f08846828d130336109a5b3c56316cd2f261db8316976b06245d0818c9763032c0764bab9a2636dc1094ba7807636ea5d0c05902a12e5e0cd821281d3032c07441c1964e07025c8c2131a2605ac21344bd84a612f25c0c40912012dee092817884c309841784b7787d609042eb4b6989a2109a5b3c55d084d2d8e0b582c496bf0cdc17a4b558aaa0ec25a9c62708112d3e19b8d84967f0cdc6494b3989960b12598c0cb07b203b2595c4a70b5d2c9e103817c8a9f153c2ab84269647065c6ed4b21822e058258fc3e106392c760b381768c47167c31141298b2a04a258acec31d69170614a85c096270a446d34b0f80963822584c23b1ced2c161108e3e806b00d46f5416581fe0592333c24b0ccd0b0612582c08ca3092c3284aeb87b62baa56dc22b15b52b4e1ee8ad28cdf088c3374b038432038a2a8c3e70aa114ce1e18532960300dc6bc4acb87d22b2a17dc03f05f51b4602e86d095f300fc6b54af3847e134409d8d2095df0ca41fa4407880e0cea575c22d0b8d2b9e6808e3b19452b8e111852903792b7e09b8cb895b70f5c7124ad787be08ec2e94ad385860ce418e4acf87b633fc37a80ed0396171a565c23d013e03c2564c1990c352b1673d8ac18be635124fbc3d107e51ebe6be80ec818707d40bb406580ca00bc061478387aa167c1fa86230d5a130467f86ff011a03ba399c2c30796327425a8d2b05ee05e4226803f04e614a409646eb87e61b4e6b785c68d9708dc70646c987d609042e946a58472076a337c51f0b71198e10381f7022e05da30dc189031a01a471c45d1844238bc0dd4551899e15442e8453385860ce417b449581c618bc37985ae891b01646a4445d896a349222dc4c9084d10f630680ee881301e407143bf8aa238421c0c2411a710d762238ec0856f00ac21886be85070f1c1618de68223036406d81108407111c6eb41298b62045620085ec81130cdc29740458a3a16ea01ec2e5096d00e621e8038806700f40198045055e0acc56d84eb15bd011602280330c92053c0a9803d01122b7c2048eb481131924128843f08d20224580861b19c502262348649001200ec364838106ba2bbc5648ac1158a07ec1048adb159e14cc0dc81cb03520cc41c189fc808b00cc324803d029e07ec104804515be2b14044805b06ba04a45778b05159e14cc5648ac103721a92044c64908120efc1da808915c60c72044c649081209441df820d01b20ed410180db1602061c3c180230da60c72022c033029e19242048ec4807b053c0228649081200cc762803d00662b7a01cc03913ed011601e8033029e192456b8adf008a2c2415e404588aa00cc324828d056a2b4c217814f0e66009401d8ac115920a0c6f786410c860d3c6ad86c515d611fc223857515e616c408a403d8066011415c82bb007a00cc02282b915a60aec56b8649051a053c1df83b5160a3b3404482b7062e13c457986cb06f619ba15bcacf159200e4575843b0c82356c6bc8ac0811309240198aef08be00cc15c8ad3029e19245828ac9007210f42358105051a10fc5678ecd01122bcc2d881150cee180c5878ac0822b00e421e8e1504ba0b341a58dd681132b3c5778ac901f607ec10483bb03762bac27e857909de06ac21d87af0c763afc2134045829e10fc019804508d63b3a022c14f087e011408a8009008600cc0a780db0c922b9c565815308ba2b4c01e864705da190c044817315920a0e01c843d1b150456019814f0062054c08a8495007904560a7803102a610fc01982b70cc63aa425b82ed007b2b5c56d8ad315960a3c3704033829e00cc01e8649051a054c22d404588ca1bac641848d022a00c201ec64904a200f4580804500b604a2022c033051a053c128803d16020114234843f041a0ed4101818715f2127414184d70912)))) (q (q (ReplayFast.packedGroup 6 0x93c6958765803e00440404673844616fc29385191742062409d8dee823b043c11183cb0b7e149c75d85a11af20d746f0811d0c830f2c1618b3f0ce634aa08ece410102036c109410d821e3aec11185a11af20d740d2800b0c92344c3b587690eca210c4a6898712de352c4bb853b0df22c2c313808d0122023c2ff80bb017e17f4320810d17de081c0cc8071031a04740e18db518b92fbe08782230b420d7400586491a2635e45f7810f044635e41ae876b108625344c3853b161602340de8e110a323a5c5d08c5a9d7b0f6c11680ec9d77088c2948eb9879216fa75bc22d159d3ad61168afc9d670f1c17c83b706bd39c640583e11a1139a62228441037d37f6260808d03151b3e36781889b8f11d42b74c77820e04140c44c7387c6175a038c613030e01c47344c639bd6109a62dc13b0315172e2a385ca97df169c6fe4ba1899a134c21345539d562fba0e6c6f50aa6167c1148cff0dea2bf40e6808d174215225f7c231043636ec720818c9743058c0c6410f821e15161ae895c821f35e41ae810f116212160cb8ade821f35e4118821b048a043c2f684d506ba043c5d086491162121471c835d0ed635e4118821b048a17b42d18d1301e6210c2a281bd1b8e06fa2a2c94d0452262411885a309fe328c3738cff17620f8c2eb828309e214ac08f844102c112164c48219130e322c58185050c5e25dc37985af1656128426e84e712de318c63983c70af231dc23386e91d09043e738821b1af208c412285e106ba2e844c4898b129a08ac10c810f014a3aca087c35d1312086411587650ed213044588d79034a322c58186250c5e1bd43798adb0b8a16bc4bf85430a8a139c21984a3099a134c28a85f517de18ec08f8485021e316a738c21b1af208c412285e117420d7473880a5131626244a6822b06ba0864759cddb1d632bf431986371a021bf42d784dd1cdd39c610d8d79046209142f0835d1ce222c20e6c22b07b62bac0e680ec9ce326244c5894d04322c0c312862f0dea1bcc56d85af12fe128426e84e71bd61454639848509062fba5d0c21b1af208c41ae8073174222c47208c8b09fe3aac6dd84d503192e861ae80731af208c47388eab1b76020474d84c11bb626244c58b03174239ba5cbc5a5172d3aae01d81be9ce301cc1ae84ff19153906103816d1bc20202645cc8b131138fe1ae88b09c7b06340c3847102a10ab6111851f055938e603c896e892713c4249852a9c3b0d1c1e042c9863a0c6c1648e3c8ff31fe43fd80229c2b34047164da98dea36a2708c1b9089e06f26efc53506ed376e07988429af30d74495436b8a7e0cf4065836a9ae711d42b54ba18c161bf22fcc5f900c51f5e1f58d088fab119471c435d9742045c1ae81be8f5f14fc19e85c787b21eba1aec5c701f20d743ea87d71742045c6b984ab1d2e26f409d823d1a4211940ac4d739742045c11081b90cc62e8251cc4c9147134e62b880091b61051e03884d30046051c0c84ba18b8e23ba0dbc207036e05da53fcddb02ed171e1ae85c7044229fc12281171bb6045c1108663037129fe08b82211c29171e1ae8221118608c412285dd0b4202640b380f314fe1d143a18917105a33f4309818d08e2133474b81bd037e082409285c694ff08840918e4119ed29de2ee82449473133c74b45ff80f2037a290c5ff06410d761ae81ff04423974290488384321022290c35d0a4208c44774553898239ba2a6c21901c114861ae81ff044239744614515868a153428a8b0086bb34e429087d50fae38fc1ae85a30aa6050c70845539c7e0d7426a8a7f1c7e148469c835d02ce06345d08883147208a42a98a7707b235ca5d0cd7917410d762908a811bbe220c1ed822d1a721f5c71f816714fe08843a68d73031a11c426685c7082204940bb835d037d35ce441808d01de35cc3194ddf959638fa2a9c55307c617cc7384d398a4238fc6908e1d1106135467e8a808a4329fc6bc8eab1c7e34e40a185210442091408285ed0b461d147084d399d5638fc2908221048a059c2f68bcf89aa0ec423a8bb48b8f2f3c6d04521844238fc12285e101e63aac0828a7f1a72050c29085a708423842290c19703be065c11085350a421c842e3881c9a7338fc75581671bbe0634238815102ce3ac411084cd1636066c69c4ddf844209142f080f3011a0e1c48b882d11c6242c2a38b0a9743035c0b385a31bbe32545d083809d5f0a446224eab9cae088471f82451c3a34847558eae9d6300240098221024a05dc0ba84b301053abe26a85ec99fb08b467e4eab8442091475185e1122e20b4471822919f935ce10c8d729d47065c0ed4e1d9c7e059c70e449584321252645cc8b16053a8637a8ada9cf7300c6ce4e3f844238fc46181171b92045c0b0846b1a9e045c11081b90012004c103819b0cc6342c21f8083095a2c6a73bc3a507520c82728c2c3064138fe72b88c29af3045c11081b90432081c3318d0b094235e271cc4670bad38de036857102f538c61f083168a43065c29045c7845a0f6c2e34e2f88ce15aa22dc3e70aa2116c2ea4e25935a27844f688571b6f0f641168adb019636da480c2191702346c48045218a42153a2e3c5c715ce1be26b5c2191ad5387604f81869c23325404c80db0066192401184a100fe1ce267ec167030e348404684c119fa2bf253fca7f1229350609285d094ff) (q (ReplayFast.packedGroup 6 0x8ac0ca81e70a76102431286f50cb217140e984c1026234821bec2150b42059c68f84b5193a344458e84ff00e601fc03e810b06fa33f409c813b0a06205432d87bc8a07040c0888023042606845d08c6286fb085443a88a1032a079c0d986570c16038a18ec1cd043a08c40b3810d026e1dac3658d2110ce130410a831d11160cfe19684090c56182474f815708f604642768db11a2d0c7610e8ac90ed608c409b8d2102ce1b2c2f687210e3a347c25a8c9d0796344458e8283813a0c541878ba103e704446c341cd843a08c4458810d039a28a457e8866839b08c410e88b105060c7410a823103e6228c0e686251af20e4c55241f3843a08c457e81f2863b21d457e8a52850708c410e88b1021a1dac43388a303e7261c1c9889081a3230c06889ec83ab206c40e88a5156207cc52a8ab7032a154c0ea41f3845e0cfa068c1f30242034449589bd10ae08b4086899f042a27a414189d1190601e419686250c5633fc37a86931d6a39bc5758e47011a130429a89e118f20f8413f89c506760c7415f837f05b209644ec428390ae27a41ed822d021a267c10a87950f261e3c3c882250b4212d464e837d0c4a35e44ec851705061bf431b8eb501da023c04880a501ba02f405c80070c3e140c1bf8e248a07071411780d306c20cfe28181e103be04f4103833e8a0716242b4813f02bd0cfe724817a85070b0c1e5822d0f2a1e442d08e6f15d6391c26085350a7627844d683e1067e0a0c11786b50412077409f85e286fb08b44f486f515d6391c29d89e1135a08bc6d482070412067c0bb8283023614c20f9c10d133e034449589bd10ae085409082250bce373c22e8c830c4a26b467f8b31070e278206ac3d70b95034649580d113da04344cf89e913d6215c6868987045a1b9c4ec86f51c8e0dfc4f040d193da04344cf892b137a27ac0688e25130e0df44ec40d19256215c1168121043a08543c9878f045e140c58180e100e607cc0528eb48007035400180d0959f147464e498b8c4e35e24c3cd791a3639824aec11902c12536081810502b124f61848d9c925703cc4de404587920112458c5e70489210e08c807f02f10486090892b108604744ae484392ba262c086893d042a22c44958121043e08c4567894d01e62b2442185e7130e196e29d865a959f262c3b58dda8cd733fc37a8eb51cde023433546fb877e0f2c56741e58a6a13040f2466b8982064232dc22b03ce06541ed8aeb161619ac37d808d02c6196c7298186956f29540f38ab692df25bc06e4acf895e146c2db49898476382a4bbc3cb1a4a16ec25484af1ba5244e23484269203119c0f04121824226223b5c237026e1dac31b86fd15d639bc29a84c11ce51dae75a808d1d8e1b2a3b3c5e10ba504864ae8913108604844a687670b46043449e819504521dac4c38d270a0e079c3198c8b1a462ec40398e3912ee1924141476b9256244c4218121129a36ec3b3c10d127a0654114898b1b6e25fc3b38acf1a460dfc4bb4767821a24f431286e71af234344bb837d130d048648989011256257409b822f0ece1dac086893d1d6231b44c385071a1a322c37880731c72182c3248d79024225da2b1ce7915be17346094121878e168c09b83e70762135416183c10ac615740c4818b06862fcc309826502420102636c22f0bc215546364eb190860864762898b0c4a08b458180a51d61352611d8d489d8f081c56f4bf9847615542f08bf89d8b210c49582371c7e262a761c19d15bd0d061a18341034536ee2f08d449b3f02e405e86009203244c48080f8922703cc4ae49019b761d0e48a88b101e620b410e87450e86043446a822f048a230c0b38afd122e168c2f0890112263434378860b160601cc3248d11042612cc256819f0996367c2134ebf8286061a738c1671a2205dc01d84450259392603f807d004639060ce8e489c7f33fc37a8da9040e355a57ec16718b61be43198d568bf718bc3798d0d13d1140e11686250a0633fc0478afc8a0708b410b859d0c4a18bc37a8da90de639bc0c985af0b5a13142618549094a140c2fd41f38432167431986371a0216bc65184a1034e05ec0b181f29c0b11140bc4def89b616ba6f4c4a105e936ee6dd80f91596230a6ddcdbb043a22c26ddc8c311de245411888b11a322b2c4164d19821a235410b88e318ba073468c89169af3085406080e09a4f34046934d238182348a62dc2190c4e340462d4d57845a355a68cc1671a31352e4418d1b16552cc61148b309a4f34344c34d19979e13546904c5d843218943738c5b960634642d74bef8c4e03825b4c03f1bd12cfe220852c959308c4122496f9a4e06d23b4c17b02ee00ec6fc4673803a003c0414641807606e22a9c553156e14fc55845538a76151c55644cb89962da22a2c32104fe0cea1aecba1159104360868544821f088c0de410d9af2043c086811d8bba3512086cd791c7e12141ae898b06ba35e408782231c7e08c407982450bce04342d881c31c0a04742d084a10066344c2d98641040e06642a980708c8335e408782231c7e08c407982450bce04342d881bc8aa71c843de8db71ce1047625080330462154c72087651b762e5c7608186821b0d744c5810f1d76088c2d08d7906ba04340398e390c920f2c68985bf0a4e19040088de1040e19ca086c10f1af20d7408683cb023a042410382c30ce6) (ReplayFast.packedGroup 6 0xf54312862719fe1abc07780ab07e925be1168622925730cc1488c348da71b4c1fa49179c961ab248ac1ff03ea06ea448c103112123be7558db091ab0ecc1de83169163081c0cb8bb4914b08b4464460d8c1a3ad2451c255084a106c450c56b06ed224608381769117012c5894875894200ca3d5c3470f55219e5e4837690af110422281ba905b14ec2a38a78903701e453648199a6616b20dbc221036d205e1118e970b7d1a561d286948dd70f4c375481387960bc23c9c1030f2503ae1ea860d01d51eae0cc80b68c6310244db435980b218c21aac35906a91e561108b908f2704140ab463187ce338c6de823b0bad1126224826a81db18c4076479187aa3a24076478f96ce175a2e8c125088217423a1c44b037d1c8602c8ea28df71064206852a8d2b0ea418b4659837a13c432bce1118b1194e34a83f686cf0f441b3456f884a106c2b7463d9af218ae6ff8b308c5315441f38629095235da314c9770df607d42e945fb828a134c0c545cf843e09122d5c2190c4e340458185af00e618aa2c0c14303c1151611a82448a4713442b74061805a018228dc18103ad1366031863d1b15005e00b84d9084d005600d80150141136658d801f014111760d18212868312c428d85b8867f13e40d1431d8a4606f206ac22b01a90b9e11b8e3e85bf05140f042c5843e08bc4584045843e011202fc28700bd07962398d9282c70f842a28b1e824302340f240d1844a1172038c07101f204840688bd902c5075608c81d4839b089428985ba836b089410941b18612324a0cac44b096d058e03889bc802f007400b80a081bb14fc2c0407181a2058c08e812102c6034411a821d0b5601c448a882d1a32048406881630b561d0c038c653046a0874086807114521eb43d5886713fa31741418cff142e2cc468f8a1f076213542ad86ff058a3482038c653046a0b6c10e813102ce168c10a807101ba2ad45298a9d114606540f384090452189432c83b109aa14d47298d2081bb085406e85071a1a1bc43058a45160601cc32481e7063903761418a9a80e32bcc68f80dd00e22ad40f38a5280e3347c57981670b46043462e8cff03621bc43058b0300e6192468881751a26084c2568119039a01c421341b1842a16bc68684a1114220544098a5116722cc42138aad0ab60ec206ec1670b4604343908ab501ba030455283c70362192468882130bf60d041c8835f151e1224172847d066632d20d8c819102e059c03f81b101b238320d8c3c70b46084c2fd834107220d7c16f8a8f09120b9c17785cf0666136206ec819102e059c2d180dd0c92344410984ad084e13e41d840dd94a6065440c8817042a059c2d1810d00e601fc06e86250c5233fc32a8657036a06c41f1850902161354552833f01b2186a390c1670b461c842838d0d0de2182c58180730c920c72390cc5d19fe261c4508a5115462cc41bf8aac8ca713542e245ab8242058c5ec80d082c7034411a812102c6177416dc21d0489058e46180d102420b6c0b1431d842e34740bd865509421bb42d542df878e0f0416f835e82c727ac18e82190b3a03cc10e813113d2215c4d685071a1a065411481e70dce1bb437885490caa182c0b187208c5712840bc45fb89ea14b219fc3c7042605dc170834107810b6e08682db133d0c76086899e85b7034409089eb046a087409885a3130e0a0c2fd8b0300e6192468982db040e05ac4e8879503be2d9c08d84b302f10b6e10e82350b4601cc3248d1302f605d4109811b033e274425685a307ce0afc6078802857f0f9c2138b67099e175a141c2191a95075603f8174826308d42f0824481a304c454080d1024204c448b810d145608540b38231043a0c742d088b101e62294564828314aa2adc0ca81d5153e01e4204832d0c4a18ac3148cff0d2619545988ab107c20cfc25085b300660b6c10982bf078213ee27d834703450cfe10a8b1d021606c40d980c109fe3ae455341d58462087418e88a505062954458810d14562adc1148195042a059c25a8c9d0f1e2c7427f80c1021606cc55386530a2e19641bf81d485070c7410e810d1456085440d881d02ce04dc36585c509820a0c19f8a9e850717140b386cb096a32741e58d1f163a0a0c0bd478f842a12d464e817b09fe01cc4b74721960638cc0d9431d843a2b2455c85ed021a28ac4c38393154d04c60688131063a23bc565882d0242043446a821502ce08c438e8b8103a6189238ec225096a1da464e431d826203440908915063a03e441686b58462087457e413182620c7407c468f833e0772341c137046e33f232bc8a316622aba2e5c3a5192d171609b82371a41154e1be80b1016630aa281cc81014e313a1becc71015a313a038c1f300e10c7656580d0858b059c09d8183084e12b416241f38b4a068410941cd884a00840d1413181a2048407981cd043a2b241188167021a0c742f685a102621eb43d58867144e27f467e81d30a7636dc09c86830d1e2c2c50f808d07c21bfc0f98a1700f20cb4281837d1a21140e2d084a1096216cc760803305b60d1415f83c086fb285c1f087ab0f5a08741188167163a1ce408d8213174213ec27c837f070a0ddc50d8a1104ea11f412c82a283e7347c25a8c9d07960b0c5d08d1103e62c72098c167042a0df409881d30c4a375c32d8a4483a733fc37a8d568263085443a88a11116))) (q (ReplayFast.packedGroup 6 0x9bc154cb2916d109be1378ba882532ed45d98129178d09ee0e488e482ab03f456a821108de2ba4146825b15c2137c56e802705f6114410781fd05521aac0bd40fd820616942d3825101fa109c2378155053e13845744135841e08140c488b881fb055414d829f051a2b74227844b085e091c102820b04f6010c02e8ac7159a2b94576845706062ba424b80fd15e2076c01640fd81fa13bc0e8840b0c9a04d213dc40d05160d841818305089e112c217824715ca2bb455f8ae906ea2b1c578804d0aee13bc00281cb15a1055612d815515c1096e08184451225055614e8bed051a2e5401385a5040a16842d1820b16a200a45bf81db038e23a40168c0b0f7605542ba85790a72301c470844f06fe14aa0aac5a1004e239c47286190726069446f8df90a1a301a016c5a50b4611cc2b940298dc63a9c3684027805a009c12d8bcd04f605545e980290b4e16840568b0709ce2f5c22582ed096d096e016802904f60554081803d0896096c05384e70cc9096e5928bec807f301c5d78c0b167a13bc287403d8b4e169412889c4805b13a4275802704f605542d28bd31802138c128844b1d823012014c02704f605542d385a502062b8456c825108ee109c22584e715c9009e014827b02aa009c570845515a2168c0168add007a19fc36384e71afe2b94576812915e900f60138ac7005209ec0aa802715c2015435d402d84f6055401384eb15c100a613d8155004e2b8413a81fd04160a341488d9b15aa2b740168cea804f09d413d815503fa082c0148027051a0a5c5e48ceb17da00b61ad81bd007d009e13d81550052012c2d385a5005a093c2288da1180a00f4340861500c6009c5868e17186900f6016821108a6384a016c27b02aa00a40258baf005a018c307803d1b1e012c288845f1866302a01ec04b0c1e363c01e825b181500f60258c6306c209da014c27b0b4e169422a82990052093c22882111b4211d435f86751afe00f42bd8b4b183d00f62d385a11bba13ac2708bf5007a304235fc27b0052169c2d28451049e36842708b9880532d240148c6d085e00b435f8575184a3082636c42f005a012c2d285a1089e185c35f86110aea34ec295834b15f100a614c845500961444340861500c600a459b4b49853211540258dd91691318e2d285a318c52d2621684551b7e35fc2ba8b4898c711d42b44c158b4e168427584e715ba00f45724af9885e0a7c701426f8606305201fcaf9007e083c0fe826e98bb1b845e98b25860a029c592426f9c2e09bc0bd4c59842211bc6028c59161a05cc26e8c0098b308442378c05041e07f4039817b055230d62718bec9867163c6064b579462280c0f38a60969b121c5f449138b4e169412889128ceb0a640258674969711442d285a106b614ac2ca8c2288d311a40af4b49984a2e7a594c9ed19d51eee01d8b0d01460c14592466597e20c145944617853e372a2b9c3750ae5120e14c829f174909ee105820503b60ecc1dc815f182609ec241846508d20ddc30b8c251845185e102820b03b6185c10782050312168c3dd8b49039619923ddc5a3039219964d789ab0a7226ca30bc20f040a062410581db16e62d2c30b8b8e890f2f1c1498af484f7040c105820503b6057c2228c130b4e16941d983b90422109c128837704f6165c2cc848716ae30cc62c8be90f760a4c5a68b8d177a0d9433247bb95a22b1c0e483650f7509ee1d983b904a20ddc105820503b609ec5ab8c33186a31665788be305262f0261ac5a30f7e07240e88b4a98672b345bc829316e909ee128820b040a076c146827b184a2e2c1d983b904a20ddc2d18c2303921efe3e287bb0a721efa612c5a11713168c20285ec84f72dcc5a58b8f04f62e725abc3b3077209441bb820b040a076c2d187b70fd61fcc2a38b9d1712071c5ab4c138b4a168c23385910ad52e4e5cf857b18452e0e2708bf48423169c2d28103049e114421341e58b4e083c10285a303ca13845cc84eb08de135c6a68b9283cb09442d383bd0b4a08441d983ab02062e0c0f2842708a611bc6098c1589c22eda609c42f09c211fc2bd8c1a981f13846084b838896113c607845709ce2e0a607c4e71afe30525e4cbd3175e0a4c5704bb5885e10b45de4bb18652129c57f4b9180aa0d9413e450f835a143a5c0c5a31c1110f61ea843c96730f5457f4b1f843a316a3c7c2370f1d2bf611183c51ccd1d9e11a876695bf0b0c6af46458c8a35c255cc0f310d52ade1ea83f51ade2baa369c3d30da5245610d891504890706110811703812ad61f78d3319452a9e35786271a022c0c57b80731bd10d760cd835c8c5317643144aa586b616fa022c5e700892a8e26783e7062d2a7e25785250b7d2a761168e4695370854070436b87b20daa1a0c225068103a611480e8951f161c6da4a8182de2ce252ac4cd1bd507ee1068033094207ec0bd4783845a1e0a30dcc770c35294e1ed8e868def120c37b4a518456269a0f9c0d903e52916114822d136528ae35789f6922f0f4c48b83f294530f4c1ea8830944f0e6c1c3828a9437258c74a8944942f1bd4710486788ce219a439ce2110e528461e983d507a2227a4fec2ab073927b61ad81bc93d72b9c581820719f527a61f0832093b3029c05280ab1851274605980b1184903b607683f4938b11dc21349ad928a36dc4ad499f816202ac0598c2492ef) (q (ReplayFast.packedGroup 6 0x34045818af700e6128475987e9130e14143d187ef070e1fac096871116621edc0cb81bd04421d6a096c0f30f9103f6129824f1d320bcc25080af80e61252031c24f17862f1c1fd8d0880af0d3c12f4051886e136201fc0470056018a013c57d03d50006013800116d207f4105803f056a2ca201fc03f00ae01445fb4057807e000422885a50b420d6c02b40518002009c5b481fd041638ea027caf1039204d201fc001042211440598c1509c62b842328ae880030004274803e8003013c000825b00a23002000c03f06460bc400080fd004e2e9405782bd025a2f5c0958b0705a223ca096c001174a02bc01f8323057a0bc407e8027059e23ca057c001007e009c222804f17ae136c5ee86df0b322fa2028c4eb007d013e01f832305e202ba01fc001009e00fc570825b15b100fe027803f000201445e980010639014612d804f007e03f4013820f040a014462e8b7e809f00fc2738001009e2f5c013812b160e02b456c404f804e096c0278c0102562c340568ae0809f0c0c07e8103009e303c225803d03c9013e36186b902061384608844b007a2e140278305165904a6107820500a3353455d403f8b4e1684178819500022f3412d812c806f13a46004001807e00dc0008050807f00dc00082f10b4e1684222803f096e2eca028cba909d62eba01fc001006e13a45d4403780020bc412480fd004e169c2d285a10b46040c01f803700a210d4094844504ba0b3c47989050e7a1cec4838d91084e19c4229848108ca119c48184db0946306c29b85f484bb04a42228051086a00fc01b800105e203f4013810305520bb41a5825d0cee185413c8adc85db16942d085970a550aa62d385a5075616841dc835f17ee0aa41a782ed094e2422094c051007e00041788027075616841dc8379089e0d7c1c584e517ee0d3c094438b97da301c167834f11f90de60288435007e00dc00082f1049203f401385a70b4a16842d1810306f22fb416789050e7a1cec4838d910946109c33884db08a61ae460285f51b4211b45bf8c0b0a8635c21bcc4e700a3000417885a70b4201440cac19517e1015e295859517f9014601f800105e20de41c584eb00a202bc02b8c0080a3009c16888fd069e0144603438b8b4a1684227852b0aea16542cb8c0d0b82305c013812b162d0de600082f101fa009c1d583b906be13ac1bc842b071623cc1c7890287170ecc1de8275062e0ecc1de802701fa09d41bc842b06321b64205838f071610ba205c027040a168c105840b121a246429a854703ba23921bcc37b06f223cc217c32911ed10ae2278275004e169c1de85a5076608142d1820b081614d42158741122214ec47081dd1b420c5a215c5350b4e169410285a3041614e429f874911d207746d088d48817113c2d385a1096e168c600858918a5015e0138057025602cc57242ed920a1cf447e84270a0a120448142a98b4223d447d850511f216645fe412d89ce2fb2094c909094e23f2057c5a70b42065202bc4450b4e168425b8b1080a32e6c013873d0b4e1694102820b02061114213846b08ce07745c38c1f0392237201fc03f00022cec05782f101fa009c1d583b906be113c02b8051167902be01382cf05a22d040958afa80af165c2d188f31206241c1bd88ff0b1214e45a240518b4e168427284b7168100fe00082f1167600fc2d285a100a214ac2ca8b4680a3000459d802703fa082c0de812d00762b0c0578afa807f009c0fe83ab0b42082c1dc844b089e38445a08b4306be0b3c47e89050a1a2342000c051000203f401f8af5173e11546bf86c31b1e015c5e3403f80a200fc20081290aea163c5e0888b15e104a62d085a30bd9045669b83f080a30aa40008b95175e13fc01381fd0756082c1dc81bd06be2cf40d6834f11a5000600082a905da301a000c5a3000210bc21581288003014436286c30d8e34ec6c781e300022ef4576805788aa2c3a000cd8f007e03f40008b3715aa012c33c4001889e03f42d285a100ae14ac1a5825d00021aea02bc5950b16308a028c45501fa16942d08051089e11fc2ba81150a560d2c5e38b47006e097433b861515ea012c30b405181fa11fc2ba8115184100fe01f8457022a15d415d840b08be03f40138bb500ae01445db86d908fe1b0c6c7848280a3009c26386d900a1131e4458ae880af115c15d8bb5022a15d420580fd098e13bc5cc8057170913be184805180a22c4a263cb75171a015e02b86bc890703f435d80518096014455f445788160aa46068c1d08ae139c60b4457804e04ac58b80a506122cba205c4e1007f14d415480fd181a045415d8575007e2e52176cc0d0577165408ac5a10b460452154c2bb004e11146a880fd004e083c1028d07031222f207ec28d05520bb464f80fd08160bec243440b88160a5c1498ba888172b741478ad481fb0a341768c9f01fa0aa456c8ba5053a2f3418ecbe905f7100417d42ed855203f414682ed19d60bc42018b4d05f716842d182fa85e3009c1de83ab05e604ac17842fb8b3217b2176c2a9051a009c24882a9004e0eac1dc82ed16d2131a176c1fd04160c72154c2ed01fa0a3401381fd04160aa45e442ed81fa0a34013826f16d233ac13781fd041627b2137c48315b20a4456a41559b362b7414c8bcc81fb055407e825b04de2ebc12d802718b20bea137c0fd051a0a8401381fd0416) (ReplayFast.packedGroup 6 0x3cc23f4481810e163c5bb447f8f921146128824f08a23a0c148845f853230fa22bc5990b221b22228c251049e330c0808cd688731a4c35943fd81ae0ff221bc057103d10d6120818e885f32543c0442b87e21abc3138d7907261f3a205c0570e510ff62d187d686a735e434d835287f7065c08743bd843639521d5c3cb0559043e28f810e86bf0f241af43a180ae1dc21c7c057100d0e2e19a83f486f3086c2a2434f8d5e3404730414f8fce1084209825304aa1fc425b84a7029e305c1e0431d803200446d7803085e30f14176c0570fe10b56253875c85a7015c3ef42cf8462366213cc2311a41097622f8b9083cb35e43d841c187ce1d9a0cac3e71a120f2c09ac057101d04b61ea822901d903f61e18e9880c70f7425e405780c6015c07e825104a6095412d840507f20ffc1478be517d20f0207ec24f080a0fe41ff8bc71786342202bc063051a106c20982510382015c14e828f0536312464d8c4680af07040ca812d00ae04b4031828d0836104c128824f01fa040474181350526326c627413580e62c0c31786f315ee018c146812d0826094466d85991bda137466c4101853e3aba07ec25d025a018c12880fd020218bc3798af705aa319c1498c28820304b444180fc80af093c1fb86af0c4e340409a82790a9a2c0c6518af7005e01cc21c84a105ea015c3fa86770c06350c06681010f4a045c3ae41018a0e04020e0c24f025a070466782511986018c146841b082630fc14c8c9b199107060318251049e07940e08cc504230a8461e41c184a2093c0f281c1198d0796031824f052e310c0318295052e093c62081c180c60a3420d841319350656096806303ca0a3420d841304a2093c0ca8c3f189e311414881c0832b0a3420d841304a20844147829b189206546234211851a106c2098251049e310c61e8295032a31020f2c12d00c60a3420d841304a2093c3a281e50d5e0fdc14e82970542331c0ca8cc483cb093c3138d0103ca2c0c57b807309420bd439e41e580c60a3420d841304a2093c0f28279199e330c14c81c19d0606562cc848e825b04b40ca8803049e095416781c10ff60f1c1af41c1832a070440a82d31a1a0842169c6f10c16220a167c195038216a420984250a5a069410842a9844239720e0c12d032a0e4c4014195825a0c8c031824f032a0fdc35786271a0215345818ca315ee01cc27f84a11d661d8439f81c10f4e34340d68805055202b4128824f1256166461c42a984a2093c6598cb1052630ea0cac063051a0cea080c3930ff903fe07f81010c9d04b6191806304ba0fdc3578d0115ee12843138b0300e6086471686ad19fe261c146824f06763a141d2812d032a2c7c12882530ea61dbc079821b0e0a294c0988774832b1ddc10d84210836094400c8253003e03cc0508ae7064207fc0cb84d70f2e1dec38385e11662063c3c6412d80c60864191825d07ee1abc6808e2d15ee328c3138b03025a261c07c8acb0eee03e456584a1049e0a3419d80731d0a0e9427f8195037a08843ac41958b52106c1288019049e07fc0cb8d4f032a331c6588ca9191a071c322419581f217cc2f7858f127a175a096c987064604d435783f70421018e0318195025a200c12ec987042106560ca825b880610141fc83ff17f62ff4684412d872204b2031c19507ee018c12d812d049e1abc3138d0116062bdc03984a116bd018e031825d0d5e09e63138d0116060b5457b425d832a0fda12dc19507ee018c09686af026a09e2031c063073604b2031c19504b60bb41288195049e0aa466780630b5201cc12e82cf0ffa35a42f684d50f2d0b3e0ca82d304b5097603981950552096c09682f105a60654031825b025a16a4167825c85e3093c2d4841304a2094c2128d8505ea35a429584a10982332c57b86ef0c1232bc2be84ec85530aa40ca825b05db2c0c31382d78d5e0fda169c21917622cac25383a105ad0b462828ab4855301cc168807905510b4609685a90842104c58c42a9825a0cdc0ca806304b60aa409685a9059f0e441e642a984a6093c17c87fd04bb097412fc6530de1097610c824f04aa328c71684ff06be1fd212dc195025a018c10889870722200a031c24f00c610146674195825a06541cb8219066a0e6c12e832301fa205470a825a84bb079419a825b07220e5c401425b866a0e142d48413084a0d2c295825b072e205212dc6dd049e141466a8bbd1772101412f4195825a0c8c0ca825d04b60cd407e427987221fd212dc3230712096c3fa40fd90061fec1e380fc84bb065409681350d5e1b741cd8397069616a420984250a56097419a881484bb0e5c1918219049e38b4378860b160601cc12e80fd1b1a0eac1c2825f8a0a261c19182510032004412783350f5a202c15e847b0afe14d429c853f037e20743de83110476358a12ec0210032004400f87f913ee0e143fb425b878603f2108c10d0f59079610c86271a020b4c581419585a20b3c24a41358c4e34042a6834f194504b609682830fcd04b609a8195025a0f5419c87ec832b03f41e187ed07aa04b60968710826b0654191813508061fb41f98ab503ca1abc1e386270fd20d3c2a641e5849e09541f98ab50d5e13fc313854d069e0d7c3f44135826a065612780fd07861fb455383f2826b04d43f6806388020ff403141358646093c1fb8ab50d5a1abc27f8cff0c4e))))) (q (q (q (ReplayFast.packedGroup 6 0x5da043c011046e059c0cb8c950132036c0fd864100461c8475f4063846a31ca018c20703f206e2010c011022200c200fcd3513ed00660cb8da880230084031807100221f941e98135066a0fd435786270eb21ab437a80f90b42106c212801f0fa6006456d839b07221ed42b487cf0472197c6bc87a0803f035c0108251070e0dfc1f288a30f9e35e421787a08033018c038802100221f941e98135066a0fd435686f501f2035c2d087d315b61ed400c8255073a0fec14840198042018c36d40118042006416980fd0022007c3ac822501f2021c1fe83cb0b66020c6888780826b0084169408583da038a02bc5e701a10086079808500c601c4010813500ae08c40b384510bce0cd41ca405780c601c40108135094e03f4210841b082609442128017066a015c3cd83f50bce01143578e770f0e189c1838d790eed0086031807100420214392833503b220843c1879683b3008416a8436832b08bc32f40218aea021407e80210a6a06541d881d90b8a0c741f0845683b3018c0388335010a03cc3a487830e010656010853501fa108420d841304a2094c21280f3002e06543ce853913d21e320cac0fd046a0762010c0f3032a15d4042821d00c603f411886ff02ce023412d85c505b60bc41d885ed0b420084109803309ba3062010c021002210940d18d0b0cc612d46d842f181e615d40318071083610942b5856f0bba0eb420583d507ea1ab4357837f19fe34041c780ef03da08a471687c284b703f404286ff011a08c410e824505e2177412d42f181e61d245858700832b018c03880fd032a1c1c19a8ab705e21e72228c3cf010910ae1e98aee87d3177468743a18bce19ba042c0850e610b5607e82f0825f351c68640858e9e021409783a105aa179c20d84131d590b5609780850742018c038841b082616642f68489064603f412983e7066e148416a83e9013e1abc1fa83d508150fa66808af70ee10e8611880850646018c03880fd159207e410f80f31cda0e5620584c7049f0f540e98d54825f104c008824f1592086c0978160849f015c042832300c601c474f83f70d5a1bd43b885dd0bce1dd43b78e210ea9021607e824f010a09443b28d6885e3177473640858022007c0428421082612ec17880fd0eba01e463542f180c60bc2196c6050b5d0a56107847e84230a54108406381fa100c031431d897a1efc410854710190c661e985c285e708ac311429188561e820a7cc430522312207ec14f01fa0bc619a80708307060c1788cef0af232f2178c5770afa33020c1ccbf19e615ec67640fd81fa060c3ac42918522314207ec0fd03060e84176c23509050b5616a877084b7015c3a3418381fa13540c1878083cb17740c2c23505b5060e07e84d500ae004400f879b03061774041878500f231c41848c57014e30aa0c1c5dd01a1053e07e8019880600641ff83fc81fb053c20d842109ae0bb41f4841304a2094c0f283dd078603f418c84a1030a060c0198d090b4212e42058cfd098d07960a7841b0842135c17683e9098201c40f2833504a6093c17983f70d5a1bd4737848108150796129824f05e61204263414f85da079418e83dd029e0e5c17887e7065a096a178c33308a1053e20d8413029e0a341cc8488829f101426c839505e2053a26cc41308360e5c24444bd8f7e14ec29f881088ff00040bb43cf84620b6a18ec1e500e2106c21084d705da0fa4260840b098e0bee116891683cb106c21084d705da130417d83cf07ba079403883e906390d7e7408e7e83cb0794146842108360bec1ee807105da135c20983550bce122419a845083cb108420d82fb07ba01c426b82ed07d2130419a81e486ab08c42e7431d87e61ab437a87e51cde1c32183c2231cc90bee2d0841b0842135c17683e909820c7468483c500e20cd417d81e580e203e423f81e50fe50bee20d842109ae0bb412982510632168418e8d09078a01c419a818507d2104c14680f9043e114412285e709110bb6201830705f60bb4146833b06aa01c419184c104a2094c1fb86ad0dea131c1e98a530b92089c49e840a86ab0a3420d841304a2093c1e58d091d522c5445786a685db0bec038830706460d5419d82ed07ee0f2c3568d0901ae136a1aac4210836135c26084bd09b10956129824f04aa0d541af44bd866e0c8c03881e587ee1abc31386ad19fe106c21280f307220e6c1c2847f097a1cb42b4881103ca2cc46fb87c489b3106c21084d701f208f449e42fb898201c4128824f09c60bec13780710b420bb42d084d889c7168427182ed09b30cdc26c44e384a22fa4127848684df09bc5e444db84a2094c3f98a530e21136602b8323098e1ffc1e9862307ea07b45a986ae898f015c41144bd901225bc38b44a787a60f54396448f8002083c0fe81768907087c53b43e984a2094c1f4809f0631120625a881285e710842098253049e1d9417982f5079612e223fc3d30c460fd40f6822d0d5e2d4c38a445784a209541bb43ad8646006218bce8d1af1065602b879a826b0e6c1c983870b460fb419a845700320cec18b81950e3620041d683d507e21abc3138d790f520ab409a431787a20fc43568cff09022cc423f401987ce094400c8253003e365418b44818e0a1204068840a89031764205447f88fe163c2aa8d450ef511fe1f383b10ece1e0222bc39b066a0e0422b84810612) (q (ReplayFast.packedGroup 6 0x73c0b981bf0b62059c5cb84470416341408683ed026a0264088807f052a14ac25b841711622c841c88e18852b111c118821b048a16c42c984b71642105c458413582e606fc22385b1026a16542f64289831a02a40c340118c5a049401d8010821b03dc08641cf841632541188d0502ce086c685817502460a240e780971c790a4625a85ec8513086c0b381750462082c6fa844b172e344c0dd86ff00b209e202ec05b00ba061a105c21b041600040dc401380260024041408987c209fc044427b89aa1bfa015c02b0ba509be2b0855b0051096e1ef83c50ba600ac2ea425581820d4a129c4cf099200a20e6c225039a0d0469e84ab005100ae2368d3d093a00aa128c55515ad030e0b380c31a410816328816480cb15340328b0283fb0f6c0f141eb8c4a1b9c5818af700e6128429941e3845a33fc37a8eb50b9202342608ad281db0f54076401180220d720eec0110f1d076e008879483b3004440b41cf80222f520e4c0110c51071e00882be837700445d041af8022132a0d4c0111471051e00881468323004416441598022116a0aac0111cf5054e008861282930044601414380220a22049c011012504d60088b80826700445d5412980222fca089c01116cd0446008861a81f700441df40c780220442054c0111d810186008854e809f004474b404980223932021c0111b5500fe00885e2805b00442de402b802235d2014c011084d008e0088022804f00a4013858f007d00a6024802d005600a4021806102aa0c4c02782a11705013e000847b02b2082c10281dd009e2b42021c029005600b40248043159a0a641828b788087009c014802b005a0124105820503ba02a40218ad105320c145c740a9805600b45788299060a2f8a021c401000211ec0ac857b039223942ca804280c32df41508acc8093012401f405187a61bac1f981ed10310126015802908f6009c000820f040a163c2ca8159030e22ec1078205030e000423d8159041607f40dd81dd0bd6010c0288b7316b601245c340518002082c0fe81bb0b4601445ce81cf1192230c270891680a300040e48b6d183e01260d588b68087000410581fd037616842d188cb11ce23a4471821709ce00f61e9832c805b00ac23d80290002057401381fd041606e4467803d0b2a3092014c027184a010c0158029004e000410581fd0b2a06ec015847b0092233c016826e8093165401e4043805611ec0008160805311ec000820504160584014402b8056009c2cc8c24807f16845c48026807b000401e8b5d16d606b4599403d9b2e06ac0d78b34806f2a4450a8987151500ae013800116ca2e540fe820b15c2058401580370376301c0d5843b119e18ec35c803d005a2ebc137829d02522fb2016c02d115100f65708b9516fe01246528c0b008604cc5e94037800205845708b95007e0aec5f68051006e2dfc0218135181500de39b803d088e00da01fc00116ca2b845ca8bd30152012c01f8baf00c22cf2054c03f04dd014614e803f175d010e5bf800116ca00ac5ca85a5040a168c105847316a2076c0e3856b0aea161c0f58c06807f00042d281fd0b42082c22681b90b2a14b2016c001041e07f40ba81530529009e57a8027007e01446068043005a000415b8b6e808700045b78051181a009c01f8af50152010c15b8be8815301446118c0d173e00045b78af51716381c32386430cba2d1a021cc230152010c23b8a26815301446068027007e2bd40008b6f056e2fa405481610dc502a601f8b9f00022e2c0ae827a80a3009c0288c1318450146008802700862e7c0008b6f15ea00ac2d3820b077201442cb8c21087618ec35c8e071716041423586f702a101465cf8255004e00fc00081fd0416094c0dd89ff03962d6201fcb9f0aea00fc1288c230af2094c610403f8aea2e7c00085a503fa16842d1820b181a15f45c98c210ad610340ec402795ea031c60680a9020a00fc5f4803d00022dbc5cf802b038a009c610844d178e0a7c2238c1716b2011c02840c7807e2fa402182050416122a01fc011015204145cf800116de169c10785a503fa082c01f8c0d08d6109c2208443087e215c610848702ee06ac49a403f973e00045b78af500560a642188b59007e184432181a9022502a6102820b03b5010e102820b0086076c0218af50b4e169409e805d0292050c5f48b1b0152303414c88bc81532e7c0008b6f03fa082c220844310ae308424381ab119d010e5cf8af50b4e16941d983b9008601745f48b590152308c1bb81cb06ca238451f8141090e0a6458d8443181902a602e8be915ea00045b785a50b4611d42b585910aea0adc60640438086308c054802d805a2fa2054cb8b173e118c054864b018d02a65c584630086308c5cf800116de2bd40158d5b0152308421d863b0d72031e6fd8b58815316842d1858b09263794128834b178e2be46064043973e00045b78af500562e2c0218ca50c8e190c21d8c210c96078c0e48b59007e031c5f482870151031e6f2848681532d64021800116de00ac07d820f0766081402d8b2f01e202a45fe830303221de442689ab018e023c2fe4253800216940fe85a10416094a12ac00116de16942d081a5035630842cb8b3e84a706e459f42518b4a168c71741d9837236e20d4c00116de06a45a34135840a082c29a81dd11b501a6008817b02ee01a46a940fd8042) (ReplayFast.packedGroup 6 0x17345ed42b3801e0e743e3800f082e091c126824905560acc5d6857706ce2efc1ba87d0853f08f4007824704922f7c5dd82ab073a1f1a11ec1f1007213fc20b824d048e08f41f986af0d2e0d44356869d001e09243e685250a2e0e7412987c716ee0dec29a83670fa108f627f81f1001e105c123824d07a21f441ce87c706f61f3420983510f3e1a5c0d486af07b20fdc19487ca83e3003c1ad4115801e04543f18387001e105c0f88535053e1f420f8c039082e093412586c90bb207c42ce821905b21a2435686e7047a0fd216cc00f082e0f443e841fd85b207c600787dc83df0c4c1c0403983de1c2c007c1ef082e0d741d980f30e4e00e41f1800f0e260da40e4c3f703e21aba01cc03906ba0ecc0f780f30e4e177420b824d04961c641e88dcd039207f201cc35d076607bc07987270bba027c01c8718876703cc20b824d049616746e683d106ba07bc38c809f0e460e741c2870e873b105c123824908fa0cbc1dd82a286bb07bc08a835c85b30ecc20b41f18d220b620f7c41703e20e740f783be83e3105c0f883be873b105c1ea83f30d5e189c07180a51d1509ae11280d104d6112422685b886b704543f141fd882e07f412483a313fa2f9a0e4c3c9048e1774205835b1789045620b824d0496167c1e98dcc8073107420d841700720ca408a8727073a35243e041159a920724389839d0f7100e6210841b00720452210c41d08361f44385839d1a921eca20ec41b0d9214d407987d10fba045420b832903921f2a08ac417049a092408a83668837105c1e883d5083635143c5441b813e10d4385441783fa01c220ac4ff1ca9104e12682548817087c2ee85ba88030b0c5a743fd847615742eb43e9868a2c021efc26702a90f6613f82c3066e38c2130c33704c10f5e1868376877f093412583d51b990eee1fb86850d610ed6120808a8767092c126859d1b990a861508d0c8747091c126824b178a3732061c3e701850da60fe83290e3d0a7e126824906ce34dc4fb41fd81ee07f43f183a307321f620fec3b307061f4407a870b07b20da43ee859d053e07f43ec80cb03821eca1d9c0f7071a1f321d6c47d0afd0e8e1c187d10b3e0934124824b07ae14e435042d9848e092c03c82d886d3176c6a2877e86bb03cc39541fd849a09241ae41eb83fa07aa00ec23f00390956284825486bb0d7434f8368873b093412480cb06d21a8c31c8b30872b14fc11480cb0b8d0a7e123824d049616742828e29074501860cb8e1100c2197a14cc29919a20a4c66e4299853e0a64663438f88560d7e69a810c86bb092c126866886a7086457f432d885a33c2172c2e508910c7611b8e74801f08d410f83cb001d0c561ee83390dc900ae233858d0911003e007802a8187003c0614253801e094a137c00f04dd073600781cc803b003c00e4069801e01a20eec00f03b9076600781d88393003c0e44143801e050a0ddc00f037506be00781ae8353003c0d44191801e06420acc00f02b10556007815482a7003c0a94149801e0522049c00f0125044e007811281f7003c07d4061801e0182027c00f009d012600780488623003c354403f801e00fa016c00f005900a600780288047003c01142f19c1e16ea177ce7f06be338414f8c4e85b733fc0f542d59a2a2a7209ac23f02690b4e08d8b1c857f04e404e818a853710245504295879616fa12dc441087e16da128c0b50396034a11ec4e90b5d083e114829482030a6c080420980020c420e3c3cb153d040e10081028383177c12841b5895a2d8a0a3c41d028d06461f08190831f08fc5e7418783fe22c20a1c23b038d04a620e8142820f10fc2e841058136017a081c20f0251030e10f82350057177401583e8815f0fdc6b78a9c813f08d42f0818e807314d40e0401d8bb6096a007c209001e00e400e8799020e040c10e817500e622442508494810316840da40398efa003e1048039020a003c0838103003a1f6c04080c3112205e40fa8073030e36c4581862509aa027c161831506261f8452987088103128400e87db020a041c0818735015e05d40fa8189098216ac57b86cd0de2182c58180b109da11ec4a640398412108c20a8105020e040c13c8081043a0b3c2d0848f004e05d414684b7059a0bbc1898105020608f43708b5b00722dd211ecb6100722e92084c23f042502061188108803b00742d08209044a020468981090e99020611e824301020afa11ec2d3047a1df20b1c3cb02c50b4e00e80f88593189c3578aee821b0854204401d803a0204086413587be175200ec5e9001e00740868757026a020a086c10702060afc0868756857f041c081821f02ea082215dc0731ab10ade19e8254854334cc4fb429581961eba105ceb51bfa39ba104c7930e5d04260838109043a224443a8212826b12d411288908223126c0b24081801e007404080d10ce504361128174818f15941d840878232055a02ec9d913a230b40568c54802300440fd820b046202640b3821b041219040888245037a06e408b8c75018e01740818087151e04d470881cf09aa082406b821b021a20c44748911166214fc319891915ce179c48d41cf876a0eec1bb410d951e035c08688290a76165441741358066139c604410d876a0eec35a8377026a2af408688e6826b243c086c51903750046105823102ce086c6898d05039e0044118821b048a))) (q (ReplayFast.packedGroup 6 0xbd4163c1b504d200a203ec1f51909014e06c8e1c8007014c23081d10c42000a021c04300fa008a084c5a302ce0422159c3af06ed028e6378c4d014631fa14cc6d91ac50a061408a0b1506143453842819b8628342828a0682a3068c20c8150849712cc25680288087010c01142418cae19641a2837683c73a0c080845f1985053e14c814e8087010c16341cd8a860d6a0d9c19d010105661c2833a81a715940ca400780d20264068801d000e056406983cf07da0e7450883f50d5a0ce411782dc81a700740348184800f01a404c801d043e2b2400e806901320344069815914220fb41ce88550366279c0e2822f07ea1ab400c8006836703441f6839d139e0acc4f389ab156e04b41c781cb133a31941d0851f02e624520acc0f30039034e03480990682056400e4069813200742f4806912fe01a404c801d0bce177406980f3066a28441fa89851252092c42040d381e60cd40d98985156e2102034c099003a179c2ee85e90486034c0b3801101e601a450f889915622ab410a81d30cb61894526810d0d061c7454a40698022059c2f385dd0bd2087c0e681e3096a327438e85c50d963b0c6c0858100d1078e508839d07ea1ab4357862703c60b9c432838f1111078e54c810d144907365088167039a12d4688807307161ab435786f50c4e0a0407181d3042a28920e6ca11073a0fd435682410dea22241d18aeb1531034e00e82430132179c2ee85e901e6278450881cd068621540e2838b000f1ab43578cff0c4e078c048808f0f12279c4ce8ebd153602d406980bd000d0d0e4f08a110685073616e8c9d096a278450881b710aa0d0c19a81cc8687374419cc6f513c6279c71089aa85bb2784508839d10aa0fd44e786ad0d5e1bd4313810d13c6279c4ce8e21003226aa120c6ad0d5e1bd4313810d0482289215cc03114fd0ace03c89ce82b308d40ac4281913e21cc44d41e39d6a279a0e6c3f70d5a36a44f34129826e1a3a00ec01d07d602640e68a7d01ea22041ed89bb03c618944ad82c306720f741e285a1193a12d42998d8914aa01fc03e828106ae00fc06c8128850312d4299807f14aa0f1419c8d89193a29bc6818d791412076414084d30629073600e83eb0132176c068895a803b0e2444089bb07d602644ad8a69044a059c00e8a7d11da07343418a37105a2c2c575808d0df2189c0868a09022e06fc31681b90a4e14640ff8288839b23b4112801d14fa0f142f28afd039a2824269813b0316023475a86330c4e043207dc34101f5092612c83f108720b72120ca211c4227ea11ec3e70482035c2d0823d15be01fc1a1815483e3054c0c641eb87360cea003c61f000d042e2ec81f0816312c42558028813302644c180b101ee02640588aaf13ca00445118231043a0cd448780f31592227415983d5042a0fd435686af19fe189c12680e3149e029411480ee816329ec04cc0b1013203dc4ad4099816203dc4dd80b1021603d4476888114f20a0c53481eb0df2026453e86831c4628da0f5cd0118b634341108a0882170ae453e828303d629a2058c0b1021625fa0d9c3b3130902c61f5810b125206cc0588335081502c66dd8841016226120d9c0f307d5042e1f5824913c2004450f81670462086410e890b01e6226435a828315622a542d1813115e6347c5568d0d0a0e1bb437886550c162c0c0398d290c9205d42568213021600a40c980650366079c526424987d6092416bc21d066a0b5a124c3eb01e6087442a88c10162279c098824881630f541168977160602c4052860c87d70e2407c43d983ae13e46e343c3910634d42154389959626ea131c21501c507ae07a81eb110102661e1823f0b4613541d88339062a2b4c02d847305160e245378e2b130e1bc4504860b01322c0c0a983d900e6098c6c643df8b460fac56f834304820f7a209c4b30a55102e079840b07aa2102205c84107ea1abc10c89810c4e34042d681fd1a1a1d8c27f893b077a252c114812d018a0324007843c87b3168c16183b107ce13dc1e042d798b60b5a1dfc65106b50eee31389ea8767260429d894a80c3088406b8197047235840304249866a0ecc1ea83f50d5e34042d5811704910ece44d82d71a0216ac686811710c90e8e54c8a970a76290a1cec3351be501962d28d64801f003c032437b801e17e21b4c00f1b3d001e007800686cf003c3004005801e00121aec00f0d150d6e007868c8693003c2fe4337801e17da16cc47d0b050ae62ef8d4484bf097c71542b5842e2ec2159cab3066a1e0a155cc5b0d5d0a7e0cb8ae6849b04dc2b142498492278a125c2e70d590926686899c82b30f9c0ac42478bb20d040ac423d8796327416184b5078213cc6d28c9306ae1134139800d069105662e9854b02b105fe068817f193907f63028e2c83e315440e641ef8a92064c6d44115832e2b9c37c8aeb007314d40ca400f8072045400787d88073105c01c83d1001e1f441ce83850f8d00e601c81fc839307bc5bb4039847a00e40f883eb0b46035c0078417048e0f443e8839d0f8e0dec13f87cd08261e7c11181c90f960f2c161833707b20a541e08aa3099212bc1a280288393105c19481c8848f105c126824b1b9a0a7c20b824d049637341f986ad0d3a003c124839d0f8e091c1d182ab17cd091e007839d0f8e07c4123824905662e8c15c82b517a22f2c2bb84df17c2) (q (ReplayFast.packedGroup 6 0x3cc1c28015010e38dc2b884b500d617b200ac025002a073c752848d0062094200ac0470612009401383e1002e005402c80b71cae1f547488276802b0054139857100da1064685845c802f0f840af8b21091a005a037c3850036000c1218387043a0fb40798d390c9234e419d804700d617b4037808780b2094448080b680df009c050806d1c6e01bc03281a90b66334c71880a902b501ae1f0898916121324103819f0352050a023c3e1004a011c02c825102b6219c05b4047804a09cc6e0847102b500c623380b680370dfc0358089003601ac0018387043a0fb4018802707c20b0c2f68c9d079612d4023805310863a44021813d016d00c65848087040e075200dc06b011201ac00d832300060e1c10e802507c239440ad8db308e20ddc1a2824b01e201cc01885dd193a011c65b853080630e1c6d983f70d5e189c1f08377068a000c1f685ed04a600c40838b0304c6268a035c385080e006e1c383ed00360e1402e807f00d6021c2f68c9d079612d46818d88810f0f8c4c48b0902b6067409e804280d70e1c1c28025050d011e08b82b880630f8c121821d02c2057c590811b0d6e05740a081cf0061009665081808037000c02e801b038a01cc1c28243070e08741f6833507ee1abc35886270c0e01ac023847b02e217b40b985350abe159c01580b10852046c0b480cd004a362c31f8661020e021c2bf8583035607a20b9c1e103be11ac6838207033e02c40bb417187c6159415940478c4e0174039826d004e090c10e895d02c22c840f18daf023605cc0b880650dae064402386c10b7d06463138b0280d7000c02e801b070a090c1c3821d06ea060414281df040e01ac2448d071cb101ae001805d0036090c1ba81df033e0e140ca836f06e60cd41fb86af0c4e1ab437a8073004e03cc1f6895d02c201ac08d85dd0322130413189a51cde212a043c2631341006e1c28003070e0fb40098027048609cc20c82850526119c232846b039e018c04381571cae17b404181710102006c0d14293848608744ae8161164236bc041817100361172143c3e106360ebc6d9837684ef32742f642739a9e02da0c0c469016f057c05b815682b7057c0ab84451bd9005e1bb834509f600d46b0818102b611e408d801680d70f340418daf00d50156694805502ed00c6018837684d31694125848e84a301640af423382ce08747228d28842707cc014420d81e6000a0ecc827114a10f20a6c85d05e62132073c3d501ce0fd431186af13be262c4d2414b9942052c727814d18f1072645f88c71cc222da0d8ca290b8623220d4c17b089605d20d0c0650495022e0dd8278806b0ee427d821280630d1427d8d610051000e1bf8387006200d41f680f90116000a0c1c3ed1af905562bf81cb0b0900c61c383ed006200d204ac05302a5022e06887ab07ca088404a808b03fe09040dc828702460c4a018c0f90be617c411987ab02aa048c67b80310a4e06a42d8849f04de2dda0aec5cd02b905f61cf83f28137133c129824b16f5025604a809b04421eac011812300fe33dc0dc8b27033612d42094179879607620aec1b504dd053e43f8d7910c1049e53a8d79141d04165168d79155103c66d38178819f296c6bc8a02816f11142444055807636c2023ca89021a284a01ac37f006901066ae80b0806b0fb401a80f8806f01fc1618225096a32741e58d2b1c0209a40be8531041a361a01ac38700060fb41c280270082011c06884bf006a2b2c06b82c307c200dc1b883350782015417582e905c626d40a784671c0a122202ac52f1862339c65d8c89189e336c0a4846d065a02dc670819d0dd22d5c1498cce806f03441f083770d920d1c0a48155062639442978227020a130465b832304e6188c2388489029e00da023c2c307c217cc11983cb00a60552020c385070e011c06b802707c2000c161837107820f2c1f685f300fe00d4565805505c6010408c8491029e26d202ac07f0aa5011e1f6838700060f8401a8377068a06c47488c9d0be60e9c03f8acb070a011c02a8041023212440c1814f138d015667582e502f1011e20682c305ee30c40548046806b2b2c06b800305860e14013838707c20fb4143836f06ea334c0e483cb0be212fc01a8313097e0fb40e485f1016e07fc0ce80f119420c14023c33519ce32ec6568ce919120c7c6274035870a0dd40e482c301ae009c669836f050a2b2c1c3807f058e104427e841f091207dc10382dd060a060c0ba8ceb02320bbc47c400387da0cd407c838506760e1c1f080e50006011c2f885f3006a0ed41128db102920d1c05b81a106ee081c2b085cd01621a5467a85bf02fa113c0144047870a0cec1c383611922336c02a8c89189e02d4067861f0cfa09f413b845308aa0a4c67086e9199d00d60048acb070e0e141f085f10be6089401a85cd0aca156c2b0869519ea353c05880290b7e049c6ea831102ba078c45e4035844a2b2c1c283e116ee0ddc26484cf074e0d1401480b10b7e375422681e312ba22f2001cacb01ca0e1419d838706c20a141438375039217c46488ce9000632246278cbb195a011c1288ca11b5a35b455d861d03be0254321819d004600d408c80cc85bb01fc17a82e90b950b1e03f828504960b7417a41b1874e092c03f82f51b4a06c4163433999d605e2189c14900850bd603e808a85bb092c03f83050626) (ReplayFast.packedGroup 6 0xc498822d1d2a1bac29a8195123d021e42d885905da21741e98e9507e6213435686b10dea181c0ca853506320ef427f84e10afd01fe0288d6680c31abc10d829e803308bc00c4055819604b2028c05101e62652028c0f300a226dc1958055138601fc490800300c200744d38a5101a901fe02a89c307a601444db832b137e2484001801d07de1ab435786f50c4e025472340559242021c5ff8e5711750146079805100aa270c1e9892100c2001c4d38e9315b5015602883ab1382248400383d101e101464df80d7138201544e1892100060884003807f01ce014420a8a5080ab035c4e08219137e248400383d113ee07f435789b90c4e34045818ca300aa2bda06bc9bf01ae168408389c31d2a24844d38c9d0472065c59186a50a4e146423a81da820f26fc4908007193a27dc27f86b10c0e021c5ff89a70a7e15fc45d847b1a5d03ee1e5806c80ab01cc25084ff00a9021e110808681e30cd46b58df080ff14d4591807e81d3088414f4087810e372202ac0551d65039e29c86ea81ab151c36940d3801a28aa055c3c90155033609f8c98818f155c16f405f895e05e202cc36b1af603a2023c5d9008d008e6f08022808f0d041128551008e042c0ff80591aee017c2dc4059874e12ac05885b500b213f205bc33d04a902d6283821705a902ce0918022812f025c59840ab844a16fc75d8768815306dc3b440a7844a12c416940a182ce08dc0d9400f816a003a04dc3d30c4a189c31786f50d5e1bcc7378def07e9025e31b86fd01a902560f68408812708d41268ac8810f045c110823b032e035c6b0812502262ddc14c838080d705b40354083812600ea040c20703f206f203fc82d0a7228ea037c3ed158901b62f3830680d708dc6d1405f8a2600a202ec6f507c2294c57583b71bbd01662ec80fa80ab035c1ef4053846e04a2023c3e7048d001e00180068077059c365403782a6051a018c47d04b20a9a012c033006207ea006cd010019006e10c81fc801b390c1dd40038006006c00683ce803700dc1bf8387004a0034068833507ee1abc680801b118900960068003043a091411a822701e600940468dcf070e0cd401d4025806e022416183e1000608740068dcf070e011c0128320808f083401b8003001a061410e8dcf01a20e1c1bf824503fe089c00b83230982188c65b841f0a562c140a6843d01ce04b44d9403b87ee10f4356885910ba285c4264037800603cc00680371a720e141f6833b0075010e52280ec80770cd41be4037801a0fb40ac8016804f08bc03240178a0602cc0558c2e802b02440478348801b0fb40018387002a003400b8011046208740138279036a059c1f080350e3a17b44c4818e806b059c68f81d50276084c0a9402787da000c1c38015001a005c0088167043a009c2f685a107961c740ea83e1061e0252013c4d50029005e37f82cf08e209a4008816707c209ec161837f0bda00dc1e5871d00a604e4021400d800600541188167070e08741f6805f001a019400b802700aa02c406385ec804f0054001800d02ce1b2c167801700be08741188065002203cc1c383ed04f617b42d080b103ae39c43b4837f070a101c19a83f700b2011c51486ad010e01ac18b88d6801b000c00a802700aa01bc02f823102ce0e1c1f685ed0b4202042d9821d0022059c118803507c20c341e0830f04f200ec6d8800d067e0f5a01dc09d07c200441188167043a05d40368153046607cc09d88a0804f000c00a823102ce017c1f6838700de17b404086ff059e11c410e8011006a00ec0ac802680770f842d085b301620f0427c830b06ed009e00a80030462059c02f821d002200d41f6838700de17b41f0805d002638f437f84cd01020b3c23884c101e605dc169803b041200a404184f509f20b2c013833500b2011c1fb86ad0d5e189c043810503a601fa043c57b0afa339203fc3f70d5e189c08282f310ed01762d086ff1a5216cc1e082ff00b901be001801500de017c10e810907c600440b383b109aa025c19f8385001a101c04181a906ea33d4137406f800609ec00a4017828a005a036c00d0232054202ac167043a0152035c89303a62aa202fc0330c9200c62508738804f16841e48de68037231c71588be802b0e1400180150062023401383ed07c2017c19183010036177419d8733079601fc029814903b1006e1c383ed0bda000c018805f06120c8c00a838700c6101c29a855b0ac2057412588bd118a006c1fb86af0d623404303857f09fe0dfc6a081c880bf0cd400a8031041a017c04681d880bf0cd400a803100be0e1c001849106c203cc45e801b196a312c65580ad18d2323c643857104e2016c2318cd680bf1b641ac40318006090c1f08027002a0e1c1f680310bda01ac191840705861ccc64e83cb041a01fc1bf805300be010c0a58e7d0982107c65b85310cbe14d41fb86ad0dea06c2035c335070e00c400a8491008e01641068827118a15ec55b88c8806300541c380030bba01ac20383e106fe0c8c10e83f70d5e34040e480d30f56052c02f80311ca209040cd809a80bf01fc02f804280d70cd40018059002a0e1c24880470bba23142bd83f70d5e34041bf81c901a60a1c1ba8c4d014e31fa02ccc7b014e30da023cc4b014e31f2018c3750606018a00dc47d1189005e2b381e0802b0dfc00d800304860e1c10e83ed00de)))) (q (q (ReplayFast.packedGroup 6 0x70c14a80f102060a22027c0050036060a026c2370046000201cc6f519fe074c105816f0276013c0404037847e176428f82ad01362fac1d285d50e8606ba00dc5dd00c1001601b83d507e61abc356804d000a026400d8197007208dc6d489628073065c10d8231053e36a44c8401b87aa0fcc3568cff16621abc680807b12a6254403c859f066a0d4c65182190866019a002c04d006e0f541f986ad19fe006c2ba8acb06c2145401c8d67043608c4002899105f63ad402e84c1011a0a140c682071c22040a002c3d507e61abc68086270d5a33fc2ce8ca315ee08645818ae7086601dc03a819300c6254c4a4822d0dd6245c75a8ebd0a020244002406387aa0fcc35786ad04521e4474580ff0a92031400a8110809b00dc1ea83f30d5a33fc00d83ed009a02645988dbb16aa2512026c09f00dd00e62ac8df6806f006c5658183108e086410d8acb107e1c0c141833507ee1abc3138d01053e2c0c2a68ca30b5e20dc03a834d086614042518087109208ac48b84c5077e3a72011c1371d45006e02683d507e61abc68086270d5a1bd467f80630462086c000812101321eac00d898d04322b9c5818ca30b5e081c0cd807309fe12840e181bf14aa00dc08f8028803701341ea83f30d5e340400080230036121474a80db0071008e031804d07aa0fcc3568cff0dea1abc680812101321eac00082310436046c1148e8b011a135415f8e271d36081c011400f87aa0fcc357859d043207f407f800e82430f54000821b1662046c00d8485153a253a08dc09301b62542026cacb107e211c026884480c7046c1ea83f30d5e3404031896082372b2c08d83d30096212208dc3f30d5e340441f88451c56211a08cc37f013104564a2895f1c46258a085c01502c9036e4a48e2b129d018e4ac8e2b12bd00060008acb00c628a41f986ad0dea22cc45a8e21115501ae29a857f09fe02040de819b1ae61b3a031c3ed159603e408e8acb07da1b540c1823100c617b4122406395960004031837f00d5018e565818307da1b5406d8063021613540c3410b8cb20ec206dcacb000201ae04c83d107e61ab467f8825166222aa000cacb07da065c73182370daa00046fb402181b601aa000ccb9028a39546e48e1109e200040108132820f292456d8aaa81f7245c37581211d15019e1f986ad19fe1abc11689170dd63ad475e80ff092e11642a0836306ba3734033866681e30b0c0a9828507c206ec19040df827600a206bce8f01bd018e268856100c5017e206840f00bd0356161826081a714e447440bf97de1aba04dc5d90cdd021e2f0806080ff2c0c4bd407b8d5e189c35686f51606254456d899080db081c0cd81af0311018610d8ac880970fb4560404388ea378a01cc98d1d2a254200dc991131e006c4be400f8432003a018c073080100be23e825900620a8c025827c801f0f543c8800f1d15006603d80bf01bd0036006805110960f54017899915de1ab467f80190506268a00cc00d132a014442580391662264c1628018805f003419a8039132a00bc00c805110960f541fa86af00ae268c2ce80430cd20cf41c9899a80870144006884b07aa0cd4017899507ea1abc00c80571346189c581807506a6128c10c859d00721ab467f8b31132608bc1668bf9134a08b410281ee801f003c313862f0d5e1bcc1fa84e915ed00e60068019070e2672017c00d1239006600689a100a2212c1ea891d000e26544fb86ad0d5e1acc37a86271a021a1c54e89a505da268c19a8ab505062c0c7158af709fe2664039899b09423acc1c88257132e11f405682a6801b0034028807f00720184021802f0032086c003806d022a36dc1c989a880db086411683d30b3a0cf44fb8e8b122e1bac01e8dcd0d5e11642a0849900ce189c07f8883094a0efa030c043005e00641e9821b000e0cd41fa86ad0d5e1bd456d829f1099010e017801910ba0f54003833507ea1ab40308cff166226ca017c019005e010c003822d07da36dc74589170dd602342608535032a26c403680fb03d6172a021c3d310b603ec1c3885115de21541fd86ad1d422132017c85d13e603ec1c389d713ce0fec19589b30196010a00cc019106600bc1c98926805f0f5474989311cde2bac22c822d04321d2c19a809b09860fd421e8b391606153403084a5005e02ec48f8015039900660438833125e0f542f383a100da147c07d84a1074a0ea4005833507ea24c449286ad156e01e429a801918e2294c2cd82b11245025619a8054807301fc01c800c810f24bc0228926807317841bc4019864a0922006c07f003201440068859043624b400383d507e61ab43578cff15ce2cc40cb89ae801b006403f8039000e27dc357821b001900e6028801900fe00e41ea821b010e0d2c3a58219066a0fd435686af19fe189c5738197123e08a4096800f01dd021e493804d866a097a01cc21b1066034c003400f809a003c070401980a201fc043801904360cd41fb86ad19fe24bc0038b311362397c4634019812a0bb400c89e313e236dc11686eb007226ba00cc2ed012a0f541f986ad19fe1bd400c800716622a744d981970552232200cc3d507e61ab467f8931003224a4598891e812b16841ea83ed07e61ab467f82ed012a27c417d822d0dd63ad475e84c10a6a023402e819504fe32844d789c71d6e07441978ca716e2337c17e8162812b) (q (ReplayFast.packedGroup 6 0x17a03dc2b7137101de1e8831680eb0c5c539406b801a261c4dc4069940227e4194824e80c3065c708405d87a204ba027c3d30101013610380a88063318c018403981b20282018c20707b100ae2d282f0802b0cac7468882801f006c015800f000200c41ea801515de1abc31388830071005600d8015001e00ac01883d5000225cc49b833507ea1abc3138d0104c634341c98cf8807304344a04031908e0a0c41e402b866a018400a83c90186003c00d803107aa0134022800106fe00ac027893a80570f541fa86af0c4e0134000802b015e043449f4031800220d441e838f109100ae4ba80af12e1003e00a802b023200ac0078061002a00040188391126a25a415089671b76248a018c0310056003c00a839112d625a47358001126a08541ea82cd00fd00c6007801500360e4441d402b801e00541bf802b07222592015c01b00c200541e380c3001e00044fb86ad0d5e1bd4313803100722a744a1802b12d500e600a8061078e030c022801b13ee1ab43578001001e189c03a8031906a20ec015c03104c5003e00a800f0232003c03b8015078e006c030821f038e0dfc0618069108226142dd8d3d066208b455b8517095224a41d9807b0051003e4fb86ad19fe000400d8077005601ac59882c30d62181c3578d010c4e00541e3832f001e0f9c049847d00ba086459c8b031a1a1284039800d007224ca02ec941153624bc1d8853500ba160a049c3e716620b0c1e3898d129e086459c8b03125a1284039803989aa0be454083fd04ca050a007c32f0002006c03b802b00d627dc35786270d5a1bd4049803900ea02d4007402b802a018410f81c7078e030c16189f70d62181c35986090d5e189c35686f519fe01dc146801b00020cbc04d8b3100ea2a7423e89431262254c1318073005612845528d2a805708c427684c1116a091474f802b063901d667f8b3100c2000449f876d131e253c10a8a9b04c602e42cf822d05f63ad411780bd00ea07bc261810a813720d44248845153614e423e805e80d720d40358846801f000449f800f1285024e4c68a9d132100e60008039128501fe01e84a500cd003e116800e80ef0e4c00ac01b012620fc1ea80011272018419a801512f60fd410b8b390d5a1abc251893912f634046868979042e16b431389270b3a1d7c03f80e100ee01d405c81a7013636ec4be409b99fe08b475a810b0a910056030821f01260cd400d883f07aa000449c821507ea249c35686af0c4e038407180b9017a01d404d8979002a25f42ee8ac8802b1bd467f80610126249c118801b107e1d7c2cf822d1d6a39bc7108015098625240b281ee809f0e3c4b6404d809e0132049c09f07aa024c04f80bb07aa000449f833505a200344a080bf12863a54499876b115102ee04f80c5010e0f5403080010ea2250410c859d17623a2419a800d07ea2ce435784a30c4e340458180e1194601dc03a80bb069a37340648dbb1285032675a82c101220d9a062c09f018a021e10a8086818b01842f3821f1592003204fc01b000220d403083351af200bc31388450d5e27dc1fa884107a6027c42440bf823a018204dc5e706a9021e0608086811302244fb409387e602264c586ae810f0f5405f83f28103074c6e8407b828a03ea03cc34f13ed01be5438a75130e283a036c00d1af226e2035c2a11089018e164810c80c3006c6b3405f85b201760d6857e809f0cac4ba404d800225d44a1835f07e900e61e88991025e263a00dc0f3003500de07989c2805f35e431386af02fa095200cc5090031006e56589208033079c06e400589e2148a000c1a5001a00141c9802f00320264000801b1596211c4228839043227dc10d82310d5e189c6808ae7110616b42d78197033620f427f84a1106e06fc74a811f109201b454080de8047008c53d402f86fe001200dc0050726006a011c0951479006e011801b000a0dfc4fb809880470004242802f00361ab437a8001000a008c025823f0d5e34043568cff04360dfc04c8b3112a2328c5738af709fe066c25081bf1502047c014813b00d900be35786270002006c1f6802f0436018401b80930bd900de00d86af0c4e00bc03086ad19fe00141bf8069166225444418946805f2584441895680470fb42f680610229006e002839300330014294800103862b8c0df808103fe066c0cc811f037607c2005c879114e2b6c44e400580162b2c00c8849000a006c41c40198016001400c8acb07f620dc11586eb0a8e0e1c42040199596002c4228e95106e08dc011882480170f5400283f30d5a33fc005851f006e0fec087808103fe074c4a98b31070e2612005c3d507e61ab4002804f0016013400c89ad12c50066118800100c201a401c809512a5002e00283d507e61ab4027805f00c6286c002804f07aa0fcc356806300ba0d8402f86b10c0e1acc34386af0c4e33fc11183ed04620004005803912fa1dcc4a9897504520ca400c80790bfe03b407780bb0192023c19b867b005e01bc035847d0d7625ac1bd827f184d01be0ac8c6e805f14f40e5825d005e318462f82af12d5018e0cb8237004636a445a405d87aa0fcc356805d00bf257c02f898e80bb0f541f986ad00ba254c4a2805f846200e4000405d87aa0fcc35886070d5a33fc11182291d2a03bc3c88963011a08c4000808912d611f40aa84ff00d6017c3d5822307d2) (ReplayFast.packedGroup 6 0x2c02f8007001e059c1128003141e08c401280f310da006c162806500322362005c00d0042008c0038015001e017c001816713ee1ab437a8031006a08c401481d3001500d602f89f70d5a1bd40188adb006a0a841c98a3a806b017c4fb86ad0dea00c456d8a3c8063017c4fb86ad0dea33fc0078003002a00c40148a571662002a018c05f00620a841c98015150900c600a8a8680530b5c00340238046001c11b8021001e017c0b3821d01e608544fb86af0c4e316c131807303f606a40138029009e0e3c446803500ed00a60038d29046e0f3c00a83ed053601dc0638290804300840148031000e08c4007805f02ce27dc02786ad0d5e1bd43138adb04c601cc69484b5008d00c600680210052003c02f89f70d5a1abc37a862715b600fc0254029800e0084006800f00be08940b389f70d5e189c1318073005200c201ac145011500c602f89f70d5a00541f6838f00620e4c2f84031801e00fc0038167044a08dc1e485bb1a7a145c05881450cd62b2c43e402f828a14740208d82804300340178007002a003c02f83d113ee1abc313826300e6008469484b5021a291c04a8d2c805f001c006800f00be08940b389f70d5e189c1318073005e00a669481fb035212ac0138029028a134c13c402f801e017c1e88021807e00ba00cce791c6a1712006c007002a0064006803107a60fcc35686af0dea189c10a805f04c635e456d8073020e003c01e84a11a5228d2006c01900620f4c1f986af0c4e35e40068007001e059c1e983f30d5e08dc10e804f18b603cc44a400d801e006401883d307e61abc313805f1af20854680859f000e071401082cd14e600f4651843300ce2b2c0064031803200540378007002a003c02f821d011227dc1558aaa8033008400c803500be001c04489f70d5a1abc37a862715b6098c51a80730062003a01ac05f000e00841b0803700450066010805100be00541e8803507e61ab435786b119fe189c3038b31024e00540078057020a0064079889680a3008402f8007002a0d841e883f30d5e189c0938037843e0054007816700ae327425a8e910ed20b4c6f180530a61002e079800a8043017c01083d307e61abc31386ad0dea2b6c01b804b000e003c0b383d307e61ab411881d30dea2b6c023c0f3071e21c201bc02300420f4c1f986ad000e03cc1738089071e221a011c183000d00860108022806b00540448a4a8047008c02f402180be0f441f986af0c4e005401a80f3004100d602f83d107e61abc3138015010e04345494031896a34a200dc015066a01545004007806a00dc018801d00ba011c003801b007e01444e082a1072626fa02ec3d3066a0fd4357862700d9011e1e9800700a20cd41fa86af0c4e01ea01bc015006e001a01fc01507da05fa01ac0f3000d00be00a881b14da0b24131402387a2005453a881b0182035a006c00d01d221ba006c86100f221fa003c05f006a00bc0118335000e00fc006885b00ba0e4c42c403f801e12d464e8acf09fe21644fb85390d62181c06a83ad109d00d600a800710b900be02f8007005e003442d807910a500be0038023001e327427f800d056e214a011c007002a00c4508838b0d5e189c0068023071e2142011c01500430434447400780be001c0118335045a167c00682cd07aa0fd4369843d0c461ab43578091011e130c67f8ebd06c61a241608627042a2a6c07f8368800f005401080071261008600a802f13be00844f98015001a0cd402e839313e100860118015005e277c00a833507aa0fd43568cff166226cc01086b10c0e1abc3138015008a27c410f800d001e12d464e80d509fe098c4e5807308fa23242bf853502f605ac066803e805f021c006402387aa00c40068335004616742d4821701320fd43578d010b5a16bc285802f056a019a017c00d002a0ad44eb4023866a003401883d5004600bc4e789d5015e274c4db8045062e2732017c38f0019008e00683d5002a018c4eb40219386005600a802300022f6401a401f844200840cb8dc91cc602ca00ac01f002a00bc430802317b2003a017c01501ca359a011c01f00a200d200fc035002a003c00f8bd900460e4c0354023802a003c00f8047000e0f4419a839300e9007e0078035003e008c0408015005e00c400e83d100c629aa00fc02f002a29c40078d79003e001a017c02f006a008c03f800f0103000c11e407f806a005419a83f70d5e189c0078bd900f70854318404b821a28ca017c33500be008c0078035005e327427f8015159601ea017c01507ee1abc313802e806b00546b3402f805e043453340318006003a011c023002a012a011c023002a003c001801d054226fa011c00f002a27045ec80150006221401189c107da2d5200ac00f002a2f6400a800f000608746dd83b109aa00d413c80250062042203bc167043a34a40fd81a0806b059c10e82350b460f9c13d83b109aa027413c81b5006a063c0ee851b096603f200ac00f03ca005202fc007001d0056079800f00be0874098800301320f4400a800d00f20a8410b821d046a21644e989db078e0cd41fa8b390d5a1abc2508cff0c4e2cc458189af00e63a14132817b040e05ac08981de80bf003c001809907a2003442d833500ee0fd44ee86ad0d5e1acc3588cff0c4e1a1c3038b3104c62a6c4d88bf913de0e444e4847d014a02b407582a506ca))) (q (ReplayFast.packedGroup 5 0x60188015001e00c4000802d004500060188a59006200b4531801505b600c400a80f510f600dc52d802d14c6002c5328b310002070400882190a0a38b419e86ed0de21a64305835101c6095c15d402d806200540058a650bb600b2005c031006a002a01bc031006b0e3400a400b8062005400580f510f5003e1c18a5c801700c40058a5d07060052005c031002a002c00783990021003e37c8a9c801700c452d800f0002189c0678955006a004470f8a63001626d201ac0310c4e033c1108197002a2bf45738a62801f0cf41ed803101ca005431e85471662032c04b820f140618d426080111a622bf41b68a6304ea0c54007403181ee001a008ca6101ee0042007ca59001e21ea016c02d1a8a26d2017cd8919d606e2000ca3101ee0002014ce4500f9009e00180f8804b058472d815680470a0c531400381ea03cc5658002803f007c0f181010421008629f80d2803f078c00f829d051e311a00fcc41052e331200dc4490671006646e88fd1056016448140018002290200ac00114bd00460008a8c801f18ac441400d847e386a003c00100e1000e4de8001800e2b2c0018001000e00446b3400b8b4200e400f40038016008c001400b802a000c1e1821900be0f44007859d001a002c003833515fe0fd450284a1094a1ab435786f50c4e340456d8b03194627d403984ff1c823acc1338067119a020c43040158016006a001c0290016001c0078003002a0cd43c18ab8802b00340148003000e003c10e816700be08c402280f3002a12d468880730016001c4fb804f0d5e21a4313808501cd0056005802900be003c003800301e6059c118833513ee093c010400380be0f440148007001e059c001800d001600545178335008a0fd43568cff01e621b45988a01004a327438e85170031009600580150052003c0068a2f01e621b4012805f07a2002c00a833507ea1abc3138a19081207b43568cff000e003c10e816704622cc421e8069011a009c01d85fb016202aa014c00d0016017c4fb86ad0dea006c56d89f5141a017c007800700522b2c00588608053089400382370dea059c0058aeb153a19ac29a802f1415006e00a8a0e801b003400d80238052003a006c00d07a60fcc35686f50016001c007805f0006059c56d801b0462013c01180f310d600dc42f402380be002c07980218d5a1bd456d86af0c4e21ac431885f08120b140f68e4710d1006e005800d07a60fcc35686f500be2b6c4fa800f0d5e189c0038acb029e001c11b8167009d00360058015001a28bc4a18029141d00360058015143a001c007805f00060cf40068a0f00ae00dc5168a01072a03cc436400d802a) (q (ReplayFast.packedGroup 4 0x9c0018005004e0e641c6800b0912100c20283ff04b60002005c02707320e341c1801d001a002c001813b08ca062c2068027073200945d38403003d002e0138383003a0e641c6800b001b26e44ca80b7137d002e0138399071a000c0048403080a0004053822509123a44336400180020a0425f8ce68013009c001800587060e34201815f02c21b440114003800a009c1c68003080610141ff81bf19d6005c2a988ef02563622002c02707320e0c1c688cd000a007415b88ea800b2334475850911e1000e0138003071a0e0c1cc801d080610141ff83f9006200142b688bb00121bec456826b01a21244475800f002a11bc0c58021011a0064008800b199900260028dc5115a15b400e8167001200b4006801b001e0a2c02d80130042267c051400d81a212fc110802e8013128401980090496361c170855280131284019801b0406003c11280b1051614640158009002600a2002c8bb001a001409a403187320e340188ad7115a012425f8d3f04420182018c39907060e344568035006222ea01ace91097e37146f1826b03c21b440074031846e37dc0218ea2804300844728547123100a610081f5005100061998000803709b400d402d83ee0132011cceb001d007e2028552802b11dc235800e80230c9c000400f857a007c000400b84b2) (ReplayFast.packedGroup 1 0x41cb80068003001c07b80030002009c1cc8009080610147348489004a119423581171242062c5d385528003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22889 : (runProg 6 (evenMask 217) (s22889,get4 s22889 0) p22889).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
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
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 57] [60] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h14 h24 h46 h56 h64 h76 h80 h103 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u23 := (R u56 (R u24 (R u8 Z1211 8) 24) 56)
  have u22 := (R u56 (R u24 (R u8 Z1217 8) 24) 56)
  have u20 := (R u56 (R u24 (R u8 Z1220 8) 24) 56)
  have u32 := (R u56 (R u24 (R u8 Z1221 8) 24) 56)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s22889 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4652,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1490 93),Z5597,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u108 Z2478 108),Z6656,(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3327⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z5262 u32 32),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u103 Z1797 103),(R Z5746 u32 32),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2662,(R Z7151 u64 64),Z2662,Z2662⟩,Z3651⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5385 u20 20),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u103 Z2007 103),(R Z6058 u92 92),(R u103 Z2007 103),(R u103 Z2007 103)⟩,Z2952,(R Z4192 u20 20)⟩,⟨⟨Z1186,(R Z5496 u22 22),Z1186,Z1186⟩,⟨(R u108 Z2274 108),Z6430,(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R (R Z3075 u44 44) u64 64),(R (R Z4380 u23 23) u32 32)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4728,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1531 93),Z5640,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2516 113),(R Z6708 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3428⟩,⟨⟨(R Z347 u72 72),Z5304,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1837,Z5816,Z1837,Z1837⟩,⟨Z2734,Z7543,Z2734,Z2734⟩,Z3719⟩,⟨⟨Z925,(R (R (R Z5420 u22 22) u23 23) u32 32),Z925,Z925⟩,⟨(R u103 Z2029 103),Z6138,(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z2987,Z4236⟩,⟨⟨(R u93 Z1299 93),(R Z5518 u23 23),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2303 45),Z6534,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u109 (R u93 Z3141 93) 109),(R Z4428 u32 32)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),(R Z5216 u22 22),(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨(R u93 Z1595 93),Z5667,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2550 113),(R Z6842 u68 68),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3495⟩,⟨⟨(R u14 Z478 14),(R (R Z5334 u20 20) u23 23),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R Z1894 u39 39),(R (R Z5962 u68 68) u74 74),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2787,(R (R Z7732 u64 64) u92 92),Z2787,Z2787⟩,Z3774⟩,⟨⟨Z972,(R Z5441 u22 22),Z972,Z972⟩,⟨(R u109 Z2115 109),(R Z6216 u74 74),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3011,(R Z4292 u20 20)⟩,⟨⟨(R Z1358 u74 74),(R (R Z5540 u23 23) u32 32),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u109 Z2328 109),Z6564,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3211,Z4507⟩⟩,⟨⟨⟨(R u8 Z148 8),(R Z5236 u32 32),(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1749,(R Z5714 u32 32),Z1749,Z1749⟩,⟨(R u49 Z2590 49),(R Z6984 u92 92),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3585⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R Z5357 u20 20),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨Z1960,(R Z6008 u68 68),Z1960,Z1960⟩,⟨(R u56 (R u24 Z2847 24) 56),(R Z7807 u64 64),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩,Z3861⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u92 92),(R (R Z5462 u22 22) u32 32),(R (R (R Z1041 u68 68) u88 88) u92 92),(R (R (R Z1041 u68 68) u88 88) u92 92)⟩,⟨Z2189,Z6368,Z2189,Z2189⟩,Z3042,(R Z4344 u22 22)⟩,⟨⟨(R (R Z1410 u75 75) u92 92),(R Z5572 u23 23),(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6595,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3297,(R Z4550 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4672,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1494 93),(R Z5602 u32 32),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2490 49),Z6666,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3335⟩,⟨⟨(R Z298 u78 78),Z5279,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u103 Z1810 103),Z5759,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R Z2675 u120 120),(R (R Z7271 u64 64) u74 74),(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3665⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5401 u20 20),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u103 Z2013 103),Z6070,(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z2962,(R Z4210 u32 32)⟩,⟨⟨(R Z1196 u88 88),(R Z5501 u22 22),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u108 Z2279 108),Z6444,(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3080,(R Z4397 u23 23)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5196 u20 20),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1565 29),Z5645,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2522,(R Z6723 u68 68),Z2522,Z2522⟩,Z3454⟩,⟨⟨(R u8 Z360 8),(R (R Z5314 u20 20) u22 22),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1845,Z5851,Z1845,Z1845⟩,⟨Z2768,(R Z7596 u64 64),Z2768,Z2768⟩,Z3737⟩,⟨⟨Z931,(R (R Z5425 u22 22) u23 23),Z931,Z931⟩,⟨(R u56 Z2044 56),Z6152,(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z2991,Z4248⟩,⟨⟨Z1321,(R Z5525 u23 23),Z1321,Z1321⟩,⟨(R u109 Z2315 109),Z6540,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3158,Z4448⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5221 u22 22),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5691,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2554 113),(R (R Z6855 u64 64) u68 68),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3503⟩,⟨⟨Z529,(R (R Z5339 u20 20) u23 23),Z529,Z529⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5974 u68 68),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u103 Z2827 103),Z7742,(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3823⟩,⟨⟨Z982,(R Z5447 u22 22),Z982,Z982⟩,⟨Z2133,(R Z6244 u75 75),Z2133,Z2133⟩,Z3023,(R Z4312 u20 20)⟩,⟨⟨Z1369,(R Z5549 u23 23),Z1369,Z1369⟩,⟨(R u109 Z2361 109),Z6570,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3235 u64 64),(R Z4516 u32 32)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5244,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1757,(R Z5719 u32 32),Z1757,Z1757⟩,⟨(R u113 Z2604 113),Z7010,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3595⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z5362 u20 20),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1964,(R Z6016 u68 68),Z1964,Z1964⟩,⟨(R u56 (R u24 Z2856 24) 56),(R Z7817 u64 64),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩,Z3874⟩,⟨⟨(R u93 Z1076 93),(R Z5471 u22 22),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z2211 u44 44),Z6386,(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3046,(R Z4351 u22 22)⟩,⟨⟨(R (R (R Z1434 u12 12) u20 20) u32 32),(R Z5578 u23 23),(R (R (R Z1434 u12 12) u20 20) u32 32),(R (R (R Z1434 u12 12) u20 20) u32 32)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6600 u64 64),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3306,Z4564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4692,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1498 93),Z5612,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2508 113),Z6676,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3352⟩,⟨⟨(R u8 Z305 8),Z5293,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1821,Z5788,Z1821,Z1821⟩,⟨(R Z2679 u120 120),(R (R Z7376 u64 64) u75 75),(R Z2679 u120 120),(R Z2679 u120 120)⟩,Z3672⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R Z5407 u20 20),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨(R u103 Z2021 103),Z6084,(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z2971,Z4216⟩,⟨⟨Z1200,(R Z5508 u22 22),Z1200,Z1200⟩,⟨(R u108 (R u76 Z2283 76) 108),(R Z6502 u92 92),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,(R u108 Z3086 108),(R Z4402 u23 23)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5207 u20 20),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1581 93),(R Z5653 u32 32),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2526 49),(R Z6798 u68 68),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3460⟩,⟨⟨(R u24 (R u8 Z369 8) 24),(R (R Z5322 u20 20) u22 22),(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1850,Z5856,Z1850,Z1850⟩,⟨Z2778,(R (R Z7696 u64 64) u92 92),Z2778,Z2778⟩,Z3760⟩,⟨⟨Z936,(R (R Z5430 u22 22) u23 23),Z936,Z936⟩,⟨(R u8 Z2048 8),(R Z6178 u74 74),(R u8 Z2048 8),(R u8 Z2048 8)⟩,Z2996,(R (R Z4256 u20 20) u22 22)⟩,⟨⟨Z1328,(R Z5530 u23 23),Z1328,Z1328⟩,⟨(R u109 Z2319 109),Z6550,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3195,Z4468⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5226 u23 23),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5699,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2558 113),(R (R Z6873 u64 64) u68 68),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3525⟩,⟨⟨(R Z535 u12 12),(R Z5343 u20 20),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨Z1937,(R (R Z5988 u68 68) u92 92),Z1937,Z1937⟩,⟨Z2831,(R Z7758 u64 64),Z2831,Z2831⟩,Z3830⟩,⟨⟨Z986,(R Z5452 u22 22),Z986,Z986⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z6272 u75 75),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3030,(R Z4317 u22 22)⟩,⟨⟨Z1380,(R Z5554 u23 23),Z1380,Z1380⟩,⟨(R u45 Z2383 45),Z6579,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3258,(R Z4531 u32 32)⟩⟩,⟨⟨⟨Z244,Z5249,Z244,Z244⟩,⟨Z1762,(R Z5735 u32 32),Z1762,Z1762⟩,⟨(R u113 Z2614 113),(R Z7015 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3632⟩,⟨⟨(R Z776 u75 75),(R (R Z5370 u20 20) u32 32),(R Z776 u75 75),(R Z776 u75 75)⟩,⟨Z1971,(R Z6024 u68 68),Z1971,Z1971⟩,⟨(R u113 Z2921 113),Z7844,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3878⟩,⟨⟨Z1127,(R Z5478 u22 22),Z1127,Z1127⟩,⟨(R u108 Z2218 108),(R Z6406 u92 92),(R u108 Z2218 108),(R u108 Z2218 108)⟩,Z3050,(R Z4364 u22 22)⟩,⟨⟨(R u29 Z1476 29),(R Z5585 u23 23),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),Z6612,(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,(R Z3315 u120 120),Z4584⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4704,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5624,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2512 113),Z6694,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3420⟩,⟨⟨Z343,Z5298,Z343,Z343⟩,⟨Z1828,Z5806,Z1828,Z1828⟩,⟨(R u49 Z2687 49),Z7531,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3710⟩,⟨⟨Z921,(R Z5416 u20 20),Z921,Z921⟩,⟨(R u103 Z2025 103),Z6114,(R u103 Z2025 103),(R u103 Z2025 103)⟩,Z2979,Z4231⟩,⟨⟨(R u93 Z1286 93),(R Z5512 u23 23),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z6520 u92 92),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,(R u108 Z3095 108),(R Z4414 u23 23)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5211 u22 22) u32 32),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1591 93),(R Z5658 u32 32),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2530 49),(R (R Z6833 u68 68) u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3467⟩,⟨⟨(R u14 Z465 14),(R (R Z5328 u20 20) u23 23),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u108 Z1858 108),Z5868,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z2782 u120 120),(R Z7708 u92 92),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3765⟩,⟨⟨Z968,(R Z5436 u22 22),Z968,Z968⟩,⟨(R u103 Z2058 103),(R Z6202 u74 74),(R u103 Z2058 103),(R u103 Z2058 103)⟩,Z3005,(R Z4276 u20 20)⟩,⟨⟨(R (R Z1354 u74 74) u92 92),(R (R Z5535 u23 23) u32 32),(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u109 Z2323 109),Z6558,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3206,Z4479⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5232 u23 23),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1723,(R Z5708 u32 32),Z1723,Z1723⟩,⟨(R u49 Z2586 49),Z6951,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3572⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5351 u20 20),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1946 u46 46),(R Z5996 u68 68),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u56 Z2841 56),Z7772,(R u56 Z2841 56),(R u56 Z2841 56)⟩,Z3854⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R (R Z5457 u22 22) u32 32),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u108 Z2174 108),(R (R Z6292 u64 64) u75 75),(R u108 Z2174 108),(R u108 Z2174 108)⟩,Z3035,(R (R Z4328 u22 22) u32 32)⟩,⟨⟨Z1404,(R Z5567 u23 23),Z1404,Z1404⟩,⟨(R u45 Z2395 45),Z6586,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3291,(R Z4543 u32 32)⟩⟩,⟨⟨⟨(R u14 (R u8 Z262 8) 14),Z5256,(R u14 (R u8 Z262 8) 14),(R u14 (R u8 Z262 8) 14)⟩,⟨(R Z1788 u39 39),(R Z5740 u32 32),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2626,Z7087,Z2626,Z2626⟩,Z3642⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),(R Z5379 u20 20),(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨Z1975,(R Z6034 u74 74),Z1975,Z1975⟩,(R u113 Z2934 113),Z3882⟩,⟨⟨(R Z1144 u88 88),(R Z5491 u22 22),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u108 Z2269 108),Z6416,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3056,(R Z4375 u23 23)⟩,⟨⟨(R u93 Z1486 93),Z5589,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z6622,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,Z3320,Z4602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4656,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u93 Z1491 93),(R Z5598 u32 32),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z6658,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,Z3328⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z5263 u32 32),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u103 Z1798 103),(R Z5750 u32 32),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2663,Z7165,Z2663,Z2663⟩,Z3652⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5387 u20 20),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u103 Z2009 103),Z6062,(R u103 Z2009 103),(R u103 Z2009 103)⟩,Z2953,(R Z4193 u22 22)⟩,⟨⟨Z1193,(R Z5497 u22 22),Z1193,Z1193⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6432,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,(R (R Z3077 u44 44) u64 64),(R Z4382 u23 23)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4732,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1533 93),Z5641,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2517 113),(R Z6712 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3430⟩,⟨⟨(R u8 Z354 8),Z5305,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R Z1839 u44 44),Z5844,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u56 Z2736 56),Z7544,(R u56 Z2736 56),(R u56 Z2736 56)⟩,Z3724⟩,⟨⟨Z926,(R (R Z5421 u22 22) u23 23),Z926,Z926⟩,⟨Z2030,Z6146,Z2030,Z2030⟩,Z2988,Z4243⟩,⟨⟨Z1304,(R Z5519 u23 23),Z1304,Z1304⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),Z6535,(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,(R u109 (R u93 Z3147 93) 109),Z4432⟩⟩,⟨⟨⟨Z88,(R Z5217 u22 22),Z88,Z88⟩,⟨(R u80 Z1642 80),Z5674,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2551 113),(R (R Z6847 u64 64) u68 68),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3496⟩,⟨⟨(R Z483 u12 12),(R (R Z5335 u20 20) u23 23),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5964 u68 68) u74 74),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u56 Z2789 56),Z7733,(R u56 Z2789 56),(R u56 Z2789 56)⟩,Z3793⟩,⟨⟨Z979,(R Z5442 u22 22),Z979,Z979⟩,⟨(R u109 Z2116 109),(R Z6224 u74 74),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3012,(R Z4294 u20 20)⟩,⟨⟨(R (R Z1359 u74 74) u92 92),(R (R Z5541 u23 23) u32 32),(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u109 Z2357 109),(R Z6566 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3232 u64 64),Z4508⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z5238,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1751,(R Z5715 u32 32),Z1751,Z1751⟩,⟨(R u49 Z2591 49),(R Z6988 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3586⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R Z5358 u20 20),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨Z1961,(R Z6010 u68 68),Z1961,Z1961⟩,⟨(R u56 (R u24 Z2850 24) 56),Z7810,(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩,Z3866⟩,⟨⟨Z1042,(R (R Z5463 u22 22) u32 32),Z1042,Z1042⟩,⟨Z2205,Z6378,Z2205,Z2205⟩,Z3043,(R Z4345 u22 22)⟩,⟨⟨(R (R Z1411 u75 75) u92 92),(R Z5574 u23 23),(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u109 Z2420 109),Z6596,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3300,(R Z4551 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4676,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1495 93),(R Z5605 u32 32),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2505 49),Z6668,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3337⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z5280,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1815,Z5773,Z1815,Z1815⟩,⟨(R Z2676 u120 120),(R Z7312 u75 75),(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3668⟩,⟨⟨Z883,(R Z5403 u20 20),Z883,Z883⟩,⟨(R u103 Z2015 103),Z6078,(R u103 Z2015 103),(R u103 Z2015 103)⟩,Z2964,(R Z4211 u32 32)⟩,⟨⟨(R Z1197 u88 88),(R Z5502 u22 22),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u108 Z2280 108),(R Z6448 u64 64),(R u108 Z2280 108),(R u108 Z2280 108)⟩,(R u108 Z3081 108),(R Z4399 u23 23)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5199 u20 20),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1566 29),Z5646,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2523 49),(R (R Z6730 u64 64) u68 68),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3455⟩,⟨⟨(R u24 (R u8 Z363 8) 24),(R (R Z5315 u20 20) u22 22),(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨(R u108 Z1846 108),Z5852,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2769,Z7606,Z2769,Z2769⟩,Z3756⟩,⟨⟨Z932,(R (R Z5426 u22 22) u23 23),Z932,Z932⟩,⟨(R u8 Z2045 8),Z6154,(R u8 Z2045 8),(R u8 Z2045 8)⟩,Z2993,Z4251⟩,⟨⟨Z1322,(R Z5526 u23 23),Z1322,Z1322⟩,⟨(R u109 Z2316 109),Z6546,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3180 u64 64),Z4450⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5222 u23 23),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5692,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2555 113),(R Z6857 u68 68),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3505⟩,⟨⟨Z531,(R Z5340 u20 20),Z531,Z531⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5978 u68 68),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2828,Z7745,Z2828,Z2828⟩,Z3825⟩,⟨⟨Z983,(R Z5448 u22 22),Z983,Z983⟩,⟨Z2136,(R (R Z6252 u75 75) u92 92),Z2136,Z2136⟩,Z3026,(R (R Z4313 u22 22) u23 23)⟩,⟨⟨Z1370,(R Z5550 u23 23),Z1370,Z1370⟩,⟨(R u109 Z2363 109),Z6571,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3237,(R Z4519 u32 32)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5245,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1759,(R Z5722 u32 32),Z1759,Z1759⟩,⟨(R u113 Z2605 113),Z7011,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3596⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z5366 u20 20) u32 32),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1965,(R Z6018 u68 68),Z1965,Z1965⟩,⟨(R u56 (R u24 Z2859 24) 56),Z7835,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩,Z3875⟩,⟨⟨(R u93 Z1077 93),(R Z5472 u22 22),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z2212 u44 44),Z6392,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3047,(R Z4352 u22 22)⟩,⟨⟨(R (R Z1437 u12 12) u20 20),(R Z5579 u23 23),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u109 Z2424 109),Z6606,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3309,Z4568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4698,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1499 93),Z5615,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2509 113),Z6678,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3357⟩,⟨⟨Z340,Z5295,Z340,Z340⟩,⟨Z1822,Z5801,Z1822,Z1822⟩,⟨(R Z2680 u120 120),Z7493,(R Z2680 u120 120),(R Z2680 u120 120)⟩,Z3675⟩,⟨⟨(R Z907 u20 20),(R Z5409 u20 20),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u103 Z2022 103),Z6086,(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2973,Z4219⟩,⟨⟨Z1254,(R Z5509 u23 23),Z1254,Z1254⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z6504 u92 92),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,Z3089,(R Z4403 u23 23)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5208 u22 22) u23 23),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1582 93),(R Z5654 u32 32),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2527 49),(R (R Z6829 u68 68) u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3462⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R (R Z5324 u20 20) u22 22),(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨(R u108 Z1852 108),Z5862,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2779,(R (R Z7704 u64 64) u92 92),Z2779,Z2779⟩,Z3761⟩,⟨⟨(R (R Z959 u20 20) u23 23),(R Z5431 u22 22),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨(R u56 (R u8 Z2049 8) 56),(R Z6180 u74 74),(R u56 (R u8 Z2049 8) 56),(R u56 (R u8 Z2049 8) 56)⟩,Z2998,(R (R Z4258 u20 20) u23 23)⟩,⟨⟨Z1329,(R Z5531 u23 23),Z1329,Z1329⟩,⟨(R u109 Z2320 109),Z6552,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3198,(R Z4471 u32 32)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5228 u23 23),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5700,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2575,(R Z6876 u68 68),Z2575,Z2575⟩,Z3563⟩,⟨⟨(R Z536 u12 12),(R Z5345 u20 20),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1940,(R Z5990 u68 68),Z1940,Z1940⟩,⟨(R u103 Z2832 103),Z7761,(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z3847⟩,⟨⟨Z988,(R Z5453 u22 22),Z988,Z988⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z6274 u75 75),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3031,(R Z4320 u22 22)⟩,⟨⟨Z1382,(R Z5556 u23 23),Z1382,Z1382⟩,⟨(R u45 Z2385 45),Z6580,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3260,(R Z4532 u32 32)⟩⟩,⟨⟨⟨Z247,Z5252,Z247,Z247⟩,⟨Z1763,(R Z5736 u32 32),Z1763,Z1763⟩,⟨(R u113 Z2615 113),Z7023,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3633⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z5373 u20 20),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1972,(R (R Z6026 u64 64) u68 68),Z1972,Z1972⟩,⟨(R u113 Z2927 113),(R Z7852 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3879⟩,⟨⟨Z1140,(R Z5479 u22 22),Z1140,Z1140⟩,⟨(R u108 Z2220 108),(R Z6408 u92 92),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3051,(R Z4365 u22 22)⟩,⟨⟨(R u29 (R Z1483 u13 13) 29),(R Z5586 u23 23),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z6614,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,(R Z3316 u120 120),Z4588⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4706,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1527 93),Z5633,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2513 113),Z6696,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3422⟩,⟨⟨(R u103 Z344 103),Z5300,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1830,Z5808,Z1830,Z1830⟩,⟨(R u49 Z2688 49),Z7540,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3715⟩,⟨⟨Z922,(R Z5417 u20 20),Z922,Z922⟩,⟨(R u103 Z2026 103),Z6118,(R u103 Z2026 103),(R u103 Z2026 103)⟩,Z2983,Z4232⟩,⟨⟨(R u93 Z1287 93),(R Z5514 u23 23),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u108 (R u76 Z2288 76) 108),(R Z6524 u92 92),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,(R Z3100 u92 92),(R Z4416 u23 23)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5212 u22 22),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1592 93),(R Z5660 u32 32),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2531 49),(R (R (R Z6838 u64 64) u68 68) u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3488⟩,⟨⟨(R u14 Z466 14),(R (R (R Z5329 u20 20) u23 23) u32 32),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u108 Z1861 108),(R Z5954 u68 68),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R Z2783 u120 120),(R (R Z7711 u64 64) u92 92),(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3767⟩,⟨⟨Z969,(R Z5437 u22 22),Z969,Z969⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z6204 u74 74),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,Z3006,(R Z4277 u20 20)⟩,⟨⟨(R Z1355 u92 92),(R (R Z5536 u23 23) u32 32),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2324 109),Z6559,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3207,Z4492⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5233 u23 23),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1735,(R Z5710 u32 32),Z1735,Z1735⟩,⟨(R u49 Z2587 49),Z6953,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3575⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5353 u20 20),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1948 u46 46),(R Z5998 u68 68),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u56 Z2843 56),(R Z7775 u64 64),(R u56 Z2843 56),(R u56 Z2843 56)⟩,Z3857⟩,⟨⟨(R (R Z1038 u68 68) u88 88),(R (R Z5458 u22 22) u32 32),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R u108 Z2176 108),Z6352,(R u108 Z2176 108),(R u108 Z2176 108)⟩,Z3037,(R Z4332 u22 22)⟩,⟨⟨(R (R Z1407 u75 75) u92 92),(R Z5569 u23 23),(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u45 Z2398 45),Z6587,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3293,(R Z4546 u32 32)⟩⟩,⟨⟨⟨(R u14 Z265 14),(R Z5258 u32 32),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1789,(R Z5741 u32 32),Z1789,Z1789⟩,⟨Z2628,(R Z7120 u92 92),Z2628,Z2628⟩,Z3644⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5380 u20 20),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1976,(R Z6036 u74 74),Z1976,Z1976⟩,(R u113 Z2939 113),Z3883⟩,⟨⟨(R Z1145 u88 88),(R Z5492 u22 22),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u108 Z2270 108),Z6418,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3061,(R Z4376 u23 23)⟩,⟨⟨(R u93 Z1487 93),Z5592,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u80 Z2470 80),(R Z6626 u64 64),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3323,Z4604⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4664,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u93 Z1492 93),(R Z5599 u32 32),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u108 (R u80 Z2480 80) 108),Z6660,(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,Z3331⟩,⟨⟨(R Z296 u72 72),(R Z5266 u32 32),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u103 Z1808 103),(R Z5751 u32 32),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2669,(R Z7207 u74 74),Z2669,Z2669⟩,Z3654⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5388 u20 20),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u103 Z2010 103),Z6066,(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z2958,(R Z4196 u22 22)⟩,⟨⟨Z1194,(R Z5498 u22 22),Z1194,Z1194⟩,⟨(R u108 (R u76 Z2277 76) 108),Z6436,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,(R (R Z3078 u44 44) u64 64),(R Z4388 u23 23)⟩⟩,⟨⟨⟨Z35,(R (R Z5193 u20 20) u22 22),Z35,Z35⟩,⟨(R u93 Z1535 93),Z5642,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2518 113),(R Z6713 u68 68),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3451⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z5306,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R Z1843 u44 44),Z5845,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u56 Z2745 56),(R Z7545 u64 64),(R u56 Z2745 56),(R u56 Z2745 56)⟩,Z3733⟩,⟨⟨Z927,(R (R Z5422 u22 22) u23 23),Z927,Z927⟩,⟨Z2041,Z6148,Z2041,Z2041⟩,Z2989,Z4244⟩,⟨⟨Z1307,(R Z5520 u23 23),Z1307,Z1307⟩,⟨(R u109 Z2313 109),Z6536,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u109 (R u93 Z3150 93) 109),Z4436⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5219 u22 22),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5675,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2552 113),(R Z6848 u68 68),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3498⟩,⟨⟨Z524,(R (R Z5337 u20 20) u23 23),Z524,Z524⟩,⟨(R u109 Z1905 109),(R (R Z5966 u68 68) u75 75),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2792 56),Z7735,(R u56 Z2792 56),(R u56 Z2792 56)⟩,Z3794⟩,⟨⟨Z980,(R (R Z5443 u22 22) u32 32),Z980,Z980⟩,⟨(R u109 Z2121 109),(R Z6228 u74 74),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3017,(R Z4296 u20 20)⟩,⟨⟨Z1360,(R Z5546 u23 23),Z1360,Z1360⟩,⟨(R u109 Z2358 109),(R Z6567 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3233 u64 64),Z4512⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5241,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1755,(R Z5716 u32 32),Z1755,Z1755⟩,⟨(R u113 Z2602 113),(R (R Z6991 u64 64) u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3589⟩,⟨⟨Z724,(R Z5360 u20 20),Z724,Z724⟩,⟨Z1962,(R Z6012 u68 68),Z1962,Z1962⟩,⟨(R u56 Z2852 56),Z7815,(R u56 Z2852 56),(R u56 Z2852 56)⟩,Z3868⟩,⟨⟨(R (R Z1065 u22 22) u23 23),(R Z5467 u22 22),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2209,Z6380,Z2209,Z2209⟩,Z3044,(R Z4349 u22 22)⟩,⟨⟨(R Z1412 u75 75),(R Z5575 u23 23),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u109 Z2421 109),(R Z6598 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3302,(R Z4552 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4684,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1496 93),(R Z5606 u32 32),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2506 113),(R Z6672 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3341⟩,⟨⟨Z300,Z5283,Z300,Z300⟩,⟨Z1818,Z5780,Z1818,Z1818⟩,⟨(R Z2677 u120 120),(R (R Z7361 u64 64) u75 75),(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3670⟩,⟨⟨(R (R Z904 u20 20) u22 22),(R Z5405 u20 20),(R (R Z904 u20 20) u22 22),(R (R Z904 u20 20) u22 22)⟩,⟨(R u103 Z2016 103),Z6080,(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z2965,(R Z4212 u32 32)⟩,⟨⟨(R Z1198 u88 88),(R Z5506 u22 22),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z6496 u92 92),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,Z3083,(R Z4400 u23 23)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5203 u20 20),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1569 29),Z5651,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2524 49),(R Z6740 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3456⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R (R (R Z5316 u20 20) u22 22) u32 32),(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1847,Z5854,Z1847,Z1847⟩,⟨Z2770,(R Z7611 u64 64),Z2770,Z2770⟩,Z3758⟩,⟨⟨Z933,(R (R Z5428 u22 22) u23 23),Z933,Z933⟩,⟨(R u56 (R u8 Z2046 8) 56),Z6156,(R u56 (R u8 Z2046 8) 56),(R u56 (R u8 Z2046 8) 56)⟩,Z2994,Z4252⟩,⟨⟨Z1323,(R Z5527 u23 23),Z1323,Z1323⟩,⟨(R u109 Z2317 109),Z6547,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R (R Z3181 u46 46) u64 64),Z4452⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5223 u23 23),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5693,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2556 113),(R Z6861 u68 68),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3506⟩,⟨⟨(R Z533 u12 12),(R (R Z5341 u20 20) u32 32),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1924,(R Z5980 u68 68),Z1924,Z1924⟩,⟨(R u103 Z2829 103),Z7746,(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3827⟩,⟨⟨Z984,(R Z5449 u22 22),Z984,Z984⟩,⟨Z2146,(R Z6256 u75 75),Z2146,Z2146⟩,Z3028,(R (R Z4314 u22 22) u23 23)⟩,⟨⟨Z1376,(R Z5552 u23 23),Z1376,Z1376⟩,⟨(R Z2381 u78 78),Z6572,(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3242,(R Z4527 u32 32)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5246,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1760,(R Z5724 u32 32),Z1760,Z1760⟩,⟨(R u113 Z2612 113),Z7012,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3613⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z5367 u20 20) u32 32),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1966,(R Z6020 u68 68),Z1966,Z1966⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7841 u64 64),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩,Z3876⟩,⟨⟨(R u93 Z1082 93),(R Z5475 u22 22),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2215,Z6396,Z2215,Z2215⟩,Z3048,(R Z4357 u22 22)⟩,⟨⟨(R u29 Z1468 29),(R Z5580 u23 23),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2435,Z6608,Z2435,Z2435⟩,(R Z3311 u120 120),Z4572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4700,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5616,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2510 113),Z6680,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3359⟩,⟨⟨(R u103 Z341 103),Z5296,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1824,Z5802,Z1824,Z1824⟩,⟨Z2681,(R Z7514 u92 92),Z2681,Z2681⟩,Z3677⟩,⟨⟨(R Z908 u22 22),(R Z5410 u20 20),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u103 Z2023 103),Z6090,(R u103 Z2023 103),(R u103 Z2023 103)⟩,Z2976,Z4220⟩,⟨⟨(R u29 Z1255 29),(R (R Z5510 u23 23) u32 32),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u108 Z2285 108),(R Z6512 u92 92),(R u108 Z2285 108),(R u108 Z2285 108)⟩,(R u108 Z3090 108),(R Z4404 u23 23)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5209 u22 22),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1583 93),(R Z5656 u32 32),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2528 49),(R (R Z6830 u68 68) u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3463⟩,⟨⟨(R u1 Z408 1),(R (R Z5326 u20 20) u22 22),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u108 Z1855 108),Z5866,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2780,(R Z7706 u92 92),Z2780,Z2780⟩,Z3762⟩,⟨⟨(R Z960 u20 20),(R Z5433 u22 22),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u56 (R u8 Z2050 8) 56),(R (R Z6192 u74 74) u92 92),(R u56 (R u8 Z2050 8) 56),(R u56 (R u8 Z2050 8) 56)⟩,Z2999,(R (R Z4270 u20 20) u32 32)⟩,⟨⟨Z1330,(R (R Z5532 u23 23) u32 32),Z1330,Z1330⟩,⟨(R u109 Z2321 109),Z6554,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3201,(R Z4472 u32 32)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5229 u23 23),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5701,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2578 49),Z6893,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3566⟩,⟨⟨(R Z537 u12 12),(R Z5347 u20 20),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1943,(R Z5992 u68 68),Z1943,Z1943⟩,⟨(R u103 Z2833 103),(R Z7767 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z3848⟩,⟨⟨Z1019,(R (R Z5454 u22 22) u32 32),Z1019,Z1019⟩,⟨(R u108 Z2165 108),(R Z6286 u75 75),(R u108 Z2165 108),(R u108 Z2165 108)⟩,Z3032,(R Z4324 u22 22)⟩,⟨⟨Z1383,(R Z5557 u23 23),Z1383,Z1383⟩,⟨(R u45 Z2386 45),Z6582,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3261,(R Z4534 u32 32)⟩⟩,⟨⟨⟨(R u14 (R u8 Z249 8) 14),Z5253,(R u14 (R u8 Z249 8) 14),(R u14 (R u8 Z249 8) 14)⟩,⟨Z1765,(R Z5737 u32 32),Z1765,Z1765⟩,⟨(R u113 Z2616 113),Z7029,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3639⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z5375 u20 20),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1973,(R (R Z6028 u64 64) u68 68),Z1973,Z1973⟩,(R u113 Z2928 113),Z3880⟩,⟨⟨(R Z1142 u88 88),(R Z5480 u22 22),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u108 Z2223 108),Z6412,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3052,(R Z4368 u22 22)⟩,⟨⟨(R u93 Z1484 93),(R Z5587 u32 32),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6616,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3318,Z4596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4708,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1528 93),Z5637,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2514 113),(R Z6700 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3424⟩,⟨⟨(R u103 Z345 103),Z5301,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1831,Z5809,Z1831,Z1831⟩,⟨(R u113 Z2708 113),Z7541,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3716⟩,⟨⟨Z923,(R (R Z5418 u22 22) u23 23),Z923,Z923⟩,⟨(R u103 Z2027 103),Z6130,(R u103 Z2027 103),(R u103 Z2027 103)⟩,Z2984,Z4234⟩,⟨⟨(R u93 Z1292 93),(R Z5515 u23 23),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u108 Z2289 108),(R Z6528 u92 92),(R u108 Z2289 108),(R u108 Z2289 108)⟩,(R u45 (R u29 Z3115 29) 45),(R Z4420 u23 23)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5213 u22 22),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1593 93),(R Z5661 u32 32),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2532 49),(R Z6839 u68 68),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3489⟩,⟨⟨(R u14 Z476 14),(R (R Z5330 u20 20) u23 23),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R Z1867 u68 68),(R Z5958 u68 68),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R Z2784 u120 120),(R (R Z7722 u64 64) u92 92),(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3769⟩,⟨⟨Z970,(R Z5438 u22 22),Z970,Z970⟩,⟨(R u45 Z2084 45),(R Z6212 u74 74),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3008,(R Z4280 u20 20)⟩,⟨⟨(R (R Z1356 u74 74) u92 92),(R (R Z5537 u23 23) u32 32),(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u109 Z2325 109),Z6560,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3208,Z4496⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5234 u23 23),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1736,(R Z5711 u32 32),Z1736,Z1736⟩,⟨(R u49 Z2588 49),Z6957,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3581⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z5354 u20 20),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R Z1950 u46 46),(R Z6000 u68 68),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u56 (R u24 Z2844 24) 56),(R Z7786 u64 64),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩,Z3859⟩,⟨⟨(R (R Z1039 u68 68) u92 92),(R (R Z5459 u22 22) u32 32),(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨Z2179,(R Z6360 u92 92),Z2179,Z2179⟩,Z3038,(R Z4336 u22 22)⟩,⟨⟨(R Z1408 u92 92),(R Z5570 u23 23),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6588,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3294,(R Z4547 u32 32)⟩⟩,⟨⟨⟨Z283,(R Z5259 u32 32),Z283,Z283⟩,⟨(R Z1791 u39 39),(R Z5742 u32 32),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u56 Z2645 56),Z7146,(R u56 Z2645 56),(R u56 Z2645 56)⟩,Z3647⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5383 u20 20),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u103 Z2004 103),(R Z6038 u75 75),(R u103 Z2004 103),(R u103 Z2004 103)⟩,Z2942,Z3885⟩,⟨⟨Z1146,(R Z5493 u22 22),Z1146,Z1146⟩,⟨(R u108 Z2271 108),Z6420,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3067,(R (R Z4378 u23 23) u32 32)⟩,⟨⟨(R u93 Z1488 93),Z5593,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u108 Z2472 108),(R Z6628 u64 64),(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3325,Z4612⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4668,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1493 93),(R Z5601 u32 32),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u80 Z2481 80),Z6664,(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3333⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z5278,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u103 Z1809 103),(R Z5752 u32 32),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2674,(R Z7266 u74 74),Z2674,Z2674⟩,Z3656⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5389 u20 20),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u103 Z2011 103),Z6068,(R u103 Z2011 103),(R u103 Z2011 103)⟩,Z2959,(R Z4200 u23 23)⟩,⟨⟨(R Z1195 u88 88),(R Z5500 u22 22),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6440,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,Z3079,(R Z4396 u23 23)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5194 u20 20) u23 23),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1553,Z5644,Z1553,Z1553⟩,⟨(R u113 Z2521 113),(R Z6722 u68 68),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3452⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z5312,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨(R Z1844 u44 44),Z5846,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u56 Z2748 56),(R Z7580 u92 92),(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z3735⟩,⟨⟨Z928,(R (R Z5424 u22 22) u23 23),Z928,Z928⟩,⟨(R u56 Z2042 56),Z6150,(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z2990,Z4247⟩,⟨⟨Z1317,(R (R Z5521 u23 23) u32 32),Z1317,Z1317⟩,⟨(R u109 Z2314 109),Z6538,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u109 (R u93 Z3151 93) 109),Z4444⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5220 u22 22),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5679,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2553 113),(R Z6850 u68 68),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3500⟩,⟨⟨Z525,(R (R Z5338 u20 20) u23 23),Z525,Z525⟩,⟨(R u109 Z1906 109),(R (R Z5968 u68 68) u75 75),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2813 u23 23) u39 39),(R Z7740 u64 64),(R (R Z2813 u23 23) u39 39),(R (R Z2813 u23 23) u39 39)⟩,Z3799⟩,⟨⟨Z981,(R Z5445 u22 22),Z981,Z981⟩,⟨(R u109 Z2122 109),(R (R Z6232 u64 64) u74 74),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3018,(R Z4308 u20 20)⟩,⟨⟨Z1368,(R Z5548 u23 23),Z1368,Z1368⟩,⟨(R u109 Z2360 109),(R Z6568 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3234 u64 64),(R Z4515 u32 32)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5242,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1756,(R Z5718 u32 32),Z1756,Z1756⟩,⟨(R u113 Z2603 113),Z7001,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3591⟩,⟨⟨Z741,(R Z5361 u20 20),Z741,Z741⟩,⟨Z1963,(R Z6014 u68 68),Z1963,Z1963⟩,⟨(R u56 (R u24 Z2853 24) 56),(R Z7816 u64 64),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩,Z3873⟩,⟨⟨(R u93 Z1070 93),(R Z5470 u22 22),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z2210 u44 44),Z6382,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3045,(R Z4350 u22 22)⟩,⟨⟨Z1417,(R Z5576 u23 23),Z1417,Z1417⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6599 u64 64),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3303,Z4556⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4688,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1497 93),(R Z5607 u32 32),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2507 113),Z6674,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3351⟩,⟨⟨(R u8 Z302 8),Z5284,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1819,Z5781,Z1819,Z1819⟩,⟨Z2678,(R Z7371 u75 75),Z2678,Z2678⟩,Z3671⟩,⟨⟨(R (R Z905 u20 20) u22 22),(R Z5406 u20 20),(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,⟨(R u103 Z2019 103),Z6082,(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z2970,Z4215⟩,⟨⟨(R Z1199 u88 88),(R Z5507 u22 22),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u108 Z2282 108),(R Z6500 u92 92),(R u108 Z2282 108),(R u108 Z2282 108)⟩,(R u108 Z3084 108),(R Z4401 u23 23)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5205 u20 20),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1580 93),Z5652,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2525 49),(R (R Z6747 u64 64) u68 68),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3458⟩,⟨⟨(R u8 Z366 8),(R (R Z5317 u20 20) u22 22),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u108 Z1849 108),Z5855,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2777,(R Z7689 u92 92),Z2777,Z2777⟩,Z3759⟩,⟨⟨Z934,(R (R Z5429 u22 22) u23 23),Z934,Z934⟩,⟨(R u56 Z2047 56),(R Z6168 u64 64),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z2995,(R (R Z4254 u20 20) u22 22)⟩,⟨⟨Z1327,(R Z5529 u23 23),Z1327,Z1327⟩,⟨(R u109 Z2318 109),Z6548,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R (R Z3182 u46 46) u64 64),Z4460⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5225 u23 23),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5696,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2557 113),(R (R Z6862 u64 64) u68 68),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3524⟩,⟨⟨(R Z534 u12 12),(R Z5342 u20 20),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1936,(R (R Z5986 u68 68) u92 92),Z1936,Z1936⟩,⟨(R u103 Z2830 103),(R Z7747 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z3829⟩,⟨⟨Z985,(R Z5451 u22 22),Z985,Z985⟩,⟨Z2156,(R Z6262 u75 75),Z2156,Z2156⟩,Z3029,(R (R Z4316 u22 22) u23 23)⟩,⟨⟨Z1378,(R Z5553 u23 23),Z1378,Z1378⟩,⟨Z2382,Z6578,Z2382,Z2382⟩,Z3245,(R Z4528 u32 32)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5247 u32 32),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1761,(R Z5732 u32 32),Z1761,Z1761⟩,⟨(R u113 Z2613 113),Z7014,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3620⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z5368 u20 20) u32 32),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1969,(R Z6022 u68 68),Z1969,Z1969⟩,⟨(R u49 Z2895 49),(R Z7842 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3877⟩,⟨⟨(R u93 Z1083 93),(R Z5476 u22 22),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u108 Z2217 108),(R Z6400 u64 64),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3049,(R Z4360 u22 22)⟩,⟨⟨(R u29 Z1472 29),(R Z5584 u23 23),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),Z6610,(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,(R Z3314 u120 120),Z4580⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4702,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1507 29),Z5620,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2511 113),(R Z6688 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3417⟩,⟨⟨(R u103 Z342 103),Z5297,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1825,Z5804,Z1825,Z1825⟩,⟨(R u49 Z2682 49),Z7523,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3708⟩,⟨⟨Z920,(R Z5411 u20 20),Z920,Z920⟩,⟨(R u103 Z2024 103),(R Z6100 u64 64),(R u103 Z2024 103),(R u103 Z2024 103)⟩,Z2978,Z4228⟩,⟨⟨(R u93 Z1281 93),(R Z5511 u23 23),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u108 (R u76 Z2286 76) 108),(R Z6514 u92 92),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,(R u108 Z3092 108),(R Z4412 u23 23)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5210 u22 22),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1590 93),(R Z5657 u32 32),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2529 49),(R (R Z6831 u68 68) u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3465⟩,⟨⟨(R (R Z455 u74 74) u75 75),(R (R Z5327 u20 20) u23 23),(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨Z1856,Z5867,Z1856,Z1856⟩,⟨(R Z2781 u120 120),(R Z7707 u92 92),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3763⟩,⟨⟨Z967,(R Z5434 u22 22),Z967,Z967⟩,⟨(R u103 Z2057 103),(R Z6196 u74 74),(R u103 Z2057 103),(R u103 Z2057 103)⟩,Z3000,(R Z4274 u20 20)⟩,⟨⟨Z1342,(R (R Z5533 u23 23) u32 32),Z1342,Z1342⟩,⟨(R u109 Z2322 109),Z6556,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3205,Z4476⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5230 u23 23),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1712,Z5707,Z1712,Z1712⟩,⟨(R u49 Z2579 49),(R Z6900 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3569⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5349 u20 20),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1945 u46 46),(R Z5994 u68 68),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2835 u120 120),Z7770,(R Z2835 u120 120),(R Z2835 u120 120)⟩,Z3852⟩,⟨⟨(R (R (R Z1036 u68 68) u88 88) u92 92),(R (R Z5455 u22 22) u32 32),(R (R (R Z1036 u68 68) u88 88) u92 92),(R (R (R Z1036 u68 68) u88 88) u92 92)⟩,⟨Z2170,(R Z6288 u75 75),Z2170,Z2170⟩,Z3034,(R (R Z4326 u22 22) u32 32)⟩,⟨⟨Z1401,(R Z5558 u23 23),Z1401,Z1401⟩,⟨(R u45 Z2394 45),Z6584,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3263,(R Z4536 u32 32)⟩⟩,⟨⟨⟨(R u14 (R u8 Z258 8) 14),Z5255,(R u14 (R u8 Z258 8) 14),(R u14 (R u8 Z258 8) 14)⟩,⟨(R Z1787 u39 39),(R Z5738 u32 32),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2617 113),Z7032,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3641⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z5377 u20 20),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1974,Z6030,Z1974,Z1974⟩,(R u113 Z2933 113),Z3881⟩,⟨⟨(R Z1143 u88 88),(R Z5489 u22 22),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2241 u75 75),Z6414,(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3054,(R Z4372 u23 23)⟩,⟨⟨(R u93 Z1485 93),Z5588,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z6620,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,Z3319,Z4600⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4724,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1530 93),Z5638,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2515 113),Z6704,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3427⟩,⟨⟨(R u103 Z346 103),Z5302,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1834,Z5810,Z1834,Z1834⟩,⟨Z2731,Z7542,Z2731,Z2731⟩,Z3718⟩,⟨⟨Z924,(R (R Z5419 u22 22) u23 23),Z924,Z924⟩,⟨(R u103 Z2028 103),Z6134,(R u103 Z2028 103),(R u103 Z2028 103)⟩,Z2985,Z4235⟩,⟨⟨(R u93 Z1293 93),(R Z5516 u23 23),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2302 45),(R (R Z6532 u64 64) u92 92),(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R u45 (R u29 Z3121 29) 45),(R Z4427 u32 32)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5215 u22 22),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1594 93),Z5666,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2549 113),(R Z6840 u68 68),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3493⟩,⟨⟨(R u14 Z477 14),(R (R Z5333 u20 20) u23 23),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1871,(R Z5960 u68 68),Z1871,Z1871⟩,⟨(R Z2786 u120 120),(R (R Z7731 u64 64) u92 92),(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3773⟩,⟨⟨Z971,(R Z5440 u22 22),Z971,Z971⟩,⟨(R u109 Z2110 109),(R Z6214 u74 74),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3009,(R Z4288 u20 20)⟩,⟨⟨(R (R Z1357 u74 74) u92 92),(R (R Z5539 u23 23) u32 32),(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u109 Z2326 109),Z6563,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3209,Z4504⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z5235,(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨Z1737,(R Z5712 u32 32),Z1737,Z1737⟩,⟨(R u49 Z2589 49),(R Z6983 u92 92),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3582⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R Z5356 u20 20),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨Z1957,(R Z6006 u68 68),Z1957,Z1957⟩,⟨(R u56 Z2846 56),Z7789,(R u56 Z2846 56),(R u56 Z2846 56)⟩,Z3860⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u92 92),(R (R Z5461 u22 22) u32 32),(R (R (R Z1040 u68 68) u88 88) u92 92),(R (R (R Z1040 u68 68) u88 88) u92 92)⟩,⟨(R Z2187 u74 74),Z6362,(R Z2187 u74 74),(R Z2187 u74 74)⟩,Z3041,(R Z4341 u22 22)⟩,⟨⟨(R (R Z1409 u75 75) u92 92),(R Z5571 u23 23),(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u109 Z2411 109),Z6591,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3296,(R Z4548 u32 32)⟩⟩,⟨⟨⟨Z292,(R Z5261 u32 32),Z292,Z292⟩,⟨(R u103 Z1796 103),(R Z5745 u32 32),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2652 u20 20),Z7150,(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3649⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5384 u20 20),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u103 Z2006 103),Z6050,(R u103 Z2006 103),(R u103 Z2006 103)⟩,Z2946,Z3886⟩,⟨⟨(R Z1147 u88 88),(R Z5494 u22 22),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6428,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,(R (R Z3073 u44 44) u64 64),(R (R Z4379 u23 23) u32 32)⟩,⟨⟨(R u93 Z1489 93),Z5595,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z6654,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,Z3326,Z4616⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22889 ok22889)
