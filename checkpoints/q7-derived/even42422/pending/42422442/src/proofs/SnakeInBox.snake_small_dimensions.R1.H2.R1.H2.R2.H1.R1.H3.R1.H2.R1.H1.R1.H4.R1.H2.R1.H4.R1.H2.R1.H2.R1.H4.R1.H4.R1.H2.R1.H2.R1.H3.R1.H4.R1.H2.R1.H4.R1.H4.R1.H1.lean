import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H4_R1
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
private def s31372 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 878296495538143256) (lf 1098968476816900132) (lf 155653)) (node (lf 59926672416781) (lf 6641602572536254922782) (lf 59926672416781) (lf 59926672416781)) (node (lf 16309215443) (lf 698134917183275016) (lf 16309215443) (lf 16309215443)) (node (lf 7583965233) (lf 8707502788712033533960) (lf 7583965233) (lf 7583965233))) (node (node (lf 1122439) (lf 963877534184423468) (lf 891820483057057840) (lf 1122439)) (node (lf 134702591025317) (lf 9371729710346070769708) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728715) (lf 738675560569667598) (lf 1728715) (lf 1728715)) (node (lf 2056427) (lf 7231763265011608305676) (lf 2056427) (lf 2056427))) (node (node (lf 810731505810817156) (lf 963875884313002048) (lf 8781695132953935151192) (lf 810731505810817156)) (node (lf 8523341871) (lf 7896125293534955274286) (lf 8523341871) (lf 8523341871)) (node (lf 7315726437) (lf 1044925283906158628) (lf 7315726437) (lf 7315726437)) (node (lf 3391773) (lf 8560027918612425900046) (lf 3391773) (lf 3391773))) (node (node (lf 1581215) (lf 6420241640352802766872) (lf 1581215) (lf 1581215)) (node (lf 1044953874766020744) (lf 16107044942) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 132507057873101) (lf 1130534360702631992) (lf 132507057873101) (lf 132507057873101)) (node (lf 3424597) (lf 7969822183543728963604) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597579) (lf 107212584894488) (lf 8560181053094384680996) (lf 1597579)) (node (lf 1062952877763625100) (lf 9371729702649489375262) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1531287650886516756) (lf 891797947497889800) (lf 1531287650886516756) (lf 1531287650886516756)) (node (lf 16577880243) (lf 9076473698983914684424) (lf 16577880243) (lf 16577880243))) (node (node (lf 13758734477) (lf 918841538044854318) (lf 1098992666072973360) (lf 13758734477)) (node (lf 12953526425) (lf 138550008840236) (lf 12953526425) (lf 12953526425)) (node (lf 8523604055) (lf 1071941932995690510) (lf 8523604055) (lf 8523604055)) (node (lf 1148555360443547838) (lf 8560027917512914272268) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 31337759301653) (lf 1008918479804039244) (lf 31337759301653) (lf 31337759301653)) (node (lf 565315) (lf 105565196386356) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 1130512369261789222) (lf 15906676901) (lf 15906676901)) (node (lf 3326247) (lf 7231952417295469838350) (lf 3326247) (lf 3326247))) (node (node (lf 3557138469) (lf 8264925054926368129048) (lf 3557138469) (lf 3557138469)) (node (lf 12249124497688531386380) (lf 8855355995265201438784) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 9298240007368016167084) (lf 1130538759554515012) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3440993) (lf 6789140491931134230550) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11074084997) (lf 810737553727979550) (lf 828753594659766310) (lf 11074084997)) (node (lf 3288719405) (lf 7527136360068471586846) (lf 3288719405) (lf 3288719405)) (node (lf 9076798002144061571270) (lf 698136016963354636) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69826975260759) (lf 8560036922513145774088) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 96217938911371) (lf 1080962874132160564) (lf 8560262128882793775160) (lf 96217938911371)) (node (lf 1564851) (lf 1008900880974069804) (lf 1564851) (lf 1564851)) (node (lf 15101321433) (lf 1044920335634071572) (lf 15101321433) (lf 15101321433)) (node (lf 3187075) (lf 7674674273965792755724) (lf 3187075) (lf 3187075))) (node (node (lf 12416393367) (lf 139646433083459) (lf 12416393367) (lf 12416393367)) (node (lf 12027736550504854511682) (lf 8265060178308352278580) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15638257863) (lf 138001057775664) (lf 15638257863) (lf 15638257863)) (node (lf 3473723) (lf 8560262105793049591822) (lf 3473723) (lf 3473723))) (node (node (lf 126455045701766) (lf 117657945423896) (lf 126455045701766) (lf 126455045701766)) (node (lf 61028331806735) (lf 9372026958916594040896) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507192090799) (lf 1071971070926241872) (lf 132507192090799) (lf 132507192090799)) (node (lf 3285391) (lf 7674674279463350894614) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617434119) (lf 1135014319085289502) (lf 7969885243834116915238) (lf 2617434119)) (node (lf 1089970077883973778) (lf 8265105202209998159902) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1843417) (lf 891797947766325260) (lf 1843417) (lf 1843417)) (node (lf 16443580633) (lf 7674737322161552801800) (lf 16443580633) (lf 16443580633))) (node (node (lf 10134659219) (lf 15033720928) (lf 8560226107782356140102) (lf 10134659219)) (node (lf 499765) (lf 8855247898978539700270) (lf 499765) (lf 499765)) (node (lf 1925349) (lf 1130517865746268182) (lf 1925349) (lf 1925349)) (node (lf 3326217) (lf 6051198666989325418510) (lf 3326217) (lf 3326217))) (node (node (lf 4093812749) (lf 1144046257687216240) (lf 4093812749) (lf 4093812749)) (node (lf 14564253833) (lf 9372026952319524274228) (lf 14564253833) (lf 14564253833)) (node (lf 1908965) (lf 138005084799024) (lf 1908965) (lf 1908965)) (node (lf 3342663) (lf 7674584206371291693076) (lf 3342663) (lf 3342663))) (node (node (lf 7046897701) (lf 9371864807339775852568) (lf 7046897701) (lf 7046897701)) (node (lf 1513271053890756686) (lf 1135024762163740750) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 62129856946225) (lf 1099005862830047336) (lf 62129856946225) (lf 62129856946225)) (node (lf 3416479) (lf 7231871364596804927524) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 878300893584719896) (lf 7674674287159932289060) (lf 77978150488493595035746308)) (node (lf 90673421184014633310388236) (lf 774706002561171486) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5973368901) (lf 1130484879457419272) (lf 5973368901) (lf 5973368901)) (node (lf 132507192074449) (lf 666607514862911496) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1006739467) (lf 1135001675037114412) (lf 1062957271447273520) (lf 1006739467)) (node (lf 9002857885867424759972) (lf 810742496161595436) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1663131) (lf 137998239137806) (lf 1663131) (lf 1663131)) (node (lf 139104664527069) (lf 8781289767206029213708) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 47830836387863) (lf 1080969474624847936) (lf 9076870070726705397868) (lf 47830836387863)) (node (lf 17114341567) (lf 963865983540903982) (lf 17114341567) (lf 17114341567)) (node (lf 7852630117) (lf 1071946881670430756) (lf 7852630117) (lf 7852630117)) (node (lf 3522845) (lf 747675606690611214) (lf 3522845) (lf 3522845))) (node (node (lf 15101075609) (lf 7527046284777389129752) (lf 15101075609) (lf 15101075609)) (node (lf 13758980235) (lf 131955757547606) (lf 13758980235) (lf 13758980235)) (node (lf 130307900154029) (lf 891820488761327684) (lf 130307900154029) (lf 130307900154029)) (node (lf 3424599) (lf 7305793440084505690132) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1089541) (lf 1080971123154092056) (lf 7969930278730879074340) (lf 1089541)) (node (lf 61026184060943) (lf 8264952079822667284510) (lf 61026184060943) (lf 61026184060943)) (node (lf 65426915254295) (lf 972862740790706184) (lf 65426915254295) (lf 65426915254295)) (node (lf 8389566565) (lf 7305649318299359805448) (lf 8389566565) (lf 8389566565))) (node (node (lf 25840603750411) (lf 1135002771931029550) (lf 1108004263508508720) (lf 25840603750411)) (node (lf 1007677) (lf 7896071249239915102252) (lf 1007677) (lf 1007677)) (node (lf 8523603999) (lf 747682760227078164) (lf 8523603999) (lf 8523603999)) (node (lf 8523849825) (lf 7305658327697637818380) (lf 8523849825) (lf 8523849825))) (node (node (lf 48932092846103) (lf 1135019267223158860) (lf 48932092846103) (lf 48932092846103)) (node (lf 1614019) (lf 123157382692916) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 1130522264866586662) (lf 1892455) (lf 1892455)) (node (lf 3457327) (lf 7674728318260832927758) (lf 3457327) (lf 3457327))) (node (node (lf 125905692565637) (lf 98966247473176) (lf 125905692565637) (lf 125905692565637)) (node (lf 130306155323589) (lf 1008911876090347584) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298240007367613317292) (lf 1130531063107223622) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3309923) (lf 8560027923010472411158) (lf 3309923) (lf 3309923)))) (node (node (node (lf 11074183301) (lf 13087522846) (lf 972868784883105830) (lf 11074183301)) (node (lf 7583703087) (lf 8855301933377975222302) (lf 7583703087) (lf 7583703087)) (node (lf 9076798002144061472918) (lf 1130484879725854732) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114783987) (lf 882780298319101960) (lf 17114783987) (lf 17114783987))) (node (node (lf 1171597) (lf 1144013269854871604) (lf 7674737355146901635140) (lf 1171597)) (node (lf 1466539) (lf 8855401020266358947884) (lf 1466539) (lf 1466539)) (node (lf 15101272273) (lf 1130533258775068692) (lf 15101272273) (lf 15101272273)) (node (lf 3293443) (lf 8781532961585907662860) (lf 3293443) (lf 3293443))) (node (node (lf 12416393365) (lf 1135024766928781398) (lf 12416393365) (lf 12416393365)) (node (lf 98531217821735768159698950) (lf 963869282075787316) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911015) (lf 138001997414448) (lf 16040911015) (lf 16040911015)) (node (lf 3408193) (lf 9076861011850404134926) (lf 3408193) (lf 3408193))) (node (node (lf 2617548809) (lf 139648178307096) (lf 2617548809) (lf 2617548809)) (node (lf 100949364644900102929465414) (lf 1135019264605536332) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203773485231) (lf 1130538760359821392) (lf 140203773485231) (lf 140203773485231)) (node (lf 3195253) (lf 7674728322658879438870) (lf 3195253) (lf 3195253)))) (node (node (node (lf 10134560903) (lf 783720904101576748) (lf 8781587019075087368230) (lf 10134560903)) (node (lf 31339638464533) (lf 8855446048566051340318) (lf 31339638464533) (lf 31339638464533)) (node (lf 680011) (lf 972862741059141644) (lf 680011) (lf 680011)) (node (lf 135256306680024) (lf 7969930263337716285448) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 14161207443) (lf 16107044931) (lf 8707836089169320017990) (lf 14161207443)) (node (lf 1024061) (lf 117659421818926) (lf 1024061) (lf 1024061)) (node (lf 1925351) (lf 1071941933532561430) (lf 1925351) (lf 1925351)) (node (lf 3293453) (lf 6051207674188580175886) (lf 3293453) (lf 3293453))) (node (node (lf 156134677839884) (lf 1144052852273938499) (lf 156134677839884) (lf 156134677839884)) (node (lf 14027366537) (lf 117660629778496) (lf 14027366537) (lf 14027366537)) (node (lf 16040960235) (lf 1130511270958104632) (lf 16040960235) (lf 16040960235)) (node (lf 3457357) (lf 7231871355800711905300) (lf 3457357) (lf 3457357))) (node (node (lf 7046832137) (lf 1143997876692172824) (lf 7046832137) (lf 7046832137)) (node (lf 1712333) (lf 1144052852273938510) (lf 1712333) (lf 1712333)) (node (lf 7584211025) (lf 1071986464089030764) (lf 7584211025) (lf 7584211025)) (node (lf 3383707) (lf 8560036937906308562980) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335429) (lf 864774695634100248) (lf 9076626836764408348708) (lf 1335429)) (node (lf 130303739125925) (lf 9297933719155262193694) (lf 130303739125925) (lf 130303739125925)) (node (lf 7852466245) (lf 747682759421771784) (lf 7852466245) (lf 7852466245)) (node (lf 1085498367919587536) (lf 8707529810309797806088) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5167489035) (lf 810743594935025710) (lf 1044943972181000240) (lf 5167489035)) (node (lf 9002857885867424645268) (lf 9297969755648862617644) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16980353229) (lf 891797947900542990) (lf 16980353229) (lf 16980353229)) (node (lf 1139548160517701820) (lf 666609713886167052) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 118208171532423) (lf 1135014321366990912) (lf 118208171532423) (lf 118208171532423)) (node (lf 1144019871287591070) (lf 8265105211006091182126) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 7852564517) (lf 1130538757407031332) (lf 7852564517) (lf 7852564517)) (node (lf 3473695) (lf 8560036925811680657422) (lf 3473695) (lf 3473695))) (node (node (lf 319523) (lf 9297933715856727310360) (lf 319523) (lf 319523)) (node (lf 44535388921869) (lf 138553498501216) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104396091597) (lf 1130522266879852612) (lf 139104396091597) (lf 139104396091597)) (node (lf 3359067) (lf 7969930269934786052116) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630585349) (lf 1144003925751349272) (lf 9076734923155465437220) (lf 4630585349)) (node (lf 96218744414351) (lf 105563719991326) (lf 96218744414351) (lf 96218744414351)) (node (lf 103367511432038939215151174) (lf 1062934733338279944) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443662517) (lf 8707601867903835865096) (lf 16443662517) (lf 16443662517))) (node (node (lf 9961448981879698046982) (lf 864790095440904244) (lf 7305793459875714990136) (lf 9961448981879698046982)) (node (lf 417835) (lf 9371810775139363586092) (lf 417835) (lf 417835)) (node (lf 17114587351) (lf 828747553519894548) (lf 17114587351) (lf 17114587351)) (node (lf 8523620417) (lf 828739301008605196) (lf 8523620417) (lf 8523620417))) (node (node (lf 48932092846089) (lf 1144026468625399884) (lf 48932092846089) (lf 48932092846089)) (node (lf 1613893) (lf 7527136372163099492404) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 1130533259983028262) (lf 7047274535) (lf 7047274535)) (node (lf 3309873) (lf 8781532962685419290638) (lf 3309873) (lf 3309873))) (node (node (lf 1026919682161262724) (lf 7896017195049270280216) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8707854109071898132676) (lf 8265105220901695832128) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826572574767) (lf 1130534361642156102) (lf 69826572574767) (lf 69826572574767)) (node (lf 3309929) (lf 828744798566744086) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1105927) (lf 918821190502998046) (lf 7674674288259443916838) (lf 1105927)) (node (lf 62126769446957) (lf 8265060166213724373022) (lf 62126769446957) (lf 62126769446957)) (node (lf 5973401625) (lf 747682759690207244) (lf 5973401625) (lf 5973401625)) (node (lf 16577781975) (lf 1062924286098276360) (lf 16577781975) (lf 16577781975))) (node (node (lf 1155209) (lf 13087801408) (lf 8560226106682844512324) (lf 1155209)) (node (lf 2056347) (lf 9371954890327439704108) (lf 2056347) (lf 2056347)) (node (lf 942181) (lf 1130538756333289492) (lf 942181) (lf 942181)) (node (lf 3449251) (lf 8781541968785162420236) (lf 3449251) (lf 3449251))) (node (node (lf 119309428007061) (lf 1080987068958376032) (lf 119309428007061) (lf 119309428007061)) (node (lf 1035945575395639430) (lf 1144013269854961716) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076870068535266164902) (lf 138003205521456) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227973) (lf 6789077440436839301140) (lf 3227973) (lf 3227973))) (node (node (lf 7046832167) (lf 8265006119719660945432) (lf 7046832167) (lf 7046832167)) (node (lf 1712209) (lf 9371909871923351961676) (lf 1712209) (lf 1712209)) (node (lf 1080995317913796782) (lf 1130533263338471512) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3252619) (lf 8560226081394077073430) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11208351879) (lf 864785697394393132) (lf 8781623047872106397734) (lf 11208351879)) (node (lf 93091568025198314593337364) (lf 9372026940224896368670) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1810643) (lf 1062934733606715404) (lf 1810643) (lf 1810643)) (node (lf 134155989614776) (lf 9076734907762302648328) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 3556941843) (lf 16913031292) (lf 8560262142076933308496) (lf 3556941843)) (node (lf 12685058221) (lf 139649654702126) (lf 12685058221) (lf 12685058221)) (node (lf 1990891) (lf 1130494776941264932) (lf 1990891) (lf 1990891)) (node (lf 3293455) (lf 7969669057857863204878) (lf 3293455) (lf 3293455))) (node (node (lf 1288081172555022350) (lf 6641539518842936737816) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 15638143185) (lf 139650862661696) (lf 15638143185) (lf 15638143185)) (node (lf 1941613) (lf 1130517868027969592) (lf 1941613) (lf 1941613)) (node (lf 3539279) (lf 828743699055116308) (lf 3539279) (lf 3539279))) (node (node (lf 11611234443) (lf 9371909843336049639448) (lf 11611234443) (lf 11611234443)) (node (lf 16175079633) (lf 9298239994716249522262) (lf 16175079633) (lf 16175079633)) (node (lf 62129722695761) (lf 1099009161364930670) (lf 62129722695761) (lf 62129722695761)) (node (lf 3277185) (lf 828752495148138532) (lf 3277185) (lf 3277185))))) (node (node (node (node (lf 1335431) (lf 918817891968114712) (lf 8560172045895129923620) (lf 1335431)) (node (lf 1062952877763674276) (lf 783713201815928862) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1531287650886631492) (lf 828747552714588168) (lf 1531287650886631492) (lf 1531287650886631492)) (node (lf 1990771) (lf 7305586267904576503816) (lf 1990771) (lf 1990771))) (node (node (lf 13758472331) (lf 864786796906020910) (lf 972891874627551280) (lf 13758472331)) (node (lf 3825639449) (lf 11543363628) (lf 3825639449) (lf 3825639449)) (node (lf 6510338127) (lf 1044920335231418382) (lf 6510338127) (lf 6510338127)) (node (lf 115457101795695841518534718) (lf 7674521151578461880332) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 963853893275631750) (lf 112161125417036) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12953575609) (lf 9371954891426951331886) (lf 12953575609) (lf 12953575609)) (node (lf 15638241477) (lf 1130504672680280102) (lf 15638241477) (lf 15638241477)) (node (lf 3326245) (lf 936826793187737614) (lf 3326245) (lf 3326245))) (node (node (lf 1368227) (lf 7084333434206809341976) (lf 1368227) (lf 1368227)) (node (lf 59928820162573) (lf 139654889193596) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127590573) (lf 1130533261996294212) (lf 139104127590573) (lf 139104127590573)) (node (lf 3539291) (lf 8707836061681529323540) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4630683653) (lf 774706001822973982) (lf 8781695104366632828964) (lf 4630683653)) (node (lf 1071961176664260774) (lf 123155906297886) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311441649815) (lf 1098963530357309448) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443547829) (lf 6789149491433807593480) (lf 16443547829) (lf 16443547829))) (node (node (lf 10671480971) (lf 107214463942708) (lf 7674737348549831868472) (lf 10671480971)) (node (lf 1548467) (lf 8855355984270085161004) (lf 1548467) (lf 1548467)) (node (lf 6510338137) (lf 1130512368053829652) (lf 6510338137) (lf 6510338137)) (node (lf 7584096321) (lf 972854491231944716) (lf 7584096321) (lf 7584096321))) (node (node (lf 10330573028832560988168) (lf 131948912164931) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 15369609413) (lf 8855301945472603127860) (lf 15369609413) (lf 15369609413)) (node (lf 7986798631) (lf 1130537658029604902) (lf 7986798631) (lf 7986798631)) (node (lf 3424565) (lf 7969930266636251168782) (lf 3424565) (lf 3424565))) (node (node (lf 127005338427527) (lf 9371756720948718764056) (lf 127005338427527) (lf 127005338427527)) (node (lf 8707854107422429315212) (lf 8855446067257749012544) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826438094895) (lf 1044949473161969744) (lf 69826438094895) (lf 69826438094895)) (node (lf 3309933) (lf 972859988790083606) (lf 3309933) (lf 3309933)))) (node (node (node (lf 4764803079) (lf 963857187447791646) (lf 7969876236634862157862) (lf 4764803079)) (node (lf 11289920812058490978322) (lf 963857187447881758) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 15101272279) (lf 828747552983023628) (lf 15101272279) (lf 15101272279)) (node (lf 16577896633) (lf 7969822176946659196936) (lf 16577896633) (lf 16577896633))) (node (node (lf 114358739894408) (lf 1597518) (lf 8707908145663846449220) (lf 114358739894408)) (node (lf 4362575917) (lf 98967723868206) (lf 4362575917) (lf 4362575917)) (node (lf 942147) (lf 828747553654112278) (lf 942147) (lf 942147)) (node (lf 3178761) (lf 8560262104693537964044) (lf 3178761) (lf 3178761))) (node (node (lf 7969822186296669536392) (lf 1135039058432458864) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 14564335815) (lf 9371909858729212428340) (lf 14564335815) (lf 14564335815)) (node (lf 16175145191) (lf 138004547862576) (lf 16175145191) (lf 16175145191)) (node (lf 3211591) (lf 8559964871516177481748) (lf 3211591) (lf 3211591))) (node (node (lf 3825606693) (lf 918817892102406168) (lf 3825606693) (lf 3825606693)) (node (lf 62128917192781) (lf 9372026965513663807564) (lf 62128917192781) (lf 62128917192781)) (node (lf 1974385) (lf 1062977065811017832) (lf 1974385) (lf 1974385)) (node (lf 3449251) (lf 9076843001849941131286) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13356032135) (lf 918841537910636588) (lf 972878680487821360) (lf 13356032135)) (node (lf 134702591025331) (lf 7527055302971760164908) (lf 134702591025331) (lf 134702591025331)) (node (lf 1827027) (lf 1098963530625744908) (lf 1827027) (lf 1827027)) (node (lf 1007723) (lf 6051171644292049518604) (lf 1007723) (lf 1007723))) (node (node (lf 434197) (lf 918839888039215168) (lf 8707908152260916215888) (lf 434197)) (node (lf 4362592303) (lf 8855301942174068244526) (lf 4362592303) (lf 4362592303)) (node (lf 1990819) (lf 882795697320525860) (lf 1990819) (lf 1990819)) (node (lf 3326231) (lf 7231862345302922264590) (lf 3326231) (lf 3326231))) (node (node (lf 14966579351) (lf 7895918115857467949080) (lf 14966579351) (lf 14966579351)) (node (lf 1044953874766020804) (lf 138552156323916) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 68726792233005) (lf 1130531062167699512) (lf 68726792233005) (lf 68726792233005)) (node (lf 3260753) (lf 1044916484390125588) (lf 3260753) (lf 3260753))) (node (node (lf 8633859947400709554314) (lf 9298239960631389061144) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1728595) (lf 9372026976508780085344) (lf 1728595) (lf 1728595)) (node (lf 62129722499121) (lf 8707493781512778776584) (lf 62129722499121) (lf 62129722499121)) (node (lf 711652308504789016) (lf 972867685371478052) (lf 711652308504789016) (lf 711652308504789016)))))) (node (node (node (node (node (lf 286725) (lf 878297595049787416) (lf 1107975676205858852) (lf 286725)) (node (lf 59926403915789) (lf 94568603549726) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430134419) (lf 1130480481410842632) (lf 14430134419) (lf 14430134419)) (node (lf 111225344864161882050265136) (lf 5534689829625983565832) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10268778629) (lf 1008900885470511148) (lf 936856480001851440) (lf 10268778629)) (node (lf 134702591025301) (lf 98967589650476) (lf 134702591025301) (lf 134702591025301)) (node (lf 2056403) (lf 747682759824424974) (lf 2056403) (lf 2056403)) (node (lf 2072701) (lf 7305550241306580729868) (lf 2072701) (lf 2072701))) (node (node (lf 98966248267908) (lf 963875879145463872) (lf 9076843038133824847960) (lf 98966248267908)) (node (lf 8523341855) (lf 8265060175009817395246) (lf 8523341855) (lf 8523341855)) (node (lf 7852597349) (lf 1130531060825522212) (lf 7852597349) (lf 7852597349)) (node (lf 3440925) (lf 8781388847497343172622) (lf 3440925) (lf 3440925))) (node (node (lf 1843359) (lf 6641602569237720039448) (lf 1843359) (lf 1843359)) (node (lf 1044953874766004360) (lf 16912449614) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 132507057873069) (lf 1130537659237564472) (lf 132507057873069) (lf 132507057873069)) (node (lf 3539285) (lf 8560117993903508357140) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1335443) (lf 963859940656201752) (lf 8707755005684329529380) (lf 1335443)) (node (lf 1433647) (lf 98966650126366) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 1130512367248523272) (lf 1761367) (lf 1761367)) (node (lf 9224480056519836713138) (lf 6125057697579801018376) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 112711552835717) (lf 107214061289518) (lf 1044953867785797680) (lf 112711552835717)) (node (lf 105565532881048) (lf 139649520484396) (lf 105565532881048) (lf 105565532881048)) (node (lf 6376054815) (lf 1130534357884059662) (lf 6376054815) (lf 6376054815)) (node (lf 1148555359906676926) (lf 747674507178983436) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 48929945346069) (lf 1080976071694614604) (lf 48929945346069) (lf 48929945346069)) (node (lf 581699) (lf 112162266251316) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 936839992360697894) (lf 16443547845) (lf 16443547845)) (node (lf 3375405) (lf 7674674275065304383502) (lf 3375405) (lf 3375405))) (node (node (lf 88255274414894044026257412) (lf 8855220865286147522584) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12249124496039062568972) (lf 9298077853035035983936) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8855504637150434525356) (lf 936857584546742342) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3514795) (lf 7305649325995941199894) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221568645) (lf 810734798842003486) (lf 882796790993518630) (lf 13221568645)) (node (lf 35737416622125) (lf 864777995108745246) (lf 35737416622125) (lf 35737416622125)) (node (lf 8191327264458147414166) (lf 1130481581190922252) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13798732086116386390102) (lf 8707610875103090622472) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 96217938911367) (lf 1080971125033140276) (lf 8707836081472738623544) (lf 96217938911367)) (node (lf 1564843) (lf 1080958476085739564) (lf 1564843) (lf 1564843)) (node (lf 15101321425) (lf 1044916485665652756) (lf 15101321425) (lf 15101321425)) (node (lf 3195139) (lf 8560117989505461846028) (lf 3195139) (lf 3195139))) (node (node (lf 14563877015) (lf 139651063988302) (lf 14563877015) (lf 14563877015)) (node (lf 12027664488512300269574) (lf 8855355988668131672116) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15638257831) (lf 107762541953072) (lf 15638257831) (lf 15638257831)) (node (lf 3506491) (lf 8781623034677966864398) (lf 3506491) (lf 3506491))) (node (node (lf 1035923583015338118) (lf 123155503644696) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 43435743043599) (lf 9372081002112122585152) (lf 43435743043599) (lf 43435743043599)) (node (lf 140203907735783) (lf 1130534362313244752) (lf 140203907735783) (lf 140203907735783)) (node (lf 3309935) (lf 7969822184643240591382) (lf 3309935) (lf 3309935)))) (node (node (node (lf 4764917767) (lf 1144001175226966046) (lf 8560181054193896308774) (lf 4764917767)) (node (lf 1482805) (lf 8855401012569777553438) (lf 1482805) (lf 1482805)) (node (lf 15101272217) (lf 1130512367516958732) (lf 15101272217) (lf 15101272217)) (node (lf 16443580601) (lf 7969885227341442498568) (lf 16443580601) (lf 16443580601))) (node (node (lf 12013707411) (lf 15033172035) (lf 9002947965552190685254) (lf 12013707411)) (node (lf 8389107765) (lf 9371756733043346669614) (lf 8389107765) (lf 8389107765)) (node (lf 1990885) (lf 1130522263792844822) (lf 1990885) (lf 1990885)) (node (lf 3178765) (lf 7231790287708884205582) (lf 3178765) (lf 3178765))) (node (node (lf 19059081228) (lf 1144046255204073539) (lf 19059081228) (lf 19059081228)) (node (lf 15637995657) (lf 9372080995515052818484) (lf 15637995657) (lf 15637995657)) (node (lf 1974505) (lf 135250333057072) (lf 1974505) (lf 1974505)) (node (lf 3375437) (lf 7969732111551181389844) (lf 3375437) (lf 3375437))) (node (node (lf 7046733833) (lf 963853888912998424) (lf 7046733833) (lf 7046733833)) (node (lf 1513271053890756684) (lf 1144031961552699470) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 7584211049) (lf 1130537662458789992) (lf 7584211049) (lf 7584211049)) (node (lf 3506557) (lf 7305658340891777351716) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1106053) (lf 10939990040) (lf 7969822192339821985828) (lf 1106053)) (node (lf 90673421238059478307651596) (lf 7895981169550786134046) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5973368853) (lf 698140414741495816) (lf 5973368853) (lf 5973368853)) (node (lf 132507057856721) (lf 6789068426640514777096) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5033271307) (lf 1135014320024813612) (lf 1071964470836232240) (lf 5033271307)) (node (lf 9002857885867424759956) (lf 7896017206044386557996) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9224371956932425629850) (lf 828747553117241358) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1139548161054703836) (lf 5534689831825006821388) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 84023517438318590189256710) (lf 1080971125838446656) (lf 9076897092324469669996) (lf 84023517438318590189256710)) (node (lf 12819226783) (lf 1008901980485697582) (lf 12819226783) (lf 12819226783)) (node (lf 7315693637) (lf 1130534359360454692) (lf 7315693637) (lf 7315693637)) (node (lf 3359007) (lf 7305658328797149446158) (lf 3359007) (lf 3359007))) (node (node (lf 1843393) (lf 774702704026288152) (lf 1843393) (lf 1843393)) (node (lf 1053954476615417994) (lf 138552827412566) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104396091621) (lf 1130512371275055172) (lf 139104396091621) (lf 139104396091621)) (node (lf 3178841) (lf 7674728321559367811092) (lf 3178841) (lf 3178841)))) (node (node (node (lf 872488965) (lf 1134990677302861848) (lf 8560226089090658467876) (lf 872488965)) (node (lf 61026049777679) (lf 8855247890182446678046) (lf 61026049777679) (lf 61026049777679)) (node (lf 47834326425623) (lf 1130522262853320712) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389566517) (lf 7674584199774221926408) (lf 8389566517) (lf 8389566517))) (node (node (lf 43432789794827) (lf 12080930868) (lf 1062977062656868400) (lf 43432789794827)) (node (lf 516147) (lf 8265006130714777223212) (lf 516147) (lf 516147)) (node (lf 15101321431) (lf 1130494775867523092) (lf 15101321431) (lf 15101321431)) (node (lf 8523849793) (lf 7674593209172499939340) (lf 8523849793) (lf 8523849793))) (node (node (lf 31337759285257) (lf 1135019269370642508) (lf 31337759285257) (lf 31337759285257)) (node (lf 1630403) (lf 131953475846196) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 1044926383417786406) (lf 7449944167) (lf 7449944167)) (node (lf 3506479) (lf 7969876223440722624526) (lf 3506479) (lf 3506479))) (node (node (lf 810742502000967812) (lf 7084360455804573614104) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 114912724033677) (lf 1080969471202017344) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 1062958374113345606) (lf 1957999) (lf 1957999)) (node (lf 3178857) (lf 9076536757075279380502) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13221666949) (lf 864780749256523806) (lf 1044926379994775590) (lf 13221666949)) (node (lf 62126769446959) (lf 9298023791147809767454) (lf 62126769446959) (lf 62126769446959)) (node (lf 9076798001593970114710) (lf 698140415009931276) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880279) (lf 936823494652854280) (lf 16577880279) (lf 16577880279))) (node (node (lf 1171593) (lf 1144021519816441908) (lf 7969885260326791331908) (lf 1171593)) (node (lf 1466523) (lf 9298122878036193493036) (lf 1466523) (lf 1466523)) (node (lf 1013431976714764496) (lf 1071941933398343700) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3318163) (lf 7674737324360576057356) (lf 3318163) (lf 3318163))) (node (node (lf 14563877013) (lf 1144031961552699459) (lf 14563877013) (lf 14563877013)) (node (lf 15503909063) (lf 1008905279020580916) (lf 15503909063) (lf 15503909063)) (node (lf 16577781959) (lf 114359611818032) (lf 16577781959) (lf 16577781959)) (node (lf 3547567) (lf 6051207677487115059220) (lf 3547567) (lf 3547567))) (node (node (lf 7046750245) (lf 7527136356769936703512) (lf 7046750245) (lf 7046750245)) (node (lf 100948774286038799349235726) (lf 1144026463994495052) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203773452463) (lf 1044953871208480856) (lf 140203773452463) (lf 140203773452463)) (node (lf 3309941) (lf 7674737329858134196246) (lf 3309941) (lf 3309941)))) (node (node (node (lf 11208302727) (lf 878297596391964716) (lf 9002947947960004640806) (lf 11208302727)) (node (lf 64325255864357) (lf 9298167906335885885470) (lf 64325255864357) (lf 64325255864357)) (node (lf 1007699) (lf 1130522263121756172) (lf 1007699) (lf 1007699)) (node (lf 135256306679992) (lf 8560226073697495678984) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 7748434236364146507923) (lf 16107724912) (lf 8781623065464292442182) (lf 7748434236364146507923)) (node (lf 12953559221) (lf 123156980039726) (lf 12953559221) (lf 12953559221)) (node (lf 1990887) (lf 1130534358420930582) (lf 1990887) (lf 1990887)) (node (lf 3162383) (lf 6789077437138304417806) (lf 3162383) (lf 3162383))) (node (node (lf 1302559) (lf 1144052856904466556) (lf 1302559) (lf 1302559)) (node (lf 15638143173) (lf 123158187999296) (lf 15638143173) (lf 15638143173)) (node (lf 15906726059) (lf 891813891691561016) (lf 15906726059) (lf 15906726059)) (node (lf 3359055) (lf 7674593213570546450452) (lf 3359055) (lf 3359055))) (node (node (lf 7046897673) (lf 8265105198911463276568) (lf 7046897673) (lf 7046897673)) (node (lf 132506252353741) (lf 8855446079352376918102) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584210993) (lf 1130534364192292972) (lf 7584210993) (lf 7584210993)) (node (lf 3408255) (lf 8707610890496253411364) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1597573) (lf 864780748853870616) (lf 7305793448880598712356) (lf 1597573)) (node (lf 130304812884133) (lf 9371720695450234617886) (lf 130304812884133) (lf 130304812884133)) (node (lf 5973254165) (lf 1130494775062216712) (lf 5973254165) (lf 5973254165)) (node (lf 132507124990160) (lf 6051207670890045292552) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 5167751181) (lf 11678277678) (lf 1062958370958917680) (lf 5167751181)) (node (lf 1515577) (lf 9371756731943835041836) (lf 1515577) (lf 1515577)) (node (lf 138553499295948) (lf 1130512367651176462) (lf 138553499295948) (lf 138553499295948)) (node (lf 9335178535360133824700) (lf 6789068428839538032652) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 711652314142883974) (lf 1144019869408149568) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1581121) (lf 8855401021365870575662) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 91269867372582) (lf 6778560549) (lf 6778560549)) (node (lf 3490079) (lf 8781397854696597929998) (lf 3490079) (lf 3490079))) (node (node (lf 352291) (lf 9371720692151699734552) (lf 352291) (lf 352291)) (node (lf 42336231399437) (lf 139653010145376) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104396091565) (lf 1044942876092203076) (lf 139104396091565) (lf 139104396091565)) (node (lf 3391835) (lf 8560226080294565445652) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1409392645) (lf 1143997876692082712) (lf 8560262117887677497380) (lf 1409392645)) (node (lf 131403384971431) (lf 112160789856286) (lf 131403384971431) (lf 131403384971431)) (node (lf 103366625961301253300994070) (lf 1130533257969762312) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104664576181) (lf 9002749773083725561864) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9961593097067773902854) (lf 878307492533633076) (lf 7674728341350577111096) (lf 9961593097067773902854)) (node (lf 1007659) (lf 918828887218683948) (lf 1007659) (lf 1007659)) (node (lf 14967038111) (lf 882790749048438804) (lf 14967038111) (lf 14967038111)) (node (lf 8389533793) (lf 882782497342357516) (lf 8389533793) (lf 8389533793))) (node (node (lf 10330428896601853558792) (lf 117653516173379) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 6778626117) (lf 864790089736650804) (lf 6778626117) (lf 6778626117)) (node (lf 7986864231) (lf 1071947981182058534) (lf 7986864231) (lf 7986864231)) (node (lf 3326257) (lf 7969885230639977381902) (lf 3326257) (lf 3326257))) (node (node (lf 8412526040113556504708) (lf 8264952076524132401176) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8117504253868195217548) (lf 8855401031261475225664) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856700463) (lf 1098987171132375110) (lf 62129856700463) (lf 62129856700463)) (node (lf 3178861) (lf 882787994900496406) (lf 3178861) (lf 3178861)))) (node (node (node (lf 1006706695) (lf 86866653634590) (lf 8560118003799113007142) (lf 1006706695)) (node (lf 7583834161) (lf 8855355976573503766558) (lf 7583834161) (lf 7583834161)) (node (lf 53332287348761) (lf 1130494775330652172) (lf 53332287348761) (lf 53332287348761)) (node (lf 1144050111280365782) (lf 1098953083654111240) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 14026907785) (lf 13691805772) (lf 8707800059272789360708) (lf 14026907785)) (node (lf 9224227824150015983770) (lf 9298239971626505338924) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 827459) (lf 738675561106538518) (lf 827459) (lf 827459)) (node (lf 3482023) (lf 7969930265536739541004) (lf 3482023) (lf 3482023))) (node (node (lf 12416393353) (lf 1135030262339436640) (lf 12416393353) (lf 12416393353)) (node (lf 14564253893) (lf 8265105214304626065460) (lf 14564253893) (lf 14564253893)) (node (lf 1908841) (lf 127553751547952) (lf 1908841) (lf 1908841)) (node (lf 3293509) (lf 7231799298206673846292) (lf 3293509) (lf 3293509))) (node (node (lf 3825524745) (lf 8855301930079440338968) (lf 3825524745) (lf 3825524745)) (node (lf 53331750412365) (lf 8855446073854818779212) (lf 53331750412365) (lf 53331750412365)) (node (lf 1144046262788374702) (lf 1130534362850115672) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3277175) (lf 9076734915458884042774) (lf 3277175) (lf 3277175)))) (node (node (node (lf 13355835527) (lf 878307491996762156) (lf 9076861025044543668262) (lf 13355835527)) (node (lf 93091568025198314593222676) (lf 9372080983420424912926) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1810635) (lf 1130533258238197772) (lf 1810635) (lf 1810635)) (node (lf 1024123) (lf 8560262102494514708488) (lf 1024123) (lf 1024123))) (node (node (lf 3556974613) (lf 17046986878) (lf 8707836094666878156880) (lf 3556974613)) (node (lf 16980091061) (lf 864786791201767470) (lf 16980091061) (lf 16980091061)) (node (lf 1925315) (lf 90170355744804) (lf 1925315) (lf 1925315)) (node (lf 3326223) (lf 9076473702282449567758) (lf 3326223) (lf 3326223))) (node (node (lf 1288081174635470870) (lf 86871619387416) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 14564335753) (lf 117661435084876) (lf 14564335753) (lf 14564335753)) (node (lf 68727060930637) (lf 972878684984377400) (lf 68727060930637) (lf 68727060930637)) (node (lf 3178833) (lf 882786895388868628) (lf 3178833) (lf 3178833))) (node (node (lf 15772000427) (lf 8855446045267516456984) (lf 15772000427) (lf 15772000427)) (node (lf 1843409) (lf 9372026971011221946454) (lf 1843409) (lf 1843409)) (node (lf 62129722695729) (lf 1130537662861443182) (lf 62129722695729) (lf 62129722695729)) (node (lf 13086867491) (lf 882795691481890852) (lf 13086867491) (lf 13086867491))))) (node (node (node (node (lf 1597575) (lf 918841536568459288) (lf 8781532974780047196196) (lf 1597575)) (node (lf 1062944631225090188) (lf 8264925058224903012382) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1531272257321074708) (lf 1130504670667014152) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 7986913395) (lf 7674521149379438624776) (lf 7986913395) (lf 7986913395))) (node (node (lf 112711552835723) (lf 864786790463569966) (lf 1044949469739221040) (lf 112711552835723)) (node (lf 4362543129) (lf 117659287601196) (lf 4362543129) (lf 4362543129)) (node (lf 8523620447) (lf 1130531059349127182) (lf 8523620447) (lf 8523620447)) (node (lf 140204310388959) (lf 6125057699778824273932) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 963857191877664902) (lf 112155421147203) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12953559225) (lf 9298239972726016966702) (lf 12953559225) (lf 12953559225)) (node (lf 15638241445) (lf 882796796832153638) (lf 15638241445) (lf 15638241445)) (node (lf 3162407) (lf 972855590743572494) (lf 3162407) (lf 3162407))) (node (node (lf 1400995) (lf 7527055291976643887128) (lf 1400995) (lf 1400995)) (node (lf 59928551661581) (lf 918839882334961728) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307497500845) (lf 1071964473856475204) (lf 130307497500845) (lf 130307497500845)) (node (lf 3318163) (lf 9076861015148939018260) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630814725) (lf 878296495940796446) (lf 9003056033251550101540) (lf 4630814725)) (node (lf 1071952929991475342) (lf 131951999451166) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 118211661586583) (lf 1130537656016338952) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664461493) (lf 7231871349203642138632) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 11745222795) (lf 963869287243235380) (lf 7969930289725995352120) (lf 11745222795)) (node (lf 1548459) (lf 9298077842039919706156) (lf 1548459) (lf 1548459)) (node (lf 6510338129) (lf 936833944576983060) (lf 6510338129) (lf 6510338129)) (node (lf 1729451534465237056) (lf 1044912086343614476) (lf 1729451534465237056) (lf 1729451534465237056))) (node (node (lf 10330573028832560971784) (lf 131954482479182) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 13758931077) (lf 9298023803242437673012) (lf 13758931077) (lf 13758931077)) (node (lf 6912794663) (lf 1107976778201088038) (lf 6912794663) (lf 6912794663)) (node (lf 3506485) (lf 8560226076996030562318) (lf 3506485) (lf 3506485))) (node (node (lf 95668720124038) (lf 105563317338136) (lf 95668720124038) (lf 95668720124038)) (node (lf 8707854109071898083468) (lf 9298167925027583557696) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 110621361578709332567834670) (lf 1130531063778312272) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 3342701) (lf 1044917583901753366) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1543626759) (lf 1080950779504255006) (lf 8560172046994641551398) (lf 1543626759)) (node (lf 12148170899) (lf 1080950779504345118) (lf 12148170899) (lf 12148170899)) (node (lf 15101272279) (lf 1130504670935449612) (lf 15101272279) (lf 15101272279)) (node (lf 16577798361) (lf 8560117987306438590472) (lf 16577798361) (lf 16577798361))) (node (node (lf 1204243) (lf 14362632278) (lf 8781695121958818873412) (lf 1204243)) (node (lf 532541) (lf 7084360467899201519662) (lf 532541) (lf 532541)) (node (lf 942115) (lf 882790749182656534) (lf 942115) (lf 942115)) (node (lf 3211529) (lf 8707908114877520871436) (lf 3211529) (lf 3211529))) (node (node (lf 1302683) (lf 1135039055815114819) (lf 1302683) (lf 1302683)) (node (lf 15638077639) (lf 9298167918430513791028) (lf 15638077639) (lf 15638077639)) (node (lf 1908967) (lf 130852286480432) (lf 1908967) (lf 1908967)) (node (lf 3227975) (lf 6125057704176870785044) (lf 3227975) (lf 3227975))) (node (node (lf 3288637449) (lf 7896125281440327368728) (lf 3288637449) (lf 3288637449)) (node (lf 1513262256791076940) (lf 9372081008709192351820) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 62129856946281) (lf 1130533264412213352) (lf 62129856946281) (lf 62129856946281)) (node (lf 3187075) (lf 9076861016248450646038) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7305658333200028598407) (lf 94568939372588) (lf 1044936275599491120) (lf 7305658333200028598407)) (node (lf 103916265447589) (lf 783720898397323308) (lf 103916265447589) (lf 103916265447589)) (node (lf 1827019) (lf 1130537656284774412) (lf 1827019) (lf 1827019)) (node (lf 2072827) (lf 6124958620587021942796) (lf 2072827) (lf 2072827))) (node (node (lf 810731505810817156) (lf 918841539252813888) (lf 9003056057440805912656) (lf 810731505810817156)) (node (lf 4362592287) (lf 9298023799943902789678) (lf 4362592287) (lf 4362592287)) (node (lf 1597603) (lf 891802896575283236) (lf 1597603) (lf 1597603)) (node (lf 3408153) (lf 7305649321597894688782) (lf 3408153) (lf 3408153))) (node (node (lf 8191210140077751713934) (lf 8855148807692109463576) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 972891882010476680) (lf 139651667968076) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 110016824881924623630630988) (lf 1062950677531951160) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3342673) (lf 1062930883168043028) (lf 3342673) (lf 3342673))) (node (node (lf 1417261) (lf 9372026936926361485336) (lf 1417261) (lf 1417261)) (node (lf 712787) (lf 9372081019704308629600) (lf 712787) (lf 712787)) (node (lf 7584161873) (lf 6051171642093026263048) (lf 7584161873) (lf 7584161873)) (node (lf 878288798956634136) (lf 1044925280483147812) (lf 878288798956634136) (lf 878288798956634136)))))) (node (node (node (node (node (lf 90119) (lf 810737553325326360) (lf 7231952429390097743908) (lf 90119)) (node (lf 90671650296583557193433100) (lf 7084324430306089467934) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 16309182611) (lf 698136016694919176) (lf 16309182611) (lf 16309182611)) (node (lf 132507192107241) (lf 6051198663690790535176) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1122437) (lf 1080958479508570156) (lf 972885277557686320) (lf 1122437)) (node (lf 134702322458773) (lf 7084360466799689891884) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728667) (lf 1130494775464869902) (lf 1728667) (lf 1728667)) (node (lf 8389566573) (lf 7969633027961332547596) (lf 8389566573) (lf 8389566573))) (node (node (lf 1237015) (lf 963877535526600768) (lf 9076861052532334362712) (lf 1237015)) (node (lf 12953575599) (lf 8855355985369596788782) (lf 12953575599) (lf 12953575599)) (node (lf 7047258181) (lf 1062939682415673380) (lf 7047258181) (lf 7047258181)) (node (lf 3473693) (lf 9002749776382260445198) (lf 3473693) (lf 3473693))) (node (node (lf 1581209) (lf 94568200896536) (lf 1581209) (lf 1581209)) (node (lf 5302231115) (lf 17046683726) (lf 5302231115) (lf 5302231115)) (node (lf 139104127639757) (lf 1107986673805738040) (lf 139104127639757) (lf 139104127639757)) (node (lf 3359063) (lf 8707691946493453205524) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597587) (lf 963853888912908312) (lf 8781541981979301953572) (lf 1597587)) (node (lf 26941189316623) (lf 7084360459103108497438) (lf 26941189316623) (lf 26941189316623)) (node (lf 65426915254343) (lf 936833943771676680) (lf 65426915254343) (lf 65426915254343)) (node (lf 2007157) (lf 738665108900970504) (lf 2007157) (lf 2007157))) (node (node (lf 918828891447050372) (lf 1008901980485435427) (lf 1062968266563715120) (lf 918828891447050372)) (node (lf 516157) (lf 7527136367765052981292) (lf 516157) (lf 516157)) (node (lf 8523604047) (lf 1130537656418992142) (lf 8523604047) (lf 8523604047)) (node (lf 9408965512754617893054) (lf 6789149493632830849036) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 31337759301641) (lf 1080976068271767619) (lf 31337759301641) (lf 31337759301641)) (node (lf 614467) (lf 12080234548) (lf 614467) (lf 614467)) (node (lf 16443547813) (lf 1130517866820010022) (lf 16443547813) (lf 16443547813)) (node (lf 3457325) (lf 8560117990604973473806) (lf 3457325) (lf 3457325))) (node (node (lf 99517413499013) (lf 9297942723055982067736) (lf 99517413499013) (lf 99517413499013)) (node (lf 130305886871749) (lf 9371864829330008408128) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298240007368015970476) (lf 1130517868967493702) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3162467) (lf 7674584207470803320854) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11074117765) (lf 10940039198) (lf 891803990382477350) (lf 11074117765)) (node (lf 62125695688749) (lf 7896071241543333707806) (lf 62125695688749) (lf 62125695688749)) (node (lf 9076798002144061571222) (lf 698139315498287116) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1684411689229664342) (lf 9002758780282980319240) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 783713206178758790) (lf 1135006073083625524) (lf 8781695115361749106744) (lf 783713206178758790)) (node (lf 1564827) (lf 1144008871808450604) (lf 1564827) (lf 1564827)) (node (lf 15101305049) (lf 1130531059751780372) (lf 15101305049) (lf 15101305049)) (node (lf 3219847) (lf 7305793435686459179020) (lf 3219847) (lf 3219847))) (node (node (lf 101715094462601) (lf 1080981571400237142) (lf 101715094462601) (lf 101715094462601)) (node (lf 12027736546106338197510) (lf 9298077846437966217268) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577847527) (lf 138001863180336) (lf 16577847527) (lf 16577847527)) (node (lf 3350935) (lf 9076770939857856561166) (lf 3350935) (lf 3350935))) (node (node (lf 3288653861) (lf 131951596797976) (lf 3288653861) (lf 3288653861)) (node (lf 52232104501263) (lf 1008918473160114252) (lf 52232104501263) (lf 52232104501263)) (node (lf 132507192058031) (lf 1098992668690514000) (lf 132507192058031) (lf 132507192058031)) (node (lf 3408241) (lf 8560117995003019984918) (lf 3408241) (lf 3408241)))) (node (node (node (lf 4765048839) (lf 1144021518340046878) (lf 7969930279830390702118) (lf 4765048839)) (node (lf 31339638579237) (lf 9298122870339612098590) (lf 31339638579237) (lf 31339638579237)) (node (lf 1777817) (lf 936833944040112140) (lf 1777817) (lf 1777817)) (node (lf 16443449529) (lf 8560181037701221892104) (lf 16443449529) (lf 16443449529))) (node (node (lf 14161191059) (lf 15033983072) (lf 9076734941847163109446) (lf 14161191059)) (node (lf 499757) (lf 105564793733166) (lf 499757) (lf 499757)) (node (lf 1876163) (lf 1044920335768289302) (lf 1876163) (lf 1876163)) (node (lf 3195149) (lf 7674512145478718750734) (lf 3195149) (lf 3195149))) (node (node (lf 19059408916) (lf 1144046259834699888) (lf 19059408916) (lf 19059408916)) (node (lf 14564335813) (lf 112163071557696) (lf 14564335813) (lf 14564335813)) (node (lf 1925227) (lf 138005219033136) (lf 1925227) (lf 1925227)) (node (lf 3391821) (lf 747678905225494548) (lf 3391821) (lf 3391821))) (node (node (lf 3825606665) (lf 1080947480969461784) (lf 3825606665) (lf 3825606665)) (node (lf 15101206733) (lf 1135039055815114830) (lf 15101206733) (lf 15101206733)) (node (lf 62129856913489) (lf 1108013062084804712) (lf 62129856913489) (lf 62129856913489)) (node (lf 3539325) (lf 7674593222366639472676) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1138821) (lf 10201096216) (lf 8560118002699601379364) (lf 1138821)) (node (lf 90673421238057828838834188) (lf 8264916051025648255006) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7852417093) (lf 738675560167014408) (lf 7852417093) (lf 7852417093)) (node (lf 1085498367919587536) (lf 7674512142180183867400) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 7453250302387237781643) (lf 1144008874291871788) (lf 936857579513495600) (lf 7453250302387237781643)) (node (lf 9002839869819446395028) (lf 8264952087519248678956) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101305037) (lf 882790748645785614) (lf 15101305037) (lf 15101305037)) (node (lf 1139548161054703804) (lf 6051198665889813790732) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10256777027746147745798) (lf 1135012670153392192) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 17114325167) (lf 1080959575597367342) (lf 17114325167) (lf 17114325167)) (node (lf 7315693605) (lf 1098968479434702884) (lf 7315693605) (lf 7315693605)) (node (lf 3408159) (lf 7674593210272011567118) (lf 3408159) (lf 3408159))) (node (node (lf 123158188507288) (lf 7895981166252251250712) (lf 123158188507288) (lf 123158188507288)) (node (lf 1679437) (lf 139652339056726) (lf 1679437) (lf 1679437)) (node (lf 132507057823949) (lf 936856485035114564) (lf 132507057823949) (lf 132507057823949)) (node (lf 3277145) (lf 7674737328758622568468) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1409359877) (lf 1134990677303123992) (lf 8781587017975575740452) (lf 1409359877)) (node (lf 91276186993368266130636814) (lf 9297969747952281223198) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 65426781003799) (lf 1044920334828765192) (lf 65426781003799) (lf 65426781003799)) (node (lf 13724936101522781798452) (lf 7969732104954111623176) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 25840603750407) (lf 12080144436) (lf 1071984262045827120) (lf 25840603750407)) (node (lf 516139) (lf 8855301941074556616748) (lf 516139) (lf 516139)) (node (lf 17114603743) (lf 85222083657748) (lf 17114603743) (lf 17114603743)) (node (lf 8523751521) (lf 7969741114352389636108) (lf 8523751521) (lf 8523751521))) (node (node (lf 48929945329673) (lf 1144026466477916236) (lf 48929945329673) (lf 48929945329673)) (node (lf 1663171) (lf 138550545711156) (lf 1663171) (lf 1663171)) (node (lf 7986815079) (lf 1130531060959739942) (lf 7986815079) (lf 7986815079)) (node (lf 3211569) (lf 8560172033800502018062) (lf 3211569) (lf 3211569))) (node (node (lf 1026919682631049378) (lf 7527082313574408159256) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 130306960629957) (lf 1135012667535769664) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826572574827) (lf 1130533262130511942) (lf 69826572574827) (lf 69826572574827)) (node (lf 3211625) (lf 7674593214670058078230) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13221798021) (lf 864777994370547742) (lf 1098969576328527910) (lf 13221798021)) (node (lf 4362477613) (lf 9371810767442782191646) (lf 4362477613) (lf 4362477613)) (node (lf 1777753) (lf 738675560435449868) (lf 1777753) (lf 1777753)) (node (lf 17114783975) (lf 972852292208689160) (lf 17114783975) (lf 17114783975))) (node (node (lf 14026924169) (lf 12886237248) (lf 9002902928456405270596) (lf 14026924169)) (node (lf 1400987) (lf 9371909854331165917228) (lf 1400987) (lf 1400987)) (node (lf 843877) (lf 1130534358286712852) (lf 843877) (lf 843877)) (node (lf 3326211) (lf 7969885229540465754124) (lf 3326211) (lf 3326211))) (node (node (lf 101715094446217) (lf 1144031966183538774) (lf 101715094446217) (lf 101715094446217)) (node (lf 14430036103) (lf 1080962874132250676) (lf 14430036103) (lf 14430036103)) (node (lf 16577781927) (lf 138002668585008) (lf 16577781927) (lf 16577781927)) (node (lf 3178821) (lf 6124994653782087483412) (lf 3178821) (lf 3178821))) (node (node (lf 3825606695) (lf 864774696573861912) (lf 3825606695) (lf 3825606695)) (node (lf 100949364644900102929465358) (lf 8855401037858544992332) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1144046262788374758) (lf 1130531064315183192) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3162487) (lf 8560181045397803286550) (lf 3162487) (lf 3162487)))) (node (node (node (lf 13355786375) (lf 810742501865848876) (lf 8560262118987189125158) (lf 13355786375)) (node (lf 64324987297813) (lf 9371954882630858309662) (lf 64324987297813) (lf 64324987297813)) (node (lf 1558312547588390986) (lf 1044920335097200652) (lf 1558312547588390986) (lf 1558312547588390986)) (node (lf 135256306548920) (lf 8707800026287440527368) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 1220629) (lf 16912769148) (lf 9076843028238220197958) (lf 1220629)) (node (lf 12953559213) (lf 131953073193006) (lf 12953559213) (lf 12953559213)) (node (lf 1892547) (lf 1130537656955863062) (lf 1892547) (lf 1892547)) (node (lf 3211535) (lf 7231799294908138962958) (lf 3211535) (lf 3211535))) (node (node (lf 34636696838159) (lf 6346391613663047041048) (lf 34636696838159) (lf 34636696838159)) (node (lf 14564237449) (lf 131954281152576) (lf 14564237449) (lf 14564237449)) (node (lf 16040943819) (lf 1130512370469748792) (lf 16040943819) (lf 16040943819)) (node (lf 3408207) (lf 7969741118750436147220) (lf 3408207) (lf 3408207))) (node (node (lf 3154485291) (lf 8855401009271242670104) (lf 3154485291) (lf 3154485291)) (node (lf 15101206733) (lf 9298167937122211463254) (lf 15101206733) (lf 15101206733)) (node (lf 62129856716849) (lf 1099008061853302892) (lf 62129856716849) (lf 62129856716849)) (node (lf 3506559) (lf 8781397866791225835556) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1138823) (lf 864774695835664408) (lf 7674728330355460833316) (lf 1138823)) (node (lf 130303739076749) (lf 95668115193886) (lf 130303739076749) (lf 130303739076749)) (node (lf 7852466197) (lf 85221278351368) (lf 7852466197) (lf 7852466197)) (node (lf 132507124957392) (lf 675614714117668872) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 9887797121270128132100) (lf 11677491246) (lf 1071965570347876400) (lf 9887797121270128132100)) (node (lf 4362543157) (lf 105564659515436) (lf 4362543157) (lf 4362543157)) (node (lf 1826911) (lf 936833944174329870) (lf 1826911) (lf 1826911)) (node (lf 2089087) (lf 7305577262904345001996) (lf 2089087) (lf 2089087))) (node (node (lf 7895918115861830975622) (lf 1144019866924638272) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362543153) (lf 9298122879135705120814) (lf 4362543153) (lf 4362543153)) (node (lf 15906709733) (lf 137999849750566) (lf 15906709733) (lf 15906709733)) (node (lf 3522847) (lf 882783596853985294) (lf 3522847) (lf 3522847))) (node (node (lf 417827) (lf 6641611576436974796824) (lf 417827) (lf 417827)) (node (lf 59928820162629) (lf 138554572243056) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057627309) (lf 1130531062973005892) (lf 132507057627309) (lf 132507057627309)) (node (lf 3440987) (lf 8707800032884510294036) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2483134469) (lf 1144021517937393688) (lf 8707836070477622345764) (lf 2483134469)) (node (lf 131403384938639) (lf 10603839518) (lf 131403384938639) (lf 131403384938639)) (node (lf 103367511432038939215151126) (lf 1071941932593037320) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980549861) (lf 9076536749378697986056) (lf 16980549861) (lf 16980549861))) (node (node (lf 9961593105863866925062) (lf 918833285130903604) (lf 8560172056890246201400) (lf 9961593105863866925062)) (node (lf 11585104751533025017898) (lf 7896125292435443646508) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 17114587295) (lf 891797948303196180) (lf 17114587295) (lf 17114587295)) (node (lf 8389533761) (lf 891789696731316236) (lf 8389533761) (lf 8389533761))) (node (node (lf 10330573011789929414664) (lf 117660831105102) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 5167947781) (lf 7896071253637961613364) (lf 5167947781) (lf 5167947781)) (node (lf 7449927751) (lf 1130534359494672422) (lf 7449927751) (lf 7449927751)) (node (lf 3309875) (lf 8560181040999756775438) (lf 3309875) (lf 3309875))) (node (node (lf 1368103) (lf 8855247886883911794712) (lf 1368103) (lf 1368103)) (node (lf 8707800064226900869260) (lf 9298122889031309770816) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826438324303) (lf 1130537660177088582) (lf 69826438324303) (lf 69826438324303)) (node (lf 3195245) (lf 891795194289455126) (lf 3195245) (lf 3195245)))) (node (node (node (lf 1543577607) (lf 107212987547678) (lf 8707691956389057855526) (lf 1543577607)) (node (lf 11216124835161333678124) (lf 9298077834343338311710) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 6510288921) (lf 85221546786828) (lf 6510288921) (lf 6510288921)) (node (lf 16577896681) (lf 7231952413996934955016) (lf 16577896681) (lf 16577896681))) (node (node (lf 1712269) (lf 1335374) (lf 8781587035567761784900) (lf 1712269)) (node (lf 1548349) (lf 9372026947921477763116) (lf 1548349) (lf 1548349)) (node (lf 843811) (lf 747682760361295894) (lf 843811) (lf 843811)) (node (lf 3514795) (lf 8560226075896518934540) (lf 3514795) (lf 3514795))) (node (node (lf 14564139161) (lf 1135030259721961539) (lf 14564139161) (lf 14564139161)) (node (lf 15637995717) (lf 8855401024664405458996) (lf 15637995717) (lf 15637995717)) (node (lf 1621357445551800420) (lf 138004279394352) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3342661) (lf 7674521155976508391444) (lf 3342661) (lf 3342661))) (node (node (lf 7046897703) (lf 9298023787849274884120) (lf 7046897703) (lf 7046897703)) (node (lf 62127843434573) (lf 9371954907919625748556) (lf 62127843434573) (lf 62127843434573)) (node (lf 1144046262788341934) (lf 1130537661385048152) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3309943) (lf 8560262110191096102934) (lf 3309943) (lf 3309943)))) (node (node (node (lf 11208417415) (lf 918828887084204067) (lf 882806686598234160) (lf 11208417415)) (node (lf 101716973740197) (lf 95669054717996) (lf 101716973740197) (lf 101716973740197)) (node (lf 2056413) (lf 1071941932861472780) (lf 2056413) (lf 2056413)) (node (lf 1040507) (lf 8707836055084459556872) (lf 1040507) (lf 1040507))) (node (node (lf 204821) (lf 17046683715) (lf 8781623070961850581072) (lf 204821)) (node (lf 16980091053) (lf 7896071250339426730030) (lf 16980091053) (lf 16980091053)) (node (lf 1925283) (lf 137999715532836) (lf 1925283) (lf 1925283)) (node (lf 3162391) (lf 6125057700878335901710) (lf 3162391) (lf 3162391))) (node (node (lf 1288081174635470862) (lf 7084261376612771282968) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 15638077577) (lf 123158993305676) (lf 15638077577) (lf 15638077577)) (node (lf 68727060930605) (lf 1130522266074546232) (lf 68727060930605) (lf 68727060930605)) (node (lf 3211601) (lf 936830091722620948) (lf 3211601) (lf 3211601))) (node (node (lf 11745452171) (lf 9298167903037351002136) (lf 11745452171) (lf 11745452171)) (node (lf 1974481) (lf 9372081014206750490710) (lf 1974481) (lf 1974481)) (node (lf 7584194641) (lf 1130538762373087342) (lf 7584194641) (lf 7584194641)) (node (lf 131954482479139) (lf 891802890870849572) (lf 131954482479139) (lf 131954482479139))))) (node (node (node (node (lf 1204363) (lf 89620398850072) (lf 7674737337554715590692) (lf 1204363)) (node (lf 1062952877763674252) (lf 8855220868584682405918) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1531287650886631444) (lf 882790748243132424) (lf 1531287650886631444) (lf 1531287650886631444)) (node (lf 16577896691) (lf 7969669054559328321544) (lf 16577896691) (lf 16577896691))) (node (node (lf 11610988677) (lf 878307492130979886) (lf 1062963868517138480) (lf 11610988677)) (node (lf 12953526453) (lf 123156845821996) (lf 12953526453) (lf 12953526453)) (node (lf 6510338079) (lf 1062934733740933134) (lf 6510338079) (lf 6510338079)) (node (lf 1148555360443678942) (lf 738667307924226060) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1253401) (lf 112163272900684) (lf 1253401) (lf 1253401)) (node (lf 106115624304824) (lf 9372026949020989390894) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443613413) (lf 1130511269750145062) (lf 16443613413) (lf 16443613413)) (node (lf 3211559) (lf 1044913185855242254) (lf 3211559) (lf 3211559))) (node (node (lf 1466531) (lf 783709903281045528) (lf 1466531) (lf 1466531)) (node (lf 12249124497688531386436) (lf 7896125303430559924288) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 139104127393965) (lf 1130534361507938372) (lf 139104127393965) (lf 139104127393965)) (node (lf 3375457) (lf 6125057705276382412822) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9463472261) (lf 783713199668355102) (lf 9076843009546522525732) (lf 9463472261)) (node (lf 1071961176664260750) (lf 138549069316126) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 122609976533143) (lf 1107970729612066824) (lf 122609976533143) (lf 122609976533143)) (node (lf 1135041812513980596) (lf 7674593206973476683784) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 11745222791) (lf 963869282075697204) (lf 8560226100085774745656) (lf 11745222791)) (node (lf 1548443) (lf 9371864818334892130348) (lf 1548443) (lf 1548443)) (node (lf 6510288977) (lf 1130517865612050452) (lf 6510288977) (lf 6510288977)) (node (lf 1729450434148171840) (lf 1071933684510490636) (lf 1729450434148171840) (lf 1729450434148171840))) (node (node (lf 10268893333) (lf 138546787237955) (lf 10268893333) (lf 10268893333)) (node (lf 1026932878448541828) (lf 9371810779537410097204) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040927463) (lf 1130538757541249062) (lf 16040927463) (lf 16040927463)) (node (lf 3522869) (lf 8781587005880947834894) (lf 3522869) (lf 3522869))) (node (node (lf 126455515504802) (lf 112160387203096) (lf 126455515504802) (lf 126455515504802)) (node (lf 61028331806791) (lf 9371954901322555981888) (lf 61028331806791) (lf 61028331806791)) (node (lf 110620845065368920025317422) (lf 1062963871671484496) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3162479) (lf 1107967979624464406) (lf 3162479) (lf 3162479)))) (node (node (node (lf 2617368583) (lf 1080971123556745246) (lf 9002893904764476096550) (lf 2617368583)) (node (lf 16308936883) (lf 1134993975838097438) (lf 16308936883) (lf 16308936883)) (node (lf 1777879) (lf 882790748511567884) (lf 1777879) (lf 1777879)) (node (lf 16577798329) (lf 8707691939896383438856) (lf 16577798329) (lf 16577798329))) (node (node (lf 1543675923) (lf 14362001475) (lf 9076861041537218084932) (lf 1543675923)) (node (lf 8389140541) (lf 7896017207143898185774) (lf 8389140541) (lf 8389140541)) (node (lf 106994141370981130044981282) (lf 1130511268676403222) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227913) (lf 8781695091172493295628) (lf 3227913) (lf 3227913))) (node (node (lf 1269907) (lf 1135039060579942512) (lf 1269907) (lf 1269907)) (node (lf 14027382921) (lf 9371954894725486215220) (lf 14027382921) (lf 14027382921)) (node (lf 16175145189) (lf 138004682096688) (lf 16175145189) (lf 16175145189)) (node (lf 3260743) (lf 738671705970737172) (lf 3260743) (lf 3260743))) (node (node (lf 7046832165) (lf 8855355973274968883224) (lf 7046832165) (lf 7046832165)) (node (lf 1513271052884099148) (lf 1008923970718318670) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 7584211053) (lf 1071984265065775208) (lf 7584211053) (lf 7584211053)) (node (lf 3219847) (lf 747687701318516772) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1122313) (lf 107213927071788) (lf 1062950674377408560) (lf 1122313)) (node (lf 103916265447573) (lf 8264925065921484406828) (lf 103916265447573) (lf 103916265447573)) (node (lf 2056415) (lf 698139315632504846) (lf 2056415) (lf 2056415)) (node (lf 2089211) (lf 639588116121894924) (lf 2089211) (lf 2089211))) (node (node (lf 83572884127876) (lf 105558351306816) (lf 9076843033735778336848) (lf 83572884127876)) (node (lf 8523358271) (lf 9371810776238875213870) (lf 8523358271) (lf 8523358271)) (node (lf 8929278100447367282850) (lf 1130512369127571492) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424537) (lf 7674584203072756809742) (lf 3424537) (lf 3424537))) (node (node (lf 1302681) (lf 9297870665461944008728) (lf 1302681) (lf 1302681)) (node (lf 1044949476048404616) (lf 14362001486) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 110016382146554406048989228) (lf 1130533261190987832) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3375445) (lf 1098959680723877908) (lf 3375445) (lf 3375445))) (node (node (lf 26941055082509) (lf 9372080980121890029592) (lf 26941055082509) (lf 26941055082509)) (node (lf 942163) (lf 9372081028500401651824) (lf 942163) (lf 942163)) (node (lf 7584161841) (lf 6124958618387998687240) (lf 7584161841) (lf 7584161841)) (node (lf 774708756306296856) (lf 1062939679261065252) (lf 774708756306296856) (lf 774708756306296856)))))) (node (node (node (node (node (lf 286727) (lf 810731500307120152) (lf 7305739405685070168100) (lf 286727)) (node (lf 90673421238059478307651620) (lf 7527046288075924013086) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1089988771729391762) (lf 698139315229851656) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 132507192107217) (lf 6124985639985762959368) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1253513) (lf 1080971124496269356) (lf 1044942872669356080) (lf 1253513)) (node (lf 6936804533563976614036) (lf 7527082324569524437036) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2056395) (lf 85221681004558) (lf 2056395) (lf 2056395)) (node (lf 14020088513050675347516) (lf 8559928838321111941132) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 17044108140563) (lf 1008911880586788928) (lf 9076861061328427384936) (lf 17044108140563)) (node (lf 12953575583) (lf 9371864819434403758126) (lf 12953575583) (lf 12953575583)) (node (lf 7047258149) (lf 1130533259848810532) (lf 7047258149) (lf 7047258149)) (node (lf 3490077) (lf 9076536752677232869390) (lf 3490077) (lf 3490077))) (node (node (lf 1843353) (lf 7084324427007554584600) (lf 1843353) (lf 1843353)) (node (lf 15772262603) (lf 123159664394326) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639725) (lf 1130538758749208632) (lf 139104127639725) (lf 139104127639725)) (node (lf 3408215) (lf 9002839851673342902292) (lf 3408215) (lf 3408215)))) (node (node (node (lf 7158066364012550996100) (lf 1080947480969371672) (lf 9076689887159191650340) (lf 7158066364012550996100)) (node (lf 61026184060967) (lf 7896017198347805163550) (lf 61026184060967) (lf 61026184060967)) (node (lf 48934106488855) (lf 1130517864806744072) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566579) (lf 6789140484234552836104) (lf 8389566579) (lf 8389566579))) (node (node (lf 1171471) (lf 1080959575597277230) (lf 1071975465952673840) (lf 1171471)) (node (lf 499755) (lf 864785691690139692) (lf 499755) (lf 499755)) (node (lf 6375989279) (lf 738675560972320788) (lf 6375989279) (lf 6375989279)) (node (lf 8523849841) (lf 7231871351402665394188) (lf 8523849841) (lf 8523849841))) (node (node (lf 48929945346057) (lf 1080976073842098252) (lf 48929945346057) (lf 48929945346057)) (node (lf 680003) (lf 117659824472116) (lf 680003) (lf 680003)) (node (lf 15369543845) (lf 972868789379727398) (lf 15369543845) (lf 15369543845)) (node (lf 3506477) (lf 7305793436785970806798) (lf 3506477) (lf 3506477))) (node (node (lf 125906229502117) (lf 9371729699350954491928) (lf 125906229502117) (lf 125906229502117)) (node (lf 112713566560397) (lf 963875879145553984) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298226494919463764140) (lf 1044943975603830854) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3195235) (lf 7969732112650693017622) (lf 3195235) (lf 3195235)))) (node (node (node (lf 13221601413) (lf 10603749406) (lf 936839987327270950) (lf 13221601413)) (node (lf 4362477615) (lf 8265006123018195828766) (lf 4362477615) (lf 4362477615)) (node (lf 9076770979996205891734) (lf 666609718919331852) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13798732086116386390102) (lf 828737101985349640) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 9597722761) (lf 1135014320561684532) (lf 9076861034940148318264) (lf 9597722761)) (node (lf 2056383) (lf 8265105209906579554348) (lf 2056383) (lf 2056383)) (node (lf 15101305041) (lf 1062934734143586324) (lf 15101305041) (lf 15101305041)) (node (lf 3260675) (lf 8560172032700990390284) (lf 3260675) (lf 3260675))) (node (node (lf 119307280507017) (lf 1135024762163740739) (lf 119307280507017) (lf 119307280507017)) (node (lf 12027736550504384708614) (lf 9371864822732938641460) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911047) (lf 108862053597232) (lf 16040911047) (lf 16040911047)) (node (lf 3375425) (lf 8781695092272004923406) (lf 3375425) (lf 3375425))) (node (node (lf 3825524773) (lf 138548666662936) (lf 3825524773) (lf 3825524773)) (node (lf 61028197523471) (lf 1080976068271784012) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203907735727) (lf 1130537660848177232) (lf 140203907735727) (lf 140203907735727)) (node (lf 3482023) (lf 7305793441184017317910) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9597689991) (lf 783720896249823267) (lf 8560226090190170095654) (lf 9597689991)) (node (lf 31339638579221) (lf 9371909846634584522782) (lf 31339638579221) (lf 31339638579221)) (node (lf 778323) (lf 1130517865075179532) (lf 778323) (lf 778323)) (node (lf 15638143161) (lf 8707754990291166740488) (lf 15638143161) (lf 15638143161))) (node (node (lf 12013723795) (lf 16107462768) (lf 8560262136579375169606) (lf 12013723795)) (node (lf 8389107757) (lf 11677581358) (lf 8389107757) (lf 8389107757)) (node (lf 1876131) (lf 1062934734277804054) (lf 1876131) (lf 1876131)) (node (lf 3244301) (lf 8559955861018387841038) (lf 3244301) (lf 3244301))) (node (node (lf 19059408908) (lf 1144052854756982908) (lf 19059408908) (lf 19059408908)) (node (lf 15638077637) (lf 12885540928) (lf 15638077637) (lf 15638077637)) (node (lf 7449976939) (lf 882806692436803640) (lf 7449976939) (lf 7449976939)) (node (lf 3440973) (lf 6789149498030877360148) (lf 3440973) (lf 3440973))) (node (node (lf 7046897713) (lf 1134990677303214104) (lf 7046897713) (lf 7046897713)) (node (lf 16174948557) (lf 1144046255204073550) (lf 16174948557) (lf 16174948557)) (node (lf 62129856913457) (lf 1130538761970434152) (lf 62129856913457) (lf 62129856913457)) (node (lf 3359103) (lf 7969741127546529169444) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1204357) (lf 13087473688) (lf 8707691955289546227748) (lf 1204357)) (node (lf 90673421238059478307602444) (lf 8855211861385427648542) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5570600981) (lf 1130493675550572552) (lf 5570600981) (lf 5570600981)) (node (lf 132507124990184) (lf 7969660047360073564168) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1155085) (lf 1144008871808360492) (lf 972886377069330480) (lf 1155085)) (node (lf 9002857884217955877012) (lf 8855247897879028072492) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16980386013) (lf 1130511268139532302) (lf 16980386013) (lf 16980386013)) (node (lf 1139548161054572732) (lf 6124985642184786214924) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 118208171532435) (lf 1135012667535679552) (lf 118208171532435) (lf 118208171532435)) (node (lf 17114325151) (lf 1144009971320078382) (lf 17114325151) (lf 17114325151)) (node (lf 7852564549) (lf 1107975678689460260) (lf 7852564549) (lf 7852564549)) (node (lf 3440927) (lf 7969741115451901263886) (lf 3440927) (lf 3440927))) (node (node (lf 303139) (lf 8855211858086892765208) (lf 303139) (lf 303139)) (node (lf 44535388921925) (lf 131956428636256) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507057823917) (lf 1130517868833275972) (lf 132507057823917) (lf 132507057823917)) (node (lf 3342681) (lf 7969885233938512265236) (lf 3342681) (lf 3342681)))) (node (node (node (lf 2483101701) (lf 1135014318682636312) (lf 9002947946860493013028) (lf 2483101701)) (node (lf 91277957943850287122169870) (lf 9371756724247253647390) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 65426780905495) (lf 1130531058946473992) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980549875) (lf 8560027915313891016712) (lf 16980549875) (lf 16980549875))) (node (node (lf 43433863667727) (lf 13087703092) (lf 1108015258624950320) (lf 43433863667727)) (node (lf 1007679) (lf 9298023798844391161900) (lf 1007679) (lf 1007679)) (node (lf 15101321375) (lf 137998641790996) (lf 15101321375) (lf 15101321375)) (node (lf 8523751489) (lf 8560036924712169029644) (lf 8523751489) (lf 8523751489))) (node (node (lf 48932092846101) (lf 1144026463994478659) (lf 48932092846101) (lf 48932092846101)) (node (lf 1728707) (lf 139650057355316) (lf 1728707) (lf 1728707)) (node (lf 7047274567) (lf 1062940781927301158) (lf 7047274567) (lf 7047274567)) (node (lf 3244337) (lf 8707745986390446866446) (lf 3244337) (lf 3244337))) (node (node (lf 1026915284114751620) (lf 810731501045317656) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 130305886822541) (lf 1144019866924728384) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826572574799) (lf 1071965573368102982) (lf 69826572574799) (lf 69826572574799)) (node (lf 3228009) (lf 8560036930209727168534) (lf 3228009) (lf 3228009)))) (node (node (node (lf 7231862348606289805445) (lf 878307491057238046) (lf 7231952430489609371686) (lf 7231862348606289805445)) (node (lf 7583703085) (lf 7896125284738862252062) (lf 7583703085) (lf 7583703085)) (node (lf 6510288983) (lf 1130493675819008012) (lf 6510288983) (lf 6510288983)) (node (lf 17114783959) (lf 1044909887320358920) (lf 17114783959) (lf 17114783959))) (node (node (lf 1712271) (lf 12885450816) (lf 7969930296323065118788) (lf 1712271)) (node (lf 2056363) (lf 9298167914032467279916) (lf 2056363) (lf 2056363)) (node (lf 876645) (lf 1130537656821645332) (lf 876645) (lf 876645)) (node (lf 3350935) (lf 8560181039900245147660) (lf 3350935) (lf 3350935))) (node (node (lf 119307280490633) (lf 1080987066810892384) (lf 119307280490633) (lf 119307280490633)) (node (lf 15503777927) (lf 1135006070466002996) (lf 15503777927) (lf 15503777927)) (node (lf 15503777959) (lf 118757658394672) (lf 15503777959) (lf 15503777959)) (node (lf 3195205) (lf 675621311187435540) (lf 3195205) (lf 3195205))) (node (node (lf 3288653833) (lf 7896071238244798824472) (lf 3288653833) (lf 3288653833)) (node (lf 100949364644899552838074382) (lf 9298122895628379537484) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9372026984762366017710) (lf 1062968269717995608) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3211639) (lf 7969930271034297679894) (lf 3211639) (lf 3211639)))) (node (node (node (lf 10134610055) (lf 13087637548) (lf 8707836071577133973542) (lf 10134610055)) (node (lf 93089501971846011145191444) (lf 9298239963929923944478) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1827037) (lf 1130531059214909452) (lf 1827037) (lf 1827037)) (node (lf 135255501242552) (lf 9002947931467330224136) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 1677893651) (lf 16912449603) (lf 9076861042636729712710) (lf 1677893651)) (node (lf 16980123837) (lf 138550143057966) (lf 16980123837) (lf 16980123837)) (node (lf 1892515) (lf 747687708499165220) (lf 1892515) (lf 1892515)) (node (lf 3244303) (lf 7305586271203111387150) (lf 3244303) (lf 3244303))) (node (node (lf 1288063580368977934) (lf 6420178589958019465240) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 15637979273) (lf 138551351017536) (lf 15637979273) (lf 15637979273)) (node (lf 9224444023324234301610) (lf 936849887965347896) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3457359) (lf 8560036929110215540756) (lf 3457359) (lf 3457359))) (node (node (lf 11745468587) (lf 9298122867041077215256) (lf 11745468587) (lf 11745468587)) (node (lf 16174948557) (lf 9371954913417183887446) (lf 16174948557) (lf 16174948557)) (node (lf 7584194665) (lf 1130537662727225452) (lf 7584194665) (lf 7584194665)) (node (lf 3211649) (lf 9002758795676143108132) (lf 3211649) (lf 3211649))))) (node (node (node (node (lf 1204359) (lf 878307490654584856) (lf 7969876235535350530084) (lf 1204359)) (node (lf 846771849111306380) (lf 7084333437505344225310) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7852302357) (lf 137997836484616) (lf 7852302357) (lf 7852302357)) (node (lf 132506990739664) (lf 6789077433839769534472) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 11610988683) (lf 13087653934) (lf 1107994367903711280) (lf 11610988683)) (node (lf 35737953542169) (lf 112161729380396) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510338135) (lf 1130517865209397262) (lf 6510338135) (lf 6510338135)) (node (lf 8523800687) (lf 7305586270103599759372) (lf 8523800687) (lf 8523800687))) (node (node (lf 963857191877664914) (lf 1144021520621748288) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 11806208975238779568176) (lf 9371909855430677545006) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443580645) (lf 828753601303609382) (lf 16443580645) (lf 16443580645)) (node (lf 3178789) (lf 891790796242944014) (lf 3178789) (lf 3178789))) (node (node (lf 1351843) (lf 95667712540696) (lf 1351843) (lf 1351843)) (node (lf 44535388872717) (lf 139654083887216) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127590605) (lf 1062957274601717828) (lf 139104127590605) (lf 139104127590605)) (node (lf 3473755) (lf 8560262109091584475156) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4630618117) (lf 774708756708950046) (lf 9076770951952484466724) (lf 4630618117)) (node (lf 855780147877691534) (lf 117658348077086) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 135804250415303) (lf 1130534357481406472) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980549813) (lf 747672308155727880) (lf 16980549813) (lf 16980549813))) (node (node (lf 9961593105864873598982) (lf 98961281540148) (lf 8781532985775163473976) (lf 9961593105864873598982)) (node (lf 1564861) (lf 8265060173910305767468) (lf 1564861) (lf 1564861)) (node (lf 1843297) (lf 891794098334777364) (lf 1843297) (lf 1843297)) (node (lf 8389402689) (lf 936825693676109836) (lf 8389402689) (lf 8389402689))) (node (node (lf 10330573028832560988180) (lf 131948912164899) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 11953940561512599404548) (lf 8265006135112823734324) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7986798663) (lf 1098969578946330662) (lf 7986798663) (lf 7986798663)) (node (lf 3326259) (lf 9076689875064563744782) (lf 3326259) (lf 3326259))) (node (node (lf 10847144907794593103878) (lf 9297969744653746339864) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8707854109071898132620) (lf 9371909865326282195008) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826438291535) (lf 1130522267685158992) (lf 69826438291535) (lf 69826438291535)) (node (lf 3244397) (lf 936831191234248726) (lf 3244397) (lf 3244397)))) (node (node (node (lf 2617319431) (lf 963859941058854942) (lf 7674728331454972461094) (lf 2617319431)) (node (lf 1466419) (lf 9371864810638310735902) (lf 1466419) (lf 1466419)) (node (lf 1549291054346977304) (lf 137998104920076) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 16577896665) (lf 7674674271766769500168) (lf 16577896665) (lf 16577896665))) (node (node (lf 1712265) (lf 639043) (lf 8781623064364780814404) (lf 1712265)) (node (lf 4362575925) (lf 9372080991117006307372) (lf 4362575925) (lf 4362575925)) (node (lf 942187) (lf 85222217875478) (lf 942187) (lf 942187)) (node (lf 3547567) (lf 8781587004781436207116) (lf 3547567) (lf 3547567))) (node (node (lf 119309428007049) (lf 1144037461594194016) (lf 119309428007049) (lf 119309428007049)) (node (lf 13356277897) (lf 9298122882434240004148) (lf 13356277897) (lf 13356277897)) (node (lf 16175145191) (lf 129752774836272) (lf 16175145191) (lf 16175145191)) (node (lf 3162439) (lf 7969669061156398088212) (lf 3162439) (lf 3162439))) (node (node (lf 7046750217) (lf 9371810764144247308312) (lf 7046750217) (lf 7046750217)) (node (lf 62128917192783) (lf 9298239989218691383372) (lf 62128917192783) (lf 62128917192783)) (node (lf 1144045712696983726) (lf 1130538760896692312) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3342711) (lf 8707836062781040951318) (lf 3342711) (lf 3342711)))) (node (node (node (lf 13355901063) (lf 918828892922937388) (lf 936849882931986480) (lf 13355901063)) (node (lf 101716973740181) (lf 7084333445201925619756) (lf 101716973740181) (lf 101716973740181)) (node (lf 1810587) (lf 1130534357749841932) (lf 1810587) (lf 1810587)) (node (lf 1007731) (lf 9076861008551869251592) (lf 1007731) (lf 1007731))) (node (node (lf 3556974613) (lf 17047249022) (lf 9076770976141740277840) (lf 3556974613)) (node (lf 1564735) (lf 8265006131814288850990) (lf 1564735) (lf 1564735)) (node (lf 1990851) (lf 828752501791981604) (lf 1990851) (lf 1990851)) (node (lf 3277079) (lf 738668407435853838) (lf 3277079) (lf 3277079))) (node (node (lf 10551960982613777367054) (lf 7526983234382605828120) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 15638143113) (lf 131955086458956) (lf 15638143113) (lf 15638143113)) (node (lf 62129722466349) (lf 1044936279022436408) (lf 62129722466349) (lf 62129722466349)) (node (lf 3244369) (lf 972858889278455828) (lf 3244369) (lf 3244369))) (node (node (lf 15772016811) (lf 9371954879332323426328) (lf 15772016811) (lf 15772016811)) (node (lf 16175079633) (lf 9298240000213807661152) (lf 16175079633) (lf 16175079633)) (node (lf 7584194609) (lf 1130538762775740532) (lf 7584194609) (lf 7584194609)) (node (lf 734173610880778264) (lf 936838887815643172) (lf 734173610880778264) (lf 734173610880778264))))) (node (node (node (node (lf 1335435) (lf 83568118751256) (lf 7969885242734605287460) (lf 1335435)) (node (lf 8707709974640019669132) (lf 9297942726354516951070) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1531287650483863572) (lf 1130511267736879112) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 16443662547) (lf 8707538817509052563464) (lf 16443662547) (lf 16443662547))) (node (node (lf 13758472325) (lf 918829992434565166) (lf 1071971067906097200) (lf 13758472325)) (node (lf 12416622745) (lf 131952938975276) (lf 12416622745) (lf 12416622745)) (node (lf 6376054863) (lf 1130533258372415502) (lf 6376054863) (lf 6376054863)) (node (lf 1148555360443678910) (lf 7305649320498383061004) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 13745439023113) (lf 963882476215304259) (lf 13745439023113) (lf 13745439023113)) (node (lf 1597507) (lf 9372080992216517935150) (lf 1597507) (lf 1597507)) (node (lf 15906676933) (lf 891803996086911014) (lf 15906676933) (lf 15906676933)) (node (lf 3227943) (lf 1071934784022118414) (lf 3227943) (lf 3227943))) (node (node (lf 1351717) (lf 7895990173451506008088) (lf 1351717) (lf 1351717)) (node (lf 12248998395249496195084) (lf 8265060184905422045248) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 9298240007368016167116) (lf 1130537660042870852) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3408225) (lf 738672805482364950) (lf 3408225) (lf 3408225)))) (node (node (node (lf 10000343173) (lf 783713201077731358) (lf 9076861023945032040484) (lf 10000343173)) (node (lf 1071961176664227982) (lf 139648580960286) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804116066455) (lf 1130538755527983112) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023543) (lf 7969741112153366380552) (lf 2023543) (lf 2023543))) (node (node (lf 11745353871) (lf 1008905283517022260) (lf 8781587028970692018232) (lf 11745353871)) (node (lf 2056381) (lf 963864884029276204) (lf 2056381) (lf 2056381)) (node (lf 1585320401457315920) (lf 1130522263658627092) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3162371) (lf 7305739392490930634764) (lf 3162371) (lf 3162371))) (node (node (lf 101715094462613) (lf 138551552344142) (lf 101715094462613) (lf 101715094462613)) (node (lf 1630279) (lf 7896125296833490157620) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 101165472088112) (lf 16577798375) (lf 16577798375)) (node (lf 3359035) (lf 9002947934765865107470) (lf 3359035) (lf 3359035))) (node (node (lf 1035923583015338118) (lf 10201186328) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535523106831) (lf 9298239982621621616704) (lf 44535523106831) (lf 44535523106831)) (node (lf 140203907735787) (lf 1130533262801600592) (lf 140203907735787) (lf 140203907735787)) (node (lf 3244399) (lf 7305739397988488773654) (lf 3244399) (lf 3244399)))) (node (node (node (lf 4764852231) (lf 1134993975838007326) (lf 7674737338654227218470) (lf 4764852231)) (node (lf 16308920467) (lf 1144001175227056158) (lf 16308920467) (lf 16308920467)) (node (lf 14564384921) (lf 1130511268005314572) (lf 14564384921) (lf 14564384921)) (node (lf 16577667257) (lf 8707745983091911983112) (lf 16577667257) (lf 16577667257))) (node (node (lf 5570207763) (lf 14362894422) (lf 7969930297422576746566) (lf 5570207763)) (node (lf 4094074925) (lf 8264952088618760306734) (lf 4094074925) (lf 4094074925)) (node (lf 1892581) (lf 891797948437413910) (lf 1892581) (lf 1892581)) (node (lf 3260681) (lf 9076861010750892507148) (lf 3260681) (lf 3260681))) (node (node (lf 1269899) (lf 1144046255204073507) (lf 1269899) (lf 1269899)) (node (lf 15638143175) (lf 9298239976024551850036) (lf 15638143175) (lf 15638143175)) (node (lf 16175145189) (lf 134150821412912) (lf 16175145189) (lf 16175145189)) (node (lf 3293511) (lf 6789140490831622602772) (lf 3293511) (lf 3293511))) (node (node (lf 3825508361) (lf 9298077831044803428376) (lf 3825508361) (lf 3825508361)) (node (lf 12396716473473078771788) (lf 1080981565829988430) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 62129856946257) (lf 1130534363923857512) (lf 62129856946257) (lf 62129856946257)) (node (lf 3391869) (lf 6789149506826970382372) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1188963496369373188) (lf 963864884029186092) (lf 1071957873766367280) (lf 1188963496369373188)) (node (lf 101716973625493) (lf 8855220876281263800364) (lf 101716973625493) (lf 101716973625493)) (node (lf 1826971) (lf 698140415144149006) (lf 1826971) (lf 1826971)) (node (lf 2056435) (lf 6789041407241773760524) (lf 2056435) (lf 2056435))) (node (node (lf 98966248267922) (lf 107215269249088) (lf 9076861048134287851600) (lf 98966248267922)) (node (lf 4228243487) (lf 918829986730311726) (lf 4228243487) (lf 4228243487)) (node (lf 1876069) (lf 972867689868099620) (lf 1876069) (lf 1876069)) (node (lf 3375389) (lf 7969732108252646506510) (lf 3375389) (lf 3375389))) (node (node (lf 12953313433) (lf 9371657641756916432920) (lf 12953313433) (lf 12953313433)) (node (lf 1044953874094915720) (lf 15033172046) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 139104396091627) (lf 1071957876786708536) (lf 139104396091627) (lf 139104396091627)) (node (lf 3391829) (lf 7674674278363839266836) (lf 3391829) (lf 3391829))) (node (node (lf 59926672416805) (lf 6420241643651337650206) (lf 59926672416805) (lf 59926672416805)) (node (lf 679955) (lf 85221278965768) (lf 679955) (lf 679955)) (node (lf 62129454063665) (lf 8559928836122088685576) (lf 62129454063665) (lf 62129454063665)) (node (lf 774702703288090648) (lf 1071946878650023972) (lf 774702703288090648) (lf 774702703288090648)))))))
set_option maxRecDepth 524288 in
private def p31372 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1994818902f0c3610bc3a9919c8c87000480e852f1c5601ac8a890310dee40a421291a70ebe1e6c3d887d51c5601ac8a89031033200040e08549205a178c34b855509a2190a37bd1df1ec24074715806b22a240c419191e31f4a0374217919d0eba1f0437b810ca3c738ac0ab806b033200042978323037607042a4902d23c2108c1a3875f0f361ec4332902f0a06178c2aa51e18446045c0b580bf1dfa13541e3875b0dde02da8b1c4b122c546f62a2856909f91be60868645237a1be28efd0091fee079c00051dd819638aa8edc64509a215528ecc12d00fd1d5e3ab87db0db2047c03f51c9a39215528eac1990a9a06f28e9c7570fb61b6403f5151833245423bfc7e10efd47263568642a37f447c18b51b9864646e230fc61f091603a42034e2b9fee38ac0f48000a373109c1a351b780e64512815c5fd000110e6195854f08711f5e03c91428fa70374091810c8f6b1f743da46eb8fb61baa3dfc7d10f7d1cfe100850b07364722085c7e90e7e0ad2000d02b237e0144085807900ee01b47f28fa51c5646dc333865d0cc640a4818902f024e14e4214861b0c8a1f4c3eb87c10e8a1b7c37c8000a36f01b403c91d51c55042e8df8051205640748db810b00d201ac7d28fe50a76199c32e8663205240c48178427234e186c3a94abb8d0a2aea80ac36d2029042e81591bf1c5646e471591b7203a014403a80711f4a042c8e99029024e109c32e86632062111c81791c10a6e186c3af87570ac61e6c3ed89ed0faa1e2c32186ad08ad475e1e391cf09a9474e33391b6821740747d28e2b1dfa05548148427023a042c0a48f60821700b406e810b00fd46de80491b700d6474a37ac5150d8715a430285a289ab14d41e3834482171b643ed86f50dc21d143b086db0fba1b0c191834702160d0c26a80ab001147567f281d3201146de8db8e2aa26f066489b471f8e3e02d28dfd1bf1c5640ac8ea86670cc640a4817836f082240528ead0092356474e8e68fe4a3a30bb410b51cf816a1bbc3ad51cd839a3fda8e5c7db0de91d4e3af87530c8947262b3857ca38f13b42778026a38b17348e1c64909f9470602c91a6a37f40ac8d591b8a37b1d143eb47a78fba1e9c26e46478a6e0c8c8ce842f0ebe191c3a9c79b0fa91b2e36587528f9b1f6c3e651b7a36e40228ddc75f0b7a1e6c3e151b99fca073c7fb400180fe000408651b783ca3fda8dac5690b4546ce11385bca2bf15a42e8413f827e457a8d8c6050a7a17428d7c7010e1946b60fb82d2a357150c8b051a98f3e12fa8d3c3230a6e10941a351a58e9e1d62224c75f089215528d1c47b076146862a28653233f13c42eb44498f361ec2223c44708f211228cec537085e0d1a8cdc6a10bad1c7e38f86ef8fa21bba8ccc00f0016044a8cbc00b02290a463e086f6851b0a4415c828ca26f01e489b47cf89ba190c3d387dd0f9d046e08d8b3b05ce2a1208dc2dd05ae0b6454841178236005c08b5195832e01140d5519385320a544dd45a99d763adc2f28ebc8b4b16a427085a4a3230f9424683ba8e4b1f1c392518f83da08ba8c6c5270365462e0708114a31315a42d35187860a452a8c2c329091a0cf23e4c7dd0f9109de13b80fa83e3066c0f88026a30714ec1a2c3230689460602580fca2ff06642a484fc837f152403581be8e5f1f44397517da2ea1dca8bdc1ef046d1e063ec8780a2f3063c01a8507034545de00487170fb61afa19bc321066d0d061918340a2eb1f6c3ab517388ee12241d9461f8cfe187a8b8c3210a0a0cda8b7c5d103de0b4a30fc61f091545b607080fca2d70e141cf46a3896a0c3c351516985fe02bc0ba4bfb8ac60f9c30b4bf78cfa0c2435146d1886a1b443874bb997ee2ef45dc86a717752fde5fd8bf90d562fda5fdc6af0d6a2fea348c4910d21040e33d868f0d22187428e84fc81ff03fc0078102a2cf065c0208525050206c2362c0090d8a1b0a1a8c07706a1459633e86490d4211e431146fd8fb21bf21a8c32b087e152c1a85163861a1a928b0c199038110e621c8350a2bf038408c46a58cfa1a928aec329032e013401347cb8a3e0eb419e47bd8fb61ef2365c6cb0f9532866518ca109151c663cd87528d9f1b3c38c408d82be02323c6c7c10f19456e2a3854f04714536182831c8e174534385515987961b4e3698710a2af19f435151558ad217328a9c6b3149545462a681c0838706640e1514f81ce044a8a6c7e90f39452e0f7823ca29327ec35989fca28f152c8a2c32b06a1450e195854f06a145060cc854f03851e262ca8788a27f12341f283b2a27b1d44373c7d10dcd1dae3f4876a8f6f1f443db473d891a0eca36bc6d70e7944ee17991398cf61a423a7c7dd0e9d44de2a781c0a26b1edc3e88750a2671e743c2c7e90f091e261f383b48edf1c043cf46d38da61dba368c6d10f1144c61769120a25f1ce43ec87028d3f19f434f512d8e9e1f743d6512b8ad21682894c1ef0471449e27584f10b99449626f84e10b99448e0cd819d05a544860f7821ca23f1d24380c7e10e014476196832f0915446e1fd8434a23309d43d2c1ef05e20b4a38dc3f9091517563ed871a8ba7174c27485d48d831b043d284dc8e531f1c39447df8fc21f7a88bc747222b1fa438547138f461c4a3f3c7e90fcd444e17882188dab1b54383511185b60592887c387076144362b782cd0915) (ReplayFast.packedGroup 6 0xf8c3b991750822469c78286551e0d3d6e77b83630fe3074478040b781a239e2059c0011fc60efc02f80b71fba02cc7f3837706da3fa429783450eb21d6c37286ef0eee1fc2059c001016e3f747f1805f077e021c0598f9d084e0d0c3ac875b0dca1bbc3bb8f5b06de1fc60688fe11d361fc4044803707ba025412280b49eb73f8c00080b7010e3f740598f9d084e3f741df805f06861d6c3bb8fe90bfe1342059c06901a202cc1b78fe51fd102ce74d8fe1006e02cc0b5918b08263d6a7f2c05f077e14bc2ff83450eb61ddc268c4bd07c102de7f1805f00023f943b084d10a7602dc7f6c225036d1d760688e9c816f3f8c0008087016e3e7c7f683771ff2109c1b78ff31fca1d743c68ff72307104433190009fef3e7c7f8812923b53fb67f180011fca1d6c377805f077e3fb411280b503a202240688ea09fdb3f8c000805f077e3fb47fc836d01a2053a7f6cfe300023fec19f844d06f2010c7f291750f5614ec1df91dd1ffa147c25e91e70fab0e3419e40b79fca1d640c8805f077e0c8c03480d1016e3a740b58089231604547ae80db0fa93f8e0008ff71fba3f8c1b1806d06ae3fb47f480d11fc217fc3f88e9b07ba40c43ed513d8a16022401b82012027025489e83369fef00048c18ff706de404c1bb901f1fea089402e80d11d3e00dc1cb8601097a0f8c3ba87730e9e175419b84cd036d460e1b1835701a201b48f581d1044a01748c190191d42022401b8397016a1bb437586e50ee6025412783dca3d701b47fd8ff31d3a14c47fd87db0e9e1eb428285550bca47247ff51e982d6467625b818ca2e30e548b85017a02e0d848ce5017a03e0d5c80b51e79ec245f41ed51e58f1a1d728e6d1a7084a47328f1d1270ca54786247868aa3bf12f400051dd8a0217c42aa51db897a115a8e6c75d0f1a115a8e4c5472289469639b86fea33b0db4809518d891a0ec27f6c3c1228a151c7f65183878245142a39038829f3fec7f9814f1d391f6e01b87da8ef71974801471f9ff210a480146f38a76089438f43df816a0f7c379877aa06f10bc81b4fab9f4e10947d54fa99f3a3ea40e88f9ea2d711e4265479b8f3640347ef81d11fe145a62668336a28300dc29787db234a0d1a0a7c0370fb614bc0a7510d884e10a481350318eee1d42817c7ab0aa940b61e083bf204940ae25a817aa05312b4265501d8712023267eccfb19fa122a059c05f077e3a6c7f087f1011202cc37686ef0e9e1d6c80ac337099a0d12804c7510eee0f742ff8ef6816f017c7f2875b0dde02cc05b8089044a3a727fbd0211fc607447fa47f19d360e5c7f047e98a5e0d123f0c52f0bfe0d143eed17d07c11f6e1cb91708fb319c430e866e8fab00cc36247d18cb6198431184fc8f8f0efc1de8f028f83179411587a987822c323cdc79b1ff607347f4479b83aa079c7ee47998a92070a38fc71f036d1e5e7fa85ff2041187e88e861e8f2b01d43ea464780c6191a3a5c681221904f609e916c8e7f178439f427786464672071c0e304ed1d161e9916a8d0f19cc34341a3831e068a0dbc191036d0d1e19183468d3319d434c434386460d0a1a4c32306911c563a587148e131d2c38446c78e8a1b1a366c7450d991cce3a287328de71d1437946e18e8a1b82364c79b0d911d7e3cd875e8de31e6c37846e98f361ba23b4c7c70ed11ce63ec87388e6b1f8439a47658fc21d9239bc7e90e6d1e4e3e087f08eef1f443bb46e58fba1b9235fc7db0d7d13763d484dc88db1e6423647918f2a11b23a0c79708d91cde3c8846c8e6b1e4c23642b58e820ad212cc73504b11b1e39b825880131b1c00446bf8d7e0022364c6c900111b3636680089fcb14ec03283bf0689135602f84d49f4b065c8c641bf833206fa7b0c06523051a4633d86909dfb129c8b447cb86521f2a075c15d01d5188e33f862283f3066c0fc469d8cfa1a72350c67d0d4106f60cc81bc87170cb41c541b3832e06ca0d8c197036106b60cb81ac835f065c0d741bb833206ea19ec329067915be340856e8d1f19ec347468d8cf61a32345c67b0d1509860ce8260880f0cbc20341ab832e06aa0bdc15b02f51a4e33d86929c5701d48a849eb80ea46aa351c67d0d451e8e03c91408e87017c0328ef480031e8c80e800100be1d0a3eac199022e02fc0dd47a3a26e3d823a9c5d90b991d0e8ee8efc8443133c2de40b98172009a10dc21b05760882390c5db0aa91c1e2b4859e829f46941a240018ea6000209fc707056a1e8c3a140019fca04fc3af879b0f621f540a78ff71c56000480e86f7206240a4212852f000217f48ed414f827e1d7c3cd87b100024074297814e8c8701ac0e0c1990c85053e80a814e827f38ac37b903100d6066409f811d000240742978323068e46742118fa5038206ec2a491e120591bde035915089a31d14390413f8ea638ac7f2806b0002407409f90290a5e45448188425234e1d7c3cd87b10faa13442aa86f71fed1346715806b22a240c426886448def38ac03581990002179c81686438a92070209fc643027e40720a7c55520563fda09fce2b029e3f948e690090dee3e94034845d027d053e80a8e2b029e0004297832300d6477c8a891e30cca40c47d2902f08ba1184217919d0c3627ac3af879b0f621f548e450159c56000428290148c87190c7b0cfe50ea73fdc0e880008def000429783230cbe)) (q (ReplayFast.packedGroup 6 0x48ee91b836f247348e40e281db182148e667781cf181948de91b81dd03a233ba91bcd01038a34aa91ac2bd059a0874919815d02be34bc91a8027032e48da91ac2bd059a08749198d2f246a48de0e28d04a46b13940d752338912057423b815f0332009c19484e5077248cc6389235035e341291ac3291b2e07f443c83971b7a07746ec81db06ea30c2919c47709120ca41dc923303fe21e491b923503ba31b291ac47709120ca41dc81ff10f248dc62e8395246a319291bc1ff06520e6c1cc8d8d03ba364c91ac6090bee221a919c4e5065248cc1008879073606bc67c5233835e3132435c15d02be21ac4348026a46307fc626522f821205c2916c281035948ae0498166a45316042c684fca44f0f4c0498167218e0e82912c6810ada122a911c10f0222009a910c49b0cea1cd290fc329065a0ec290ec58b0afe13f290dc6330c7613f290cc49709362eda107c38306f615048a24209841e0a9c10452178936127452651b58c0e46d2909c3fb08a21072234c2d90486484a1c7c469071e106a90ac30d047f193c25886a0847708fc161823aa42707b410552118b220ec2907c3fb0e6d48362e39208a41712b4904c30d22ad481e1779138a40b11c422252038a4206ba900c2e521fe18ac38487e523f51cae31b8288845f1cac11751ff8a4206b2395c7130e5547f60f68245041547ee2bc868687430e141d051f98c6e1a3a8fbc58f0b0613f28f7c2f523dd025e04e8097004d47d623d83b6a3e70bd4247868ea3e30e141ce51ef891e462a8f6c549037947ae038823ca3cf1e9c3ac51e38392412a8edc0bd046d1b5e3c186d704e5474e3848782a39f129c0578176a373085c29081b0879b0e141e6518b8b2644e2885c59501420872884c6d30799441e2a291e2a20b03cc0b250ff85be024c07c8168a1df02fc11e50dd8df604ca863c7690e0942be29281aca0e71da41d0503f86620e7237dc7010df540f602481aaa073146c0d650379586024c5e35027835a06ac26f800b03853e6e28d8f49808206ba77cc30f096a1a8273bc4ad0d411e6603887988e47042c391820a87773d248838ef9218e198c88583bb1f36199c20a910487773d248838ef9218e42bc1dd8e77204e3f6e0248fdaa05b0efc1a1502783b640fa80dc07522c10a160248525050a06c24f9c9e507a627ca80ac43d2289404e293804d067940260a480fe9fcb07ec27f81ae8e830e843b487409fb7146c7d5c27f0361144e28983369f470e1c2b74f49877639dc0f490ae9dbf00ac76f4f038a6a016401583bd23a60d1276fc0531dbd3be61dd8e7703ca42ba76fd1d309a90eee0688ef907760db476f8f491fb6437401b8397077642bc1b0837721de441c03185ff03a2405483983bd077e01ac7814f499dbe0eec857806906da43741b0837306ee43bc87f9107072e1f6c2ff87510eee07441ee9073077a0efc781d1090f323d223c8c7810f213bee29281b087773bec1dd913720e50eee78183bb220d3c1e23784449e0b0bc48904f0386c63bea77fc51b035d3bee77c90ef1dfe020477d903f008242bc1e883792356146c83981b11e0607348634f039dfe437477d903f220a09fc2098f9a9dff42bc1b78369220e43fc0658f49077e034476f81d1011241cc7ce864322111f861df87e09df742bc77d836f03ba441a77dd0dd0076144c85780cb01ae03447a490ff1dbe07f41cb808920253be606b90fe9dd3149c0d84ee18a4e06ba750c04103550eee0e890ae876b0ed423983ba8f8f165430840b981c202e48c54799846a1e623cbcfab084e40da268c653080a1884075414f80c646e205bc62f09f902ce0a780b300023e8c77d87971dd2018c05b8eff0dee3c1c13b875b0eee190c78187c71dee17b426840b7800202cc0a78fa31df61e5c774806306ee0db47808ef90dee3c1c2179141016d1e5e0a78fa31df602cc0008ea11dfe3c141b78ef908261e5c7704f05829e02cc7158f071f463bec0008ea11dfe10940358f011dee17fc0e087c70c2a2f7a750c06b06ee0db47808ef91d4207043e34ea181a239e41cb90090fb51e5e01f813c829f02cc0a784cf80d646aa0dfc60107b9053e05980010f2e0efc02f86f701a2053c81e8ea10a6e02241a2875b0dde02d411181bf207208a47fd414f80021e5c1df805f0a5e0d148ba87ab0eb61efc37780b301a2409c1b68f05029e155429783bf099e14147f2864320353c160688f04a04f00041df805f0a5e0d143ad87770dde034419f83791e0a0f741c6804300be14bc1a291750f56155427f833c9e0b17fc7828e9d037e022411180b4a04b0e342cf5017806e0e5c80a42b58e4a0ad280ac3dd0eea1dcc3a7917520293e7602f84d50452473a782c5ff0bca3ffa74fc54d03851e5e05980011f3a11341b090171e0a141437b80d1204e3a7c29687db0e9e1eb43cb85549f3b02cc03580011f46408480f87971f3a190c8164f9d81663fd40008643204a08a47ce84d0a34f07dc27e51439f3a0f72886c51d0ce140b68a1902c9fef45f41a24fe5845216f27f1c4e90b3d3e8e059806b22853e7629587730eee1ef43d785bd099e15527add10d1f453c16782902106ee407a782c36106c640ca3f8c38f0e6d1d0e8968554816702cc77a8ef70e863bfc1bb87f08e8702cc77a80011eb63bec3a18ef70c02074478084bd06de3be40688e79072e) (ReplayFast.packedGroup 6 0x334041804f1a86010c60a804d19e6078c0e48d532356344a027c08318aa355c066850b0736013c1018cf3009232b43dc8041182a00a419b87550dc20ee403f805900ae01546a38d130872335a1dcc049195a010460a815b023a047c8cc8cd6809f11dc24483310772020c62a8d570736142c0668029057a0b3410e804f0082012460a8cad0dd234fc09581eb1aa60cdc3aa86e10f760d7c6a3805900fd1eee65687b98826353a374c6e9195a0a0407c8a868dd332b420b8d5e809f11dc24483310772020c62a8d570736033415e82cd043a1ba402787b920120a0c3498abb1abd1ee660a8cf303be34fa374ccf3007e32b4374826901e634fc0a989888dd30af41658a87050e054c91a4083819a020c374808518611ba604186e90e5f07a46ec46e9839e46ac6974083819a0214041408b81120252041c0cd01061ba404587bb091211dc397833107360ee43dc472f90d630741b3872e8f73033404182bd059a0874374808b0f7608040678c050c321ee23ddcc2904020af4166821d091211fc23b83b7184a0e6426584bd156d1ee615e82cb10d630740cf804b180e03d407c8989150e0a7c143408b857a0b3410e80cd01061ba4014848908ee02143dc83b7184a0364045886b183a0dac397c1dd1859022e100839902b6281c2fc8bff02be142c19b87510dce1cbc04580c48f73020c06680850dd21ee4067861918091ee60668083010a0d9460e46e99802010c020803f189a077463686e90cc2311462e841318d11ba66228c5d082e31e2041c6e9010607a4636853d039e4584628474b82be056c0628235039e3142374c083019a1ba43a581e9193248fc11a87b3839e34aa3a5c1e90c32364c026873f83b63402399d15d06f91ba6374807d2472033415e82cd043a05740af915d0092146c0f28733245a073c68d8ca9082e34da399c1cf1a2d1ba6041853d22c118661cd913c881f0b2c24291510f71020e066801100260af4166821d091211fc1628477059612143a580830472103c0ed81e903ca1ccc30c8d091bba1ba46bf4733859612146268c6d18b21ba628d854322a21eea30cc4770912033423f84850e960b3416280830472103c0ed81e903ca1ba41dc85e1047a00a40088013057a087410086190e661cfc1cd887b06b6362239fc837226e3622399cd9307362ae406786108c33186441d8d928c3314d419182010ace150c3998cf71ace146c285873f073613f43d988750c321b02399c543059612144f591510e66146c3ddc4fd0f7348b4311473388fe0cfc242844b19f2334c687839b085e2ad2374c01100260b2c242804d1a021ba467b440f859a0b14041823908ee11fc24484850e9603340088013059637a4207833110d607740ec8c2d18321ba62a1851922a213f43318622881f37a4600820117fe0af4166821d019a0b14041823d14f21784014848908ee056c1dc8c1d0e7e0e6c3dc87bb140e1ba4399808b814e088c04a82551566022c17d82db094e05d438687010e6a103c0b24de9859a0b140418ca7819608f253cc0cb186921ae435804d00863032435cc1d008233e2286c15d02b6047408f811319a5020e43580830a1a1b3a43ec04b194d1b3e606923903d2070c2a18d008a1b020c435923903b607740e185431859020e4358083189a07740e28c6d1bd23142041c4770912033402183b9057a0b3410e886b246648c4021808319f20e6c53c822710fa33ba041c04303ba0714041839b1b2637a468d4083838a143401f85e10ace00a42be87bb0d9e020c43e81a3131203cc65452339a1207740e29232a4870e6c19b523581ea2622435c0cd008221ac61a81cf03d248ce6998ddd1bd3150c0e1486b88ee12240af815d22ba0ee40668041057a0b3410e886b1802073c62881c30a8607a4636486b82be056c100886b073629e443e80c5248121f653c847f058a070c2a686a5157a16e4559486b983a073c68d81c30a8607a46c9483b873620de28587198e7e1ee438c8336819b0af4166821d18ca20dc15e82cd043a0574162815f246a48cc9188877107608f411c8199004e0ca443e832918e234146cb83971b7a03340ed8c30907748c40ae815f10d620ec6f482271a5e066401384ed038520ee435815f02b603140ae815f248206640138329107548c6921923118e148ce91a8837057a0b3410e848902ba0b1423b815f07720ca40138199047248fc920886b248648cc638524383fa08046825241a48208a41128d32a483122423f8477090a320c1138ca0a47f057c0ad80c4a46b20dc15e82cd043a12240ae82c508ee057c0ad8d5718aa356c679924104060ee41948027033208e4689886b045603146434837857a0b3410e848902ba11dc0af88371aae315491a8cf324820edc91f83b8a48333cc101815d02be21dc1cc839b1a96350c91fc329004e06646898369247b072460a5235857a0b3410e8c64a46731446208c4d044a07fc4354c6582ba057c6324837a46a0af4166821d02ba057c41b81ff04023134632c1af032e13940134837857a0b3410e9233246a48f423b8489077220dc43b887d819e21ea43bc15d02be21dc43c802690f721ec1cc839518b921ee632839b1b1920de166815d058a057c0ad823710d620ec013887b106e48fc43b483b82b621f443c883b247f02bc646839b188148f615e82cd043a48cc0ae815f22ba))) (q (q (ReplayFast.packedGroup 6 0x1f4a503c029019e0b3405882c5047a0d6c0e187d3839e191e6288d331a3e2acc64145a5805600c462e435987d2013c30582bd08ee169434780cf06b1136e0ed81e519ed0d66027860b0a2a168c274836706b202c401482cd058a08f40e781e50386198c68b4359805202c4027860b06b20fa42d24359983a30d428a82cd058a0d648d5823909b648b47ed8c39082e301a26dc60b235630441138c19057a0b1418e85eb062a2be21acc2bd08ee30340ec8c190cc61a3a058c04f0ad2181c05884db06b100be017802b1899136e28a85a10a7a0af423f82c508ee173434786550d410d6602780b1087200a41ac8c2c881f486c34743598ad2073c0ed81e51a5634046bb81990a921484632840f002613f2058c04f087200a4166815d057a057c10b915d14f2281c6368d93005602c46e581cf1a6e34ac6f285490f32406c64c8ce500a6049c214807f0db2472c20887d31bc20a1466040b182be05748ae8d93016215243d940b186b2369c02c83210056181c2b48d371bca073c69587990386406c64c822319ca022413b87590eb61d8437786e10b9a02c403f8695020e191c26d86c49a6f073c8a88d2a97a7181c8af4a0797a6281c0274c798a7a1732503c47f0a7a181c2b482c5140d2f4e02785690c0e0af416682170a4211dc32a868f15770fa42cf4a79805210e402782bd059a085c0af815d22ba065c60e8c2d06e230a453c80270092104c6034a7986b614f453c9161182129e6009837118523084290860708fe12140d88a79187a1104212894504a60734482829d183129e632e892d839a306221cc02903d210e243ac51f10e921ee27885a6887329e4014887b183a10e46148c0106b224b46124a79805229e461a887b1802154c6108ab3180a033c1be4ab381120f1c7ce4a79809e15a4600887b183a10e46148029125a3094303847f058a0744608854922a2281e35085cc925b17f428287db0e9e1eb42aa85290a5a14bc61e8c21086e451243dc02902ba057c4964439805205740af843910f63074496d15d12430774606487b83d200a243ac3a9236910e621c80288f7301641a3443983d210e2361c15d009203f221cc1dd181a055e2098411180e0a1461c40838ad245fa014c0831aa600a469f87b90106354c0148d3f02ae065c21c41578106354c0ab80291a7e1b0c226815d02be009c194832b106f035c1bc46c3808210e60f08cf28053020c0148157087211340ae815f02a61b0c013875786520cac1bf44398052055c0418d530872054c60a443982ba057c0f18cf322ba01243ab402982ba056c089815702ba057c0148439065220dc01381991a2510e66a1843902ba03f241bc0831aa605740af915d039633ca014c1570106354c0148d130396075c6798041182900a60148d470a9e113423f848522a211148a2403f83c633ca014c02919ae354c297814f00c61d84370803f182a049c03f403f808600fc3abcd430873104c65641578106354c62a815b1a9e10e441b8d470a5e1d5c60a80430082350c67981e10396035c69f8d131a96055c37b87db2332358c3a68cd722ea018c21783468eaf078c0f581d719e634fc689804922a232b46b1815500b200a40ad919919ae1d5c13b48378106354c43a8837182921d61b08d4e906f075c41b486b834a085a41dc05900ae351c41bd1371a251f460f581e31a7e3eac67944398872020c6a980d7182a0ee40eb91611a251eee0ae814b01f91b0e3618d528f7307ac60a44398106354c0ae815f0872009c361c197033233cc0e58d128873352c0418d5318aa0ca41958d431a8e0df42fd87db0ea21ddc1cb80cb07ba0efc643408398aa013c244815d08ee057c04186c3004e0ca41958d431a8e1ee46a583b3072e1eec6a78377182a01643e886050872356a3e8cd4f09e6145415e84770fa2167a3ddc44d1a9611fc23b84cb097a24823dccc5502be057404186c3004e0dc41958d4706ea305402c83291a86353c01b87bb0dd234fc098807e8dd3353c19486e88d87013c28a82cd057a11dc0cb84f5042e1b0c6a787b90c1616843e8c6610d1d1ee63618d4f057a0b340cb821709ea0664027851518aa122423f82c508ee352c1b58d4307660e5c2d186051ab608e48ab889f125a16e448c46c38d8630540cb8cf30332344c0e38d3f06de1ba66a184110cc6357a361c19719e606640e48d12877305740af91c68107013c28a8c55059a0af400980110052020c0428c150d86353c1dc860b07d21ba427485430a8214fc2d18d131a8e358c10b8057238201243b08cad0dc24762374cc151a86353c1f4860b0a2a0d6c3dc8d470ad2033c37447bb8db245d420891c11abe19546b146e980b2321c0448c87059a0b146ad823d23ae070c1158d128773020c6a186c31a9e0044009804f0a2a31546a59173072e0ee437486050ad21ee627e859f0c5e10446af46e99ab6158c6a58d4f08fe11dc26584bd0bd22f4a1dcc08507720362361c085182a020c6a180110026315402782cd058a0dc46a59173072e0d7c6a380590d8614f42a183b91ab6344c11c8c87077a08ac57f46c38a2a0b2c24284391ab615a43e84439877a17a480b43b9859a0b140af815b0a7a150c11c80c4819b13a42d34083809e315416682bd009a085c1b5804b195a010c60a8d4f025a010c60a851506760d9c1aa8d4b1a8e3c0c3618d5a809f) (ReplayFast.packedGroup 6 0x18542d14221805e00a416682c50a86055e65381c2800b0e5c002402984420b342d28029009e0b1411b8157248248dc2b491b082af00a428682c5059a08dc21c82bd0b4a085c017815710d207f40498cfb113e0d5c8b94157805e055c0dfc15d02be0ca4021802682af055c21c802f0912057423b815f076606fc04280268a1b169428680288873169401484390a1b31440e28c4c88730b141668221046e122421c82bd0b4a085c0ab802f005211dc91d83b30a1a0e5c042815d02be009c43b891903fa0efc640450d99f2323468d81fd077e089453d443984420af416685a5042e013c244847706520ecc0ab8029058a08dc21c850d24821bd491b45a582ae00bc014804f09120b340ae82c508ee057c0cb915d00820ecc1dc8027037e088411b84390a1a49048af85d90c0a16946418d1b0d9f0efc02f90168b4b08940e88c988a1b22844518397077e323221ccc51188208d61df822511450886065802e837f0cac017802918c236241cb80cb0656347c16682c5046e324411288a082af348c017802902ba057c0e881c5039a36e40008d6f22ba3f6c8b38d8d1976105c6e240b1818a0362017c0b1005e3094014843902ae1ccc0ae815f03b607940008cf71add00be110802f037e00a421c80b102ae1ccc027874b0d9e08d41cb8c610a1a169211acd89077a0efc6cd8c8d0ad2181429e85d1046a073c68d46cf837e0884017874b005202c41c6843902ae1ccc0278489059a057415e847f08ee12140af915d042e1bd436781db19f91b3e1de86d88b4b1b3c630402f82ba057c017915d0b491d2e110815710fa318401480b108721ccc440853518ea1d2c06c488180b20d140e781db03ca1d846288c4d18b21b847ed89eb00fe311408f8c4a90fb08840df838d005210e405881570e66013c1cb887d1b12220437a81cf03b6079468d8ab519f1220601484390162055c39981bf072e21f444082211b12013c16682bd042e279430281cf03ca346c55acd671fb627ac66d49e5857a0b3410b81970162055c0ae815f1276009c1bd8049034a32cc5a6846501e62792440c601005121f61108029016206fc1c6843902ae1ccc02782cd02ba0af40af915d042e1bd42b190370bda1b660ed8d08844306fc1c68029087202c40ab8733009e0b340ae82bd08fe0b140af815b180230841cb8c1d22ba085c60686f503fa30d41de80d922ae031456282390d2e454461e41bf809e00a421c80b102ae1ccc244815d08ee057c0df8c010db230348ae83b3183a21f41104005806e0f7480b8775000a1b9404a487d8a7a18142b481971842174443e83bf180a08d46088601124e3174496487d8c0a18045e34221984200dc0af815b186a17b41de8535156632c460287750ee603143a787bd0446088419b46d9805206fc6008157184210e40588733009e0b3415e847f090a067c0fe821703b248e460c81990a8627ac8a88c0b089630f4217888118ba2afc1de8c34837f00a4058843902ae1ccc0ae815f037e076c0f28c4d19ee3162367c3bd18e914361df874b188106fe01481db0d9e00ac01480b10872055c3998489059a057415e847f08ee12140af81bf042e33f402c92391a8606644f591510ec2334c2258d0f0dc210bc03f8881156a1434013887d22e506fe01480b10872055c39981bf02be05748ae81e518ca35aa0dfc0b10d9e00ac014843902ae1ccc02c86d90eb21d6c3b086e50eee1b84045807f039e079408e81bf077a03d43618d3719521e6463e46d981621b3c014843902ae1ccc0f28d4f0db1336e6cd8cb319b6047c7814d4f82be057467bd15d18cb199c1bd46d980b2057c0ae915d0056359c0e78d170db21b6c3ba807f18ca1d44373808b19161e646bf8cb18bda0ef41ee4c65823a057c0ae915d1ace056c19b84cd0f721b0c2118cb1022a047c66c46d98e9e1b9419b808b099a322c1a28799077a35fa367c0290162013c21c81570e661454244815d08ee057c0fd81fd0d9e1b6436e91750eee33dc6a1915d07661bd40af815d22ba31940248d4f0bda0f741de8d6b1b1232d491684171b65353e6cd8d371afe105c9168df09a87122423f8477090a33f402c923913d6454466982771a1d33de0f280288d9f00a4058843902ae1ccc367805900ae015468f89eb19bd29e60f28d6a8d9f00a40fe802b016210e40ab873300fe073c0f286cf1a3e33ec6b589eb1fb6337c08f8cb48d9f00a412781e5039e07f4058843902ae1ccc027815d02be1b3c1ee877322ea0d1429485351a860ca48ae8cef1a1229e467b46cf805207940e781fd02ba057c1de83bf1a8645746778d090d9e08d46404d43805207f40fd84390162055c399804f091211dc1d986f501ea34de6848d7f1fb6332a399cc2d02ba057c0ed87331a01349e317862294f3066462e4157a26e055a503c11d0319055e53c8c1102ae00a40ae815f039a48e460c915d1fb6199c5034c5d8a2a0b2c242856909fa198c32e862294f3055c014815d02be073c0f292391a2e45747ed86670fa7346c65484131a4d1ece317868e82af10e401487b3185902c6058843902ae30b401481cf226e34aa058c43902ae02c46d3435983ca35da058c43902ae02c46ee8c6d00522acc0678c9882af0b3415e8359042e1f4c0af815d22ba30741b881571851281e6038c1d082630a23e9c029019e02c450385430a82)) (q (ReplayFast.packedGroup 6 0x11dc00085a58996180425e8bea881f077c0ed8d3f0c12103c299c2cd058a47548f59150881f0b1423f860922ae356c4f58cd7031e150c0cc8515059612146b1840f0cc614cc34b8d470896357c3118323085e186c28885a48c13150c0cc8c5d0cce1ba22d2c7cf129a159427e450da472344c91e8cf2891333646458d6b1ae631640938ede8873122421c8c2c8913122469581c91a0112260eb81e319dd10e660881cb181908562908215035d10ae0408028877303f4147402981ae03440144369885e2c22027c04f1b7a0da468283b918620dd46ec81dd1aad0ee61dc836988720a142158dd9009e36f41b88dcf198e0da42098d968873013c6de842b1bb20dc46e783690912365a215c3691b2e013c6de842b18620dcc6e78439091310446f64439809e36f42158c3106e6373c1b48d97050a104c6634369809e36f41b48c3106ce3764215c1e91aad08d606a802e809f08d402780d118e108d66188235077334140ed8d5682bf05740af819900f2009a11ac04f18e210ac6978d57046a031c2864235809e31c40af804502ba0ee46ab8197004e0cac6d5842b1a5e0b341628c9d046e08d21dcc3b919ce16946ab43b9887210ac08283b9091232722d2c42b1a5e01a4286c1cf18611226053808100f510e60368c31085610e4697442b809e31c4022842b00d630c46ab84890a3606c42868fdb0502199c6638ded082a373a286c1e51af512263978c3088570ee40af815d032e013c6388045004e0cac1e88dab193a0efc8ae80d122a20eec21589eb06f910ae1958dab08fe12142258ce7085e24d21dcc04f019231c2027c08f009e327421583b9186210e60e78d56885734bc038802e8773013c64e808f0771013e047842b186210e41df8dab00da013a21cc4391a5e029c1e8848908ee023c1db82cd057a0b1410e8d57046e089457f809314f510e62158c31011e01ac027442b814e0f44047807d01b1103e4f5854308fe121403c9151228a0d7c22243c5895205d21dcc067009d0d2681883368523155489687da84ab072c00042218ac618520dfc2c522ad06e66ad81cf1a6506de0b083c1077e36ba0c9c46109950586244847f08ee121464a8ca1077a32420a1c1431a2607a46954143839e075c6a9410d8cca1a3a077c1e51a2d0026017800b182a0024602807102860af4166810d028600bc0048c0500e601c40378c11182a0b3416281cd1832055c61a8239044e197407741578032006c29e8c5c828700bc0048c0500e230442078c1481df302c610847f090a30f4225842f15d1002660a802f0012308403c8c11081e30540178009184201e4166816100160af40a1851501de085c0ab81b082c324b460841578cce3f6c1408c290772301a0a1cc15005e00246108079059a002c15e810d843a03be77f923881bf0ea410e4009814e03640778c15001208a461a8549044608846148c0106ca307406f81be80670e4c39b4009806608846148365005e30546008221185203bc00482cd014e0b1411e803303720064005801b07d2037c60e83710c3230b4618856903ba303429087bb0b3e06c4603921b082e30e206fcc1d0c0e055a019c0a701b1002605380d907a200bc0778075181608846148323180202245ff80510992037c08e81550296306460380dd0066050c00486c505221bb405a83c50786058425f810d0f39058660a8185062a2bda086c737085604320a1c15b03260654452883d02c2127425f816d02161e7206fc2211852132401780ef00ea302c600808900a2056c0c6831301be02d4377875b028630d429a899d143204241a44143805e01446008089016a1bc439880ef182a15240a1915f182a300416682bd043a30c41008a7a81bf088461484c902b60634189802f01de0c8c6008089182a014416682bd078a0f0c1e38c350a9206dc60382550c0e050c10e8c310e5a080443380de84ab300460a82cd057a457c10e8c31040229d20dbc00b0f75050e2ec860704aa080461840ef844230a419f8323180202240538c15005e014400582cd058a304411b807b032214ec112814301b2132437983c5078606dc38e80df0f76301a06fc3d117fe00cc36280df01de1cdc4d0879d097d103e0e88c2c8443029c06c802f0872304403a8c0b084e113423f8485067e110c6008c15059a0af40ad8221044608a461a840f043a30c41008a0b015e2afa207c54917a508860178439182201d4605844d08fe121419f84430442103c2138c01182a0b3415e821d1862080454d440f859a029c162823d005e01d46008c1500a2002c207850d03fa480c606450d90ea302c213844d067e143437a837e881f0b3405382c5047a181c2b4802f037201d460584271802014400c800b00360af423b81fb042e14840d8850d081e167a286c38d0752307401b808b0dc61b9c8ba875122d20d1a110c02f00ea302c213844d08fe121419f8443044230d41e38b08844300bc03a8c0b084e113423f8485067e110c60a8549044230b41fa8b1322be17cc61842218a9230041108c1488733054017800b036a48e40e881cd185a306428d8fdb0362301c14083b9882a30e2110c3670c1230740dfd15f02af1864618402f8052035c0174029805207040178029059a0b140df80410772055a0dfc02f005208842448477033206fc1d9804f059a0af410b808502ba057c01384e509e6) (ReplayFast.packedGroup 6 0x1004325863118091b461fd86d0992b117c22341398dfa04e2648c3bd1e2d32363f286869837322c60d81e7185d322e60b8d4103d63552643cd411a2a074c60b4407880e122a641c2e921ba0592640c45f18c901a6034811898ff01ac74f4643847a190c11b4c7580d645825f5c30d17d520f62c7883c98e3114488d4c6da2f200d48bb4c698d8240ba632d1d50f4606ec03a844698c30a6c4e14c5d85920a3a62cc2f3187131562c9864698a315143294beb8b9617245f54c4d8b2a086a207c6a30b7e103a625c2a70459310688e8102987b023c0b34c398b221a4261ac1ef061a171c2428abf0a9a44a2618c46f23e930b634081f305a530a617881a70c720a223d2c14b0519030e0ae825b0f49030606180c088d311a4612c7250e0930861f387c6843f0bc42c781a7043d307689a857c98330fec3614c158ad20862608c08f0a25303619c88a4956b0b2415d82cd1569302e16482bb05110306060802687530e041d4837e980f270c5c381091471301612e862292a30a241458049035d253e4a7895109f9300612e863122c92ffe327916297d70bc43d2912304ba13f2117cefd05fe08ba5e9c5c70c292bfe452800b008645141c04abf847201c411e4ab5a246469c1694ab385f628e253cc2f915d501c6038916094eb097416949e586520cac1bc489f85e2227a4d0c1a7043524b688b831684ab41ac12a90fa9243011c19e4919803a0462452c38306f201b48a248a380d606ea450c1ef05e200b488c8216913f0864440c27505a51a9625a830f0d4921f62e584fc90ef07cc7d148758e2a1b0a433c721035e01041c146278c4e1e9a41ec2f1034e20ee0f782188b8317042e284fc8fa70b9491346c5892e1b120dcc52b037106de1e881b68fa301641a247cf894648ba3ddc2e1220909660ca82588d8f0654363474b85ca48aa323c2f30c8d144e1748166807700ec289473f8a4a48b2399c54720291cc617391fa8e5f146c0d8472d80c609da2dec3c70bc214d411485670b790b2e29182ca82bf0cac0af4721809a3b8238ec04d1f491bce1848bf7237a1a82378d1bf24551bbe07a86ed85d20592374c48d07d6132a371d099024e3eda36ec5c70d451b6e6358c6909151b4636881728db3128c08481728d8b113c88d46c3870a11b2323c6370d19182616182b70b2a08722ddc4251de114ce327866c891316743484485861a171c34f442b8c9a470a207c30f096a1a8c35085c323850eb6187902a874b0e941d6848a86d3159c2dd4359894e45640b842cb80960cf20dcc5010e41055e2b485470b99050e22e866e81df0ea42cf4095808e0e0a03dc315121501461e38da2809f0324017403f8a3e0df2016c04f001301ec0048143007e08540178079005701ec004803f0a420854017800b035e07ec07781b1050209fc0a1807100ea0144166847f058a12140ab81e91b4e33046368ce5193200b408f8095005614cc11e8ddd089637941148368812b02246d38521057a11dc1e383bf1bba02546dc415780f600240a1803f042a00bc0388521001606bc0fd80ef03620a0413f807500a20af423b8d47190e055c6568c5519ae02241e383bf005a047c6ad8d4b012b01fc2b486070db61b943479025012900fe0dc803f1aa506e60f4873e801301ec2158009182a30b410a8920805715a403d82cb090a050c2a480ef2036055c0f481db1b4e32646728d0100b2148410a802f18da006c005802b011245fc0d8827f05023304311811f23aa088c05a86ef0dba01fa0abc07b19ae351c6a9883b03c614bc67983450a4208543b0802f18aa1b84005802b00fe1f4408f8cac81df03bc0f581e91a7d03be1ac8d5280f714542078197042a00bc00d807b0a7e03bc2b48605238903be2078215085600240ab80ef1ab607946bf40ef8856103c10a800902ae00bc07780790c1201c424483c70371182653c8d468913322c0f28c86837314d4215840f042a00240ab8489005600bc02883450ec21b840dc807e891331540f28c588373103c10a802f085600240ab80ef00e201e403d81b90cb612240f2812519ad055e32e807b8372103c10a802f0856002403d8d6303ca073c6c28d3b02ae150c30441b98856103c10a8009005e01d403b806f01de055c0dc802f00a2191c0e78c55190e08ac04491d71a8d191e3238d128b4b0a7c08b407b8856103c10a8009005e01ec66b8c4b03ca073c66c8cd502ae01e40388ce919be2acc63f407b8ab601ea26dc3e906f501ee2078215005e002c77f85150362006c2158009032e11fc16282cb090a136c22285a51fb6055c14086a10c4613f42c490130c1206e434b807b00e61f4c0e78d47085e2e3203dc02f00f60d6c06c4609859a0b14038823d0379169628a840f042a00bc00581b1003610ac0048197059a0b14165848501de01c40de823d0ad213f4318862281df16940778d128b4b073c0e98d3e89b7103c10a802f001614540d88667057a0b2c330828b08ca1b0a10ac0450429103e215850d081e305460689eb0856076460c8c0b08fe0b1423b84850cce198c32e8445185230e461e86a10852136c3058605184a132c61a84bd0d2e2fba26dc42b185210a423f847709b6169461244db86ce104460e440f8856143423f8485081e33cc26d89eb19a6199c331865d088a33fc6868d0f0852158c3048367082233e2304ccff08fe)))) (q (q (q (ReplayFast.packedGroup 6 0xd261ca850b06920f8a3f6c29d22991c4e25483011dfa16e438987eca49f03d46808cd2a49b0fbc2ca861299f702bc67d4beb8cfa2faa8fcc2f3091e47e2925c3090d41358e1408d62a4930e1c1db4719873600dc38c52478bea41da922c24d062d49063588b609b7b36f418b523f8c562d8282ad0551c6239740e38e42a0ab41540ef81d31fd5415680781c920a948f60f281df1ff948ee06b923981a20ed291bc0f92049353e00b8d4ea46b058c919c76f097d48c61758289063948be1f6922d891a468c265522b85de1a32150c2a119d1489e37691af02e5486e3dd91af0db1480e1778c38a3fb0c3434f4fa38b0a3e8a8fdc0af2211339e0578ce6a3d70b840b24177860605da7bec1ab035a002c26f91608fc3017c3f04e4f85b6393a202c2f51ef9097e12f84048e6701dc39942cd859a00b42b882bd043902e603780b88de30b9437851e3a3b21c32833c1dd038a419a71fce3f1cb5441617e82f915e13c3e8828f0f1e86089c78d5105a0e2441482451d98e024652727c2e51c9d005600a800b0149475e3a58a949cab392c0e49046993b327482781cf1ca932760f28c9c9c93392482181d320e9472e24d849d092e299a8e3c7010ddd4716291833ca3870bec36c51c18a9e13f2490c3af124146f67158440a183078c0e49066a0f343048518e4d03d641e28dac2e502c90a2616082b70511039607280fca36307140ed8e3ca2f3065c8bc51ad88ca0e028d3c37d06520ce427e519f8f6e22046aa8c171917075c68a4c1b9836322a727c2e9155d306e60d81e503d235e2650cca11c9d465616d8166a2f3066c10c51778a42169a860d0c103ca079c73950c19cb207a486051739c96074c82351698a2e146c144516388aa113c4e7515d88aa113c4f7514f85fe2bc289ec2e5049a1bc272dcff9209207247264ca19942396c0e881e71c71396e6508e41039a396a43dc4e310f544d62c58591067938fe89a8e3f038a38b289ac1db039e3f9a897c09f004d44b627384f50b4d3d262908f48819b137c066512b8efe106287dc2470f6d248628f8920a1bb437487d511f8e1605ca440c27b1101446e88d911f0396078c71f511f9c5a075c7f3511ba06639cc0e4906ca0970b2415d828e9c9f393c820904b03d638da727d11b1c9e0754723511b83ae074c83d51198a3e169a838c229044a41c2882c22b214d43ee50b824114094376123824d13fd41ae8178e4d02563dda81bcfb91c9a047c7bb46e38dc6392a817d0791c8e04b47b84431892e10c248cc015123134361878d0c8413024c2bb82090e9530960498577184940ae17f86d88c43056c310817aa04b06841278f5ca02f1c848ff9195076936ae23b8dab0059405628a912a8c4318841694fa5861e08fc08c4f9d8362005c27182609efb1664135c6350d1909a613582691ef93c5e85791ff0d1534360ad867d22463432310c0e70c412d4e4d9845116a51886310826084cb147431e420584ca08140b44ef181f23d72770c075229d3b7e0e58e6a9d3f42bc8ff868c826704cc0b94ded8c9637b271dc6250cd137c6325865123ed37b632892289bd303dc90942e385c61a1a6f2c4eb233d1ece17a87b29bc30bd41694ddd842e15a46ecc5210b3d09c617082711af53106187867d02b6448c89c8587188109be17080f304de1eea6e7c5931ace1a32202c4050c45372e31286869b8b002c19e448985ea12226ded11f1af509c607c82709b7316443454db385fa2e4a6d1c4911b4536be2518bee9b5715c49034da785de1a3a6d1c5971b3718d434540b789221a4434785850b2e02da15ac54109f9099e3578b5c840b09a413382b50409099616f8264984b47f4612922a95833bf45604d019a021c0a132c6ff0e0a042c39282b104ca08126cbc2fb062d364e2908d849b1b07bc8908d89843201143974d85808206c26bfc5710c2d35ee17080f902c935de5b58b8f1ae71abc5c94d6f809a3ba2137c7030e7209ba6b5cb29052a2daa138d12f04e132361748c8d0a25359e10e82191ac7011477d4d5fa35e1d2a43ec5c910f9356e2a485cc9aaf18dc6744d539c9617ec7274d4f801603f267fd16d19fd352e14580490511351e67b868c9a8712a41818172878b0c0c1e24d3f80860ed269dc465070531866308b6a9a6f0d2c1c04cc78aae331a699c19b033208e267fc28719fe06ba697d125035d34ae34091ac9a47391c08f8fb09a3f13a42d04d1b9a2601d411b4d1785d6453253ac67f14e9344e11e81c1046d343e17991f89a1b1244348858518813426201848a9a0b1c3c680c6fd026d33fe1438525051533f603b8118959f2b3c3558ad099f707b467346d1894611443684cf98ae61a1a67bc2890a422542099c70f0dfa04ca3f6c7ed0d3133ce612820a99df12cc0bd4ce988ca158c33841358e061bf409a4ce78b6608ba672cc250409337e0f0904a991b1c246464cdb86120c7266cc2ff060229b266bc5c30d3d082638287250411331e2a6866a8df71bec09d47b78f6e3fec8f18e4e8f6f331c0eb81e31fb91ebe3db87ae99ab0b6c669c0f502c9310633d8ef90d4612d42a28c40913f19ec178889f043211dc1408692998f38940e58e36998303d49094cb1867a404c0238216995b13b427985cc9953004c01280fc994f0bc431d85990d1932860f281e9039e414a64ec1cd1c7504e609c870e9933) (ReplayFast.packedGroup 6 0xe6340867b1bb10016037926100ce0cfc3df83bd0d0219fc33d81970bb21f0c10a85210b4e07ec002803923ee24741be839718ae079c1ee8c5a8073019c1de821500de4984340867b0a42169c0fd800509da00e41cb8c5703ce07a462d8c0307bb121c8b385ad082e31ea01cc067077a085403792610d0219ec29085a703f600142828039066e1d3c1ee4005800a31ba01cc521042a00e401b8c490c52315c24381e718b50f761de877507b91f0e037926100ce18343dfc3bd0d0219fc0cb851b0f7e13f448e83950ac61a0433d859f127617b46ac47bf8a360ef4340867b0a86155c2cf86db028f0b3c1638239028d1b6e1ca85df178d051e6988d590bda089c586406780de4984340867b00ce365428d86db00ce36540378d8f0d0219f40a385d90bbe31e46ce414780de363c3f98d9d077a1fcc6ce853500de051c0338d950a36363c93086810cfe065c3de87bf07321f0c62f875f068a01643f447f3828e15c40338d950a361a04167867f057e065c29e84fd002606bc10e87991a3a35140e787e9818e307a3dfc0671b2a146c0cb8d450f7e14a429e85431b3a34742b391b28f7f1a0433f84fd0ac624ea3decbc7123a156427e414780ce365428d806f1b1e065c64783bf0f7a1d6c0a38d448f7b017c340867d068a13542948d9d0b7b158c2e64147877e1a0433f867b0cfa1ddc3df83e10b7a367429e84fd127e1aa44a1406780de363c2978067191e1d0c3af87b11a8a079c0f485ff1ad2307c8b38d9f0aa9019e3de852f00de363c6a281e703d207442ff8d69183e3474033916722a2367c6d085550f5645d41a0872d0846109466e8d91028e1e523dec06f1b1e0ef41df8d9d191e1e643dccd1d03a235123a1c05f077e1fa236dc6851b311b0603786168d0b158c2cf46298d0219fc33d8197042a148463784fd0ab2167a313c0d1043917ae01b92428bbb034463945ad872a0e5c664821518910a162b189e480df01bc2268285067e035c1bf4373850218f20c8cc3303d23562069c4251a7901be14280d300de0644312867083230dcc06982851835054689984be80df01bc14281511b9a378c32b8de682a3034c0a881911ae90546069815101a601bc2d686571b0d16b60f583730cae30fa0a8cd8303ce3582069c06f01a619940a8865f1bed0546069806f0b5a368420b8cd102a236842ee841719a1177613f80fe8b5b197c069c06f050a0cfc6eb86591baa36440698417197d034e243827f207a1484069837e80df0fd4037436988921cb20c8c1e71aa101be0378285032237346ef8d55050a1a0433e83691ab634b21b4c28506d111d63428de286d3073c1b98c2e832301bc0c88dd306e630dc0f48d5c83231a0433e85cd0a9206440e881d7182e0dcc6a841919a520dcc60981e91a2901be0c885e3067e0a1403784df06d218fc33d867d08ea19ac243869717fa119423089fb17f21adc5e0829d16c248fc07b8cce890f01247d54475867e0a1424383698c7e0dfc33491670cdd0646142806f09be3734340867b0322378c1b48abb1bb50da634b85dd06d1064634b86651af20afc163867d1aaa0c742f58315178101be142819100de11d4243c6650b5911d60cb867f0d0213f400981b1050a11d424385ad86e6306a243c67d04fe121c2f38caf1a8a105c6b044878d2e259223ac013036218fc6ca8de3082e331413f866a80df148403785dd050a178c6ed406f850a148427f853700de376c2aa87ab22ea13540678c9e80df149427f8191050a01bc6f1869706d319ec33e868517f901be2b38537064619f42aa87ab22ea1ef439684d508ea1b0430d8ced194a01bc243864106d20dcc1118c3b0386075c69c44878f720dcc61d44758d2e257a0c8c5370c7e0a1419f832308fa120c6e68d910882141423a85210a4a37446ea85db0ace186c2aa87ad0f561e9c8ba81910e5a34a480d8ce288eb141434084870cfe11f423a867b0cfa120c0cb84fd0b5a374410a859f0db635441c680370bce1d0c19b45ad8bb6159c3fa8965128a190463442858d0219fc33e81970a3630241b883f507d20fcc931855b09fa17341428dd11ba616b46eb86970bba25922d6c67b0caa37542ee868512b90a160cb867f0d02146c27e867d0b9a016433d926d050a49c49378535064619ec93485af0b5a0d1449f87f30eb218a4313527188223672142c2851bea19546f94285832e19fc340851b09fa19ec33e82850caa37bc2ee926f92ba2594354894e850b37dc6d0828508263342936c33f08fa19f4241863f084a11049368945129a16bc49a526d9b3a374c20884131be60a1466652698cf619f4498896b0ae636646e88413082233241428dee9813146c604926787d2498a604cc0924cb3e6c069c2cf057e034a604d2651876307c6048c3f0cb610446154c09983e499c6048fdb24d149ae2ad84fca4d318fc1b8866ca4cf105c61d5265983e0a143308c09082630aa931c6810cf6182c2cf5261890e11d41d982150761497e1b28dba81a7034c10e525d856a065c29391c124b734b40e78d548afb159c2ed857ca4b3304c0e88c16856b065c28d82b4a3831a0433f832b238115ee3da86270af5495e2ff85e51ab903be340867b0bb217fc2f98c2701de30ca92acd650c36358215ac6810cfe0cac15a52538196324a928c6810cfe065c194852709f9367e28285031b3d)) (q (ReplayFast.packedGroup 6 0x1e6430b829080d7141438c861906ba36c43cc8c92800f00146c5850500ce0f4493082150072001c6318d490bb207ec01b83970fb61d443a786e70f5a022c649835d0f3236c429585548007065c001806b00f630cc29091c124b102e60e88c1280f702e403d85dd0172051c03d86811bd6151c28280670cfa1f6c3a787ad0ea6155429891371a6101ee19586810cfe065c29091c109fa151c03d414786561a0433f81971b323674290854709f902e60cb80b91b3214848e087b8817314ac03385e50a0a15543d6874f0fb6065c2ee82150a4247041ee406b80060cac03383d124c21a04167867f058e065c6ed8d95185e08542908c6f238213f46aa83971a5a151c6ef8239044e0d841a580871b9a2c04228899a800701ac00180b91b2a032c64d80d11aaa186463740b9817244dc3dc40b9a26e0cac340867f032e01ec2a384fd0a4a02e469c8361082234a205cc1d106d101ee69a81d11ab9000e035832b00ce1a0433f8197185e30dc60f85010be2151c190839509fa149461d807b23ba1eb43d5874f0f9a45c42088003185615ec26b92590a8e01e48a28423086e191461f407b985e14c42968c13187e01e48a8406b80d6305c033806b183e0e542ef85ab0ae20f4493082cf058e051c3088b05226e08e2035c0670bbe16ac2b883d124c201ec28081b90c22105c1ca871906c201ac06380b918d614942088c7a80d716ac16782c7047a1e8c582822900d5105e2ef85ab059e0b1c20b80c7047a1e8c0e88d1c882f15c416782bf043a317c1cc8201157106e60dc85251a8a0da66b08361082235420dcc04100ce177c2d5857107a24984163867d032e47040d78d450c2244a41ca8bd9160a16e45e340b9808206bc0fd850100ce02e462f839903721ebc2be40b9808206bc0fd852b0a02019c1ca857d0f6a1eb48ee407b80ce177c2b88d95072a35546ca85ab00ce0f4430883611b9a01ec29284111bc501ee03383d124c216ac16381972382219c6969129044e2c12033c00500ce02e42b8807b06d2105c06b8c2e882f0ad49328c2286d301ec00284171b1636a40c8c4491fb606441b44449800a35b400281e51a91105e03d82b51aaa073c89b8d2c80f7019c20b844901ae305c89b807a8893001406b8c22882f00140a6913706e707a464541918cfe19ec2928372828f088c11387a3182502e600280b91b1636b42908d49028e36a40c88c23008206c40f38d6d22ce09fc1b4cdb5082e32e21aec1d11a4106460a38da9029b07a46a441478a42499a05cc197056a02e46ed85212382355469681cf06ba30ba05cc19701724704290835d032102e603d8d1503ae035c60b407b83a207a406b8c1280df35340e88d2480cf00146d28067226e3492033c0051b4a0ad46dd81d11a99001e340867b22ed00160378067000a01ec6dd84751b8e02e40038449207a09fc6b881e71a9902e62908d4d03ce35c42438146800f07ec033806f000a01ec6dd85051b7e0da46e185670bb6001c633839b183a17aa003c00500de36fc03d8dbb06d2370c2ed856700ce11d46e385050a5e0c8c0cb80451a9a18440f481e703a2309c6b88d250dee372430d81b90f5a1eac3d39175082e001c3fa83470e5a135465e842319c2325c0a680b886d300140378dbf00ce01ec6dd85050a5e35340f481d10be6309c69286f70a92372480d836919c111d623a8d4c8a1707ac613447583d2079c61391671ae101ee03792610a3601ec340867b0d0901ee28d800500ce01bc340867f032e01ec27e85431a4a35340e781cd184e35c48b38fdb0891051e20b8cbc80f700140378dbf028e370c6a685e100263bfc16782bf043a0b1c23a86131ae20c7403d41478ac6051a23ac00500ce01bc7ed8d63089332f420b8dc6828f1a0429e867d0b990016340867d000a051c29e85bc828f019c0a38395072e11246ed821518dd051e002806f24c20cfc33d8147007211246ed82911aaa1e642fc8d2d17ae07341be8d7922ce11d2224c06f24c2051c01c8005067e0b3c15f867d05221124047821d06fa010469742918d020b3c163867d0b9a174c2a48236828f001403385d9028e1b0410a8c6f0522310c224c79907ba112468a81e9018e304a224c1d703a2031c60b43dd98ae074462942918a0a14bc2248742828f01bc30b80670bb21b3c0028521052235540a38c9b0f3234b20a3c067039e07346178d7922ce121c6f18417198901ae64d8c8903a23212002c067000a01ac2ec81471bd6085463b85631bbe0a4629785050521051e00280670a160e540a38c3700b200c419b87550e9e1b843d683dd1aba07940e7807f1b0234d47ed89eb199a047c67543dd9bbe14bc8ee414780ce0e542b8806b000a01bc93086110bb21a04167867f057e065c28d8f9b0f7a0efc0a38ca280d70014037806724c21a0433f8197007237ac1ca806b1bbe146c6ae85f9124e49aa035c067000a01bc93080391bd60e5419f85530be22f1c1df837d1946010403584df035e0b3c15f8147818e0872035c55300de0cfc930837d08fa120c6ae81d11a6a406c37b844b19d637d42178bcc800b01bc0339261077a1efc00286db0072376c2f28bc700de4984033833f0f7e0ef400286db0072376c1be839718e60f7426f82cf058e051c03581c3018e08f21eec067072e01bc930803918e635640f38d7d090e358c2d684171bdd) (ReplayFast.packedGroup 6 0x20d417d921a826711f409989450d5e241223ec85d0d5e213a099c6750606120c4618809116611f408480f50265120e1fd8d7b24361c24361881a83ab006c221848f03aa08d623f823509950b46247867b065a0cbc16841d58cf6075223ec2950d5e232a23ac475078e0ef47864475a0d20efc789444388fa19f400d8475030e062c23e84ad099612344788ca909e613942cf88eb0886120c35a88fe89070ca42b983d521e6434c2098f9488fb11f4241896b0d6a062c48b44838d4e1abc0c5891088fb25744b286ab0316242a23ac23503a911261958329106e0dfa221c8fb0d6a249a21bc4ab0881105e247902885a3056c16843dd87ba249c2bc888687bb15cc2ba8878875707740e2906c80f701ec84743738956110a1b4c6a912210d96182917a86bb12ac26542d1895e122a163c2c712161ac44b242c78d721ab448b42b59276250c35788fe83ab0cb419781d485230cac194856308ca021c1bf422381ea0cb41948cd302c60b94047878911150786246921e83ab131c261848a83730bac3f641918e061e0420d414d829a24741ec893a829b0f4c1eb892681df131406fc67d095a447205ccc9d1c91025625686e8807b00f404a407ba15210bc7dc406f9da600040fe909880d3137c27485a280cf0514034400783ba00140f09076800b42f40ec909a8007001403380031ae2353403781e71b75000e003800500ce36dc0018d6f0a4e0a042438dc7082a32f2037c0030ab64942035c6510881019e0018721059e0afc80983ab01bd001e001836500ce00140038dba80cf0dac0014007800e00146b8800306da142a003c0050006019c003836d184e07a46a6406786ca000a003c00324a2001c2a1800524bd001e002800306ca001c3338dba800f0014001836500dd00160018527000a0db403380070d020ca433f917f00d635746e981e71b02459c2438df3082a3332035c003000a0d5c03583bd0782494a035c47d0006149c002835706da120c92880670a9a110439080070aa6404c34083290cfe45fc610925717be01ac6d88df5084a374a035c0070006149c002901300ce1a04194867f22fe495c1c688a30446450a033c0030a4e00141b6800700ce34546a881d51a82459c2438d61082a32ba033c003000e149c002836d03a2019c6949167090e34e420a8caa80cf07440f38d18800f0014001852706de0db46e6800722ce121c6f184151989001e002800306de35541b68dcd000e36a41e892510a4e1c8419486810cfe11f42418d79039a34b48bf854d1bbe379c22085ed077a10945ef87c72025001e1ab8002800b000c002800700ce497400192511b52150c6a481cf1a41019e0038005029a065c00185272382154c03d800780060014293819718460ad405c4005800e0f443408003065219fc293800522fe49442a685430cfa185403381e91bbe379c2f6829080cf0f4430a867d1aaa35746b292570521001e1e8868100060ca433f8527000a45fc928854d0a8630bc61b8c3f24ae0ef430a867d0371001600192510a4e00140038c1701de17b4617853d186d001e00280670bfe17b40c88003000e4942033c005000649446b7806700d63552033c53d0bd23572002c0050006494403382c705a235646aa82150a7a315c6ae8f03190e3f6c657812d06d63542168c00324a2019c16382d1000f14f400342d1800a000c0e78d2d1a6234d410a81e518a634647818fdb195604b41b58d28858f0b3c1638c17182630bc29e8239186e0ef41138559161901ee0358d6e80cf154c0018d6f00d64962002c0030a4e065c002806700f602e41688c228173305c61791c101710b46002806700f630bc60b80b900ce001403d8c2f0be2000c2b883d124a2149c19486810cfe19f48bf854d0c2230dc61f8291877a06e634b8be680f7000c3908571059e0afc31340678006001492885290aa60ad429e854300f60dbc03340d3877e0ef465140679846305c61b8c130ace0ef411391bb1ec100162b88005000649442ac8038800b001403e83d100064944033925d00f60e0423e84830a7a14fc2a184410322034c0e78d511a9235941de842517bd034e23e84830882348469483bd01a62f7a0c8cd5d039e34d203dc5f90bbe355429e8d5c80cf154c002807d07a2000c6b78527032e0e048e0806a800b000c00280670e4215c416782bf043a0324148406b80fa0b3c16882c7183607a48cf406780060dac2b8803987a2185a002c00306a60f441b5807d0ae249442948721059e0afc10e8611000a17e40f481cf1a5a153460d8d631b52378c6ef8de70646016428483bd0ace186c1a2893723cd0016001836b07a215c43088721059e0afc10e835300fa49442948d6f05a20b1c6a48d5d1aaa0c8c02c83bd0ace177c2808345126e306c8cf87591ac6153492a87a68007001489b8003000a0ad41b9925a800f073c6964005800601f403383d106fa000c00281911b15000e03383d124c2001434082cf0cfe0afc0cb80030a360ad46c58c231f36001c01c8dad043a0e540358db10f7a031c0a3406b8d0219fc29e84fd0ac6249a01cc06707a249842b18038800f001400182b51a92019c1e892610bb217e401c8dac800700140018c23000a36a46a4835d000a019c6c58da9000e36b46a4806b18c60f44930807b1b62184406386db028f0f04649407b800a019c6d4800707a2))) (q (q (ReplayFast.packedGroup 6 0x15c401680df0f5e04cc2168911105e218466986ff222a116c12a442d86520cb424683b3011e04cc28986ff222a10b448b883510ca470c22d894c885b04cc355884f102e0c0c36c845b12090a460ed81c503ba3902077c0ef0387001439640ef81de001447284f70522171c44e88ff0306213c77e870d0e021d4c8f789111822070a148c0ef0f5e213c48b88fb05220c0c2548675000a239409985ab0dfe1c2488a87e702e61a6447f838508da1164216890485230014472813309ee1d4c8f789110dda118c07a881681df0014472813301de1ebc148875708b61ed433a86ab10c224ac41789490a1224fa3dac931129a20d4432896b128619cc28447ad8266131406487ac8f5f00140c188e48f5b006c017911d057e0b3c00182168eaf001447281330982131427b801b0026008433d91ef223a029401740ef89ee001447284ad07ee04cc07782c5005a1a842b8865b0c2d18667ef8ff1039e389a295d041039641ea0e1c619026504d61fd80f5071e1cda002c7570d5223c427b8005026a1d5c24d81c305221ac422482ef19520a143d6829d0a550a1622682848f5b12fc3cf87010f5a35ec40447ad8f7622ba224c007044623ec142844d102e1b9c459844918aa024c4394291852213da0e1c00511a604d43ab80050d62110c0c281c319521eb20e1c181195213dc195802500360ca43fd80f5050a11742b1811303861ebc1be47ad82d6061409a84f70656009400d8329050a11742b1811506fa203c3d680f50f5f0ca40688e8b072e3d4a3d6c16b03851e2649691c28eaf13dc00388f686d31154224413587ea13da002c4f707de04d427b800709ca0cac009832903aa088c2b1828508ca0df4226836900fa185c2ca81af00021d5c1748005052609b23abc01309ca06bc000888b0342001414e88c686d320bc3548834826b04d45fd84f68447088c4b586b7122d088e3588368826b13dc09a83d103aa001c111896b0d6206044884223800e1aa435b8181122d04d627b860507a2001c25e82230d5221941958329050a1174232837d129a20d403e81090dde03d409a4223800e0f440ea896b10c20c0c142845d08ca252441786d9235e088a27bccad09da118427b475390e61d2c47d472d83162392385c0a7011e036230cc4ad0cfa006c01786188df7029c1e2469b8006086230cc4c5223916861728c248a630bbc18e44fb8aee1f4a27bc13311ca053465644ed829a2392197c12b1ead05360a6830f047e001c0a6830f096a0cbc27984ed004a006c08c817b0d4602fc2e844db88a60ec61eb86e6857b1c043dd41c391be0424424414d865e46741848629061214c418e82ef09e6001c27282ed0b420b5419784b709f613b419584f7065205342378493249648ec0e183b107a2469c32d837a83870cac194844d09b505360e183090a620c7417784e509ee18f4279800705da168415e82bb05aa19f419784ed223a05341d8844d0cda1a6c55f43b18e1623c425f879f0d661c046698828829b0cb419483d107620532298c309065e08fc149880f11be21244578453098f04241eec2e1249d070e184800709e613b419583290ba21a7c0e1865f0cba20dc3ab41c38612001c00d823f002613b40e184f30ba21a7c3428021018a139418e82ed05de06cc2d084c720aa328419583290cb60dec1f483dd11e1131e00984e50366035c05988af034221ba197c00711d60614197447fa46635ea197c6b911a1001e148832b004a006c194856307ea0df400384b5061e3e94065817a800f0a4425b8007063f0c4c0c6426d99a603d437d4255905e470c4a441fb861a14c20fcc2db08aa12fc3b78cd2800f0fd40034091861e08fa003c8d101220bbc66d832f0cca197c003868e81232344184823f030a186433e84f309da139419580250036004c19684f706520084396829d0232098431e916103620004197865f0cce492c77c848506fa11bc23f80c504aa0c6c06882d3076607e40fd9067031e32a4195831f1e323edc8468f751d6e426c02f80dd098e09b40488c6c8e5b234430c84e50026336c17682eb036600042b18004800f11bc9254005800e001238cc6550c2d1b6e36d8efc8e17126424e88548dcf12fc3b787ba8db71c2c25f46c185fe486a30cc6190d82234446c83d1030a1b6c3dd86ff222a060411085c7112e3bf442446db84c61394012801301f62fec11081b10b2a171c40088030342090477846c191a222bc342c2eb0c8b0c2431346198c32234a314c2eb0c4f0a7418e461987a62362221c44311f517ce77e8385015e0f4c88445eb85ea164c34645e185ea462a2efc1a1049a3fc22eec3ef03ab12440ea45db9af6474c20e45bda386042468245ad8486167e0f6822f815e08ba1d0c3d5074115f60b991af1af515ee18b87490acf1c0466945318b8e08f2296c593107514ae28082c106391496184823e8a173be40c64509894e0fec43a91c28a0b124468745018c6e0bcc14544d7a0023fbc0e78e3289ab158c30b44c781ea206a261c63f088d120e88a817088fb15e43e9444981ea48d2221c3d311fd0cbe19583290ac60fd41bc41338892158c09942d18e121b0a0eac32d06524842099c01b065a0ca419784430cf6123c16891f9046a037c2458495095607540c58187041e01f4068913f090611f40998303126a22e490d88208907253443289171196) (ReplayFast.packedGroup 6 0x72482047f78032008c08987f6906306640cb88310c3207340f28e229063008c00880fb033206840e281db0ffa381a3fbc80b0532348c3fb400983360674176917900120b4a411c59d05ea45e2402c1db038a391238dc0f9100908d611a871b12cd168e27a84ef0d42168c34e481d921a242435389128fef06640cb82990c321fa67b881c51ecd08861f882208e371abc4ac45a3861a174211ac6ab0d6a2582080c187020203d44054101830e062c4058023002203ec08041158c9e1cb2080c8ab0202045431588ec822b139c27c81010c7a233414b82a31f0d040623081010022008c0c380fb0fd2045411a845107e6123c26584ab11b508d608a848f003203e4277818b1af6204c37f82fb222a1f9c1f984cb082e1254255883102e605d44119145103a109c2148f8d07821a6208ac11501f2123c2778019031635ec40986ff05f644541f984cb1f2212542558175103a45141df8f8e822b123c00c82350cf613d400f818b022a12ac26585a307da18941c5871b0bb5045607c81991eda065c7b182e102d6006401181151eae0424480829710b91fa60118011030e03ec080818310960b843fb80f3091e1fa43fb8199032e215c2288f631eda21760e4826c9097060c3fb82970316212a42ac3e50995213e1f884ca9093123c37483eb0b2247d23cbc7971eb6407a420c29511991d061c287408203060c4208187100a212445d81090046006408a80110202114407a8f569093123c3f4c4ab0fd1168e24784f509ce1a2c8f983f707da168a41dc011004606740cb80fd050d20de0ce81970e5622aa3fec86d01e61ff22b7c4ad241911ce2bf847322ae11bc23d9139057615ba239c2b7058644e4239856e879b0f541e64835852a0c5a417c4b7105227cc4ee482987ae0f644ec4083847a020c11b482188921d5c29e8378903708f469980c0902f3404376480f8ce61cd2401cb6d0d6e2e3c5b68a3b10062e240c389c523862026386870119a9200e40181871389200e256864f24962db477c8a3b047e0c345768cd517021f1e3e386fe900307dc7d147fb87a62e023fac64d0b9647f23f9c6ab172d040e08186a08e1f484c38786d880a307bc11b912100a2085a3f6cd0502e51fa61f984ca8fbb0bcc34747cd95da1f1e88a8efc8f8712b424786a10206455a3dfd1fb1df9176e07c85da8da30424368470f8f021c3a109c9eb226e0de2108c21104260b4a3dec4ad0ba51ee6347846f08ee1a84891842a8f6b0bcc31b8d468f5f1c847a483b48f5b0bd43d984052272161c22441038a8a44e42b481028eaf15a42a384488e5b11842b186688de7126452f469f87f6125c2194693893a447c25f4047808e248419e85230d2500160028dec8d3700146f840b7800a02da2eec00510f9030600280c08b8300145f544fd800a2ad2207c005081d10ae002842a8107001404144f3800a47da276c0050b81139600286f28993001491144c5800a4872260c0052451025e002809683e300140f84463800a45fa081c0050205112600284fc804f001401344438962193c34e432d8fba1d0a195c32b1e860efc875432b877a0f0479942018006080467a8c5704063562194c05923990b1e00181dd03a233c215ac1dd038a34b2142c003181e07fc619420180060a141008d06850b07fc0fe8c72840308046274223838a076c60941bf8006345467a81c9182d05360a681bf162616bc58b41bf8b7216cc5f9414d97c62c242d88bde826703d40b140df809a1c847828ee881a7001404c912e8043458c0104051800a1484041404f801e465a012c60b0d1900865d8845113a1006e22a8992800b0014472814d0d3e0014472869b058d001600284630265004e3c08766800f02fc185914a800b001447281bf0026001c34f88ff0d62250a009c1bf07ea00144728499037e001c00985dd00361ac414289310eae0f4c9199110803706fc00985dd000a239424c869f08861122009c0050d3e23940df8007044500160df800509e6139419683290266131426484c101be004c88e867b0036008406486130f5a0ecc2d34021800a034a00dc69f11fe13b44a140138266131426080df0992009400980fd037e1764195801b0652008415a804f00a2250c276882101ea17748f78c7d196a32cc65d80a50d9e3112276c6ab127d0ad6012801301fa1a7c195881711fe03d43da8cb5077a32ea06fc00501bd06fe00282b509da04cc26284c101bf06fc06f44ed89da0ad601280130f5e04cc26284c9098203f439682b50eae03d43578828856b1a7c19587b50f72447465a82b519751ee634f832b197a32e415ac3bd05691ed600287b48e5b009400980fd0d3e001440b872d01ea1ed66658ccd22391ebe34f82c711c91e6e18590ee8eaf03d441a4753895a1a72396c69f1216245c2d788fe8d3f062c472814d0316239434f86ad11ed1a7e34d88ea8a630c24298469b800a14ae1fa822089ef0b94669442d885a3ff480781e51c6110b62168e5d03b641f2216d23d03b2394212ac3030db107863cd81e103b207740e2905283c314ac0e38cde83ab158c33741b786121a7a0b0c455097d051e167869a81a7051c0698dc3078e325a0a3c005065636c40a38da480a3001419581b702c201446e041c381420eca077c00123623952002c00511ca061c0e184f701de001447283eb03c216540ea8e4f091a)) (q (ReplayFast.packedGroup 6 0x2fc11d40098012221a100c00910e5040e0048102833b0024420419b80121d5a0ccc0091041065e00487ac831300243e140d38012034a002c00900090556004869a816f002405b414980121772060c00901810406004840e81e300242154097801213ca04ac00909d9018600484e4809b0024264402980121312013c0090981009600480968047002422440198012009a001c003035d004602688768013002404a810109ce00444734009802202540118009004a032c0808018804b00a400880230012242404a8199032e04040128871049e1edc11a865d0a1500a601180091026025408080250311002604a867b09ea002418c80d10c321cac3fe88aa8047061404a802902aa021c0114029812a0044484811d0332065c0c38087004605240a0884b004a21c4127902503421edc0788f9f0cc6197403084d6804b025400881990336065c17a8823042e224c06a80ee804718643958626803f16e42cf40118332065c29c801f02a6025434b8029054602540088023033a065c31b82f30771007e11580950d2e00a40808223004a241c4098189003e090444c82b5031906260148095033a1ed430c82991161009604a86970202088c0cc8197049a20da00fc19703321edc04a8697045604041118011003e198c3338869097a03bc1f7860b004a0294323827d04020622434c199032e396a111c199032e088c41b422b832e066411588378ac61eda115c0950d2e061c111824d012a1a5c014819d032e13bc45881a10456073c0e885631c5d08ae0cc81971c4607a42b18fe8844700a44388883048e1ac4434822b1119025604a802905da45e42b8802d106e088c0c580948447088c47648979eba3d940e58f788df307340ec8e228a73158c0f04061832e06647ee80610e3e400c29c861b0df1025646688ed012a1adc470484b90260a7c4584203824604b470a40198032080a27cc4ab228913d60cd819723a200a204ac101012908d61018101046913be14f87b480330064011884b0319139e35c88e0840713d427784e709f2080c44b8906913b0a5489e489792ae1abc4a74469812611a43a548939212241c1ec88f8911712ac22d86e890973e941d6483188c21ba2402c30b106118660cc81970c3220144254889a26e46f2443c2ef016d22168f691d50d39220630a85690c2d213e255884e90fb01e48d548798a4e121a28bc5170a2a1a2a43bc2811df521d6007800b023121ce0ae8097059921be35886a913a921b66b783b482d303b40b4469f9f02047c72c4211889e1a7a001c0030421219e1228cfa8e570bcc39548658c0a40520bbc4a902ed13f616184fc857f146c6c24147857e051a430c58910ed09f60a4827d01fd0816172820490bb000c440484585ea310227ec2cf09f9210625882ef0612040e0818bf68d2f0bd434b483b8142313241bc19b033a19f418482d2906319ec6f0481d861a0b4a11ac23510391cae0ce81970e5520160cc81970fd318640e281db1c71002600480288d2f164c8bc422b8332066c115452d85ea14b2101c20312261ab44844627908222aa2d1c607047504068fc810084570c341154095812a116c34b8187012a23b431384ab0032008c0488113088a11c442785a28e3348142654697812a193c34b432d877e0cb204ac8ed012a1ad447340958d2e12b408080110046065c0c38805056e0bc4350809501fa1fa204ac4ef07ee061c25684e70022008c0cb8095099644b48c280fd0e320a3432e88a4900b0fdc0c38101095a13bc2738011004606740cb883b100a132c8c280fd051e198c452480590760044011819d032e19941dc47f7851e199414347e98cbe195c146471b87f6176a34bc8ed0c4f1aac479450d81ea489a0c9c4ad03250dd6121831686371bfc3a542c7892236e2115c5c7047108a61158229208d0ad60cc819b061620c2101c6b90d622582100c0f50e3506267ae8e9104063dea014c02904020c244798263056e0a7441b88ed0d5223840c4883a850b18147ff422391e61aa4470420180520c1c422802904020c14449420184021c046bd88aa84031c3477e88d4837f1bfc6bd4029863600a433d867d020206fc444888d0d52220a0dfc0290332065c15a8571040203440df8223050a073c67842b580520c6c0808375056a1974163867b0cfa065c313896712a623143568697034214344ac462780520c6c0808375056a1974163867d11e613d427784e709f2065c35486a70d2e22fc4a781a10a1b341c3028d0a86eb00a415f831c863700a415f8626858f06640cb8d651a22071469e42b58332065c15a8d5519ea072c68a42b58332065c16382b51a0500a6008819b0032067400f802905de0b4c016802f0ae21a44052402986ea14340cd8019033a0c6c01443758a1a1fdc1ba87e9110a222417581010d66220a3f4c5630332065c0f043758a1a1fa40cc819703c215c4068836f06ea158c1da880512b215dc49448058af215d449147f7833600640ce802980520b4a286c7f70332066c0ce81970a1a0b4a3f4c02d0fd2448a26bc4d7100a41340e48e52906302fc11b480b9fce074481947e985d606640cb831b03c222ac3fb818506ee0dbc3f487fd8532202a3f4c023002203ec0cc883103421ff43f44831832e3d7c802841320151fde17588ab06360bac0088023030a060407d88310fed215e30c884b9c8e) (q (ReplayFast.packedGroup 6 0x11b20a8c0610026045419083251af605444648647053a343c31b8571092224bc3a5888f0b2610142c3896307b20e743b387650f021e7c191844d089e19b4409894a8647045425f876d093a03d415ac44910c505466bd8061022a0c8419383250cea126c35687370ec6054446086471a1e15c42488925073a12f434d818501ea209a0a8c115064a0c9c24d86750e6e1d8c6bd80610642480c0a884bd106e115415a839d0ae2191c0c28806856b206434b88b482a3480c08a8325064e126c33a87370efa0c8434d841901ea18942f58151030a20620a8c74b030a1ffa030c3cf119d004e1e787f90026149411f882105ee0c34191889b056a23f2009c1150ff21acc1e788cf0612054426b8627107e343c323829d0c6e3004237849100c2148448f8405051a0f6443f80ed0126004a313c3cf022a189c4674151879e1fe408a86b3119e0544313c1850f59054608a815107b20f5c49e891b0922207c68788b682a3233c3c8811502a212fc31f879d036e1dac2d5872b11ad0c8e313811482a30454193832302a210c23c8c79102292086292809110991e4624b849d09321e44426852510b120368a2835100e60eb23fcc3cf0ff2233c29288dd022a0c941938673092e1cdc37f86ef030a20323fcc115119e23bc47485251072237441088ac879f045435886b9079e23d447482f905f6211c36e8894879f045435883cf11e91a5e22f8c990c8e18dc14f802909e7194433643cf90460f3c08a86b909e6193c34b882708be210446086370ff1210641181150d720f3c34b823f061a229c048885b103e12f415a89388d2f08fc18682b70122193c41c8c390d2e207c6bd844d0e061e042b18e3b083d1a5e08a88b71086224445a83d305690f3e08a86b90d6e0f3c34b4823822a1adc47781150d7223a408a86b109e620544118841106e212443f8d7b0bd61c0c3128781083d2126420844f0229210641c881f115920fe40f88bc9047208c45688398cf6343c32382f30c6e11c4237858b0afe1ee407882c10c461a742e18028906f04543d68115089e22f4412c29f1aad208e41188251af61c0c3c0841f0c4a0b1c674891f052644f2411c1151043113c40fcd7b01f21c0c3c0876c902b0454193894b089e20844478815125e12442c88d0f103e1a2a410c3270bd6315440fc6250bb6232240ac321064a024c3a587050e061da43c083a30eda15c407c864711910f3e1e7895a90271944325802289e7045422a84f29017189420f4539864e0c9429c480980d2457a3fec5bf08e5045608a88e2883f0c8419380f9083d1fe614f866c8f8712cc026817a800b158c337800517f51eb622a87ac8f6b115441985250f5b113c4124791861e08fc499476d86420c9c20d44d7928e149448743cf8c9e12c408a895506460c9490684431df224f445484d70b56217c24c80af079e1b4c0ba47578b86110a395c323064a0f5c1e4469b86420c9c192842a8d2f1adc35889688c4f0f5c47e46198c320d4c1ab83551ce5186630c8e6306d6399230cc36d06de439a009c321064e0c9400945dd81f2106a009c39f0026106a29cd1a50dd91396309862f0129135e17c82fb107d10ae3c8841a86bb0b6c14b91bf0f750ad6057835c83130c340c4411589ae045421582b503061abc43144d7822a0fcc21582b50306177420b8538822b060c26b82b510b60ad42158321064e061c3fc8cd509e603d438184510f02216408a841e89af0ad426b818310a5135e0c184e5056a218c26b885e89cb0ad419383250306216c43191ef0cea129441c860b09ca2142305c59117f5177615a81870ff210ac22684f28a731ad442f450b891e132a279c321064e064607a819119a9135e355842a889305fc419442b83160ad40c1884c8637474c66942b586360ad4215846107e6105c224431b8856118418d84c187e6105a1aec323064a129c8ac817486370bec1f982b50856123c230818710660c6c36c835d12950c6e15a8187101220ca15ac3f308c2061c0c5842b091e132c25582b509520c0c33a8327064a11b438a84c10cea0c9c19284a908da1c5439b86ff0606123c26584ab0636135c41386af1029135e36c8cd51205130640c86d9123d0c6e61c884905aa30f215ac42b091e11841f984cb09560c6c254867506460c9426085af07aa0f2415a876c8637118421583f3091e132c25584a90cea0c6c68784d68637061c18d44e5a34a1d2a26bc4a9060619d419383250e6e13cc37f81090f7622f218dc327064a209c8f7873706361ffa260c4c1030e207a260c4e5126510ae1f984d7098223bc3398327064a10ac37786ff0e6e129c499442b89460c9c1928451101e10aa264c19b0c29130623084ab099611c4477867309ae0c9c19284c909821cdc27ac6ff0ddd132625588ef0ce6135c2308321064e149411f864f05ee111408284f3094e23f466a80f50e061e0435a841f099224e2279c327064a11b4276c71502e5139e254869889cb128c33a83030db20ad4386442b8f0e10aa26bc18710191326312872c898b123442a41158c4a0452260c4a709522502224c18b122910ae1938323021210ca1d5c3ab10150306060817a881f116c42743b983de359a18cc1ef03f61214064864d0c92025c10e42b5864a0c9c39a427d8b2a44c211ac5930c2508ae32e86a082070c24177849102050126024872e8447) (ReplayFast.packedGroup 6 0x18bc457484b8e961eec542406b80d6212c04889098d6e1ac45cc484b80d60244358884b134e07e4587484b80d61ac4048884b13c207e45e5484b80d6024435889031096241e17c89e9158a090c234835d0ae2191c5a8484b83f2212a482c01b06d107e624c81f890970be44c987d3048615c437886471095240e35c86b11202119c24c84b917ce17ac62a86250bb62d42480c1f9120122363dd888c920323d44fd436986d212fa47fc74b13010da63b78cd480d701ac1b48bad01221aa45d7436980d60da457d80910d522bf21b4c06b13760da404888b288831acc5d0436988aa024424c84bf0f3e1c043ce876b0fce0e142598441115501ae4dd806b173612641b48455097e1b9c3cf8b310e02315427b8aa486d301ac5d086ad01222e92035c9bb012201ac5798499110611541b486e701262b6c62a8a7691072bf43568af880d726ec035809111ea220c5d78aa711fb126c47c4883812212cc22a888291f71f4c47bc3f50ac635fa441c385093212fc3ce879f0fce1dac380874b1562110618085b924421a641e483f90c7e0cfc22e844080d726ec0488883093201ac47b88f981260da247bcaad0d5a2ac2441cbab0d5a2eba035c9bb08aa024447b8499097e1b9c3ce879f0e0201ac44186ad167101ae64c8d0f112611c403548f78b6616e45e0406b8ed60e1424c84b307920cfc22e806a91eb164c26ac3f509a923ce2c9861691e31ac435b809113f923be22e866891db2e843568ba491d72b542b98ad685130a24474cc990c72008a08dc2e10235239e7ce8d1291b3185c30985570e5e23642eb48e588ba05fa471c8db00012386021833c8aa30d2c2ad86510aa1237e0f8821691b7419c46d48dd9dee3c740e58f0891b7411c0e5909a91b307cc60a48d7824a3f3a46ac46f2345217e65087a3070117468af885f0ba10eae1d58ff92092072c85147a79b120872270c4e122e607943d348d3919e19c2468cbe50d522f9a467c3790702233602191c4919707bc17691b922612326835902f026204bc70448c789be3f8a462ce4d02523852461c6151102175a460c921070522fe4e386a9139122f63598b988f4f073471e4463860a0bb48c383650f4e449c8928d2b08c51e9e18281ef1a26461c00b87a691773e44734811f1f9d22e6409866e916f08742908216916b1f1c6bd48b397461aa45d248b1967a1aa459d48af8eae1ff401148ad915a1ae435886b717f922b645686a90d5a2efa456cbc10d662f0a455cbc30dde275a44cc63711321402454c379114f010c1c0489b8c2a184c2ab80969133352c8b6489583e6008a449c7b50c8d224617e8a3e843f317410f488f81ea2782446ccd31371221e6bd8a24910735ec59e487f9af62d8a402c1ef100921ce31e866890e305746844869856e085a423c45512f5026e423809b0031218e1c0837b0a320cf242fc1f30439207633e81ef103921260a0866e89c3395c82881cf20ed098626f84e309c209848b744f189e221248cd44f189d613c48cd485b8d6e2f5a42cc4eb22c121562388f0690a7166c2c48022908f211c00c4851851e1964143484f8cd20a0c337484b90962722426c55b0ac2008a060c30b0181212e14b8b2e90930984616484783e24072421c5932241210652686a9149520fe2e38bfe906720cc41bca710d6629ca419c6a90d5a29ba416d1490d521ab44fc48278bd6178432c9204904703c42e181b6904311544f6481f812a184a40dc297164d20660738236902b1a6c522480d8b422aa21dcc2f50b260ee42f544738b8e11cc906846f090a193432488070052366a405c40501e1201e07891fc8fff10140cb87b3029219348fe47f98d5e2f423e4c64902911ed62cc858700451eb63d686b90d622fca3d6cbb30d5a2eda3d3d12704c11e4617081668f073bf45d3453985fa14e23b6c49d0ed91df61f884dc8edb126452c47678d5e299a3b2c2fd05f6299a366c6ab1599004e00986cc8d7f004c35f44dd80261372364c0130f4d0fc600986c883270fc40c947638d6a1aac5f942e3a22a3bf44f141478c560b8a051c30b02b6165417881ef107a3c1453a814701460254061881a8e5712341f281928da70de42a588a48d370a845d346278d6e273a29cc2f9162d136635986b71765135e35489f089a72b343568ac888931aa435b8bb6883f2ed43588bf488331ab45fa43cd879a2fd21e7c4a717b90f363598bf2873b1ab43548bf0864f029c1b243258ae211a2191c64d0ea50a8625382a0864315e423442b5804e185a150c5b3015e3bf436983cc8233126c1e983851dfa02bc2dc910881cf039c03a811883ab15148af864682ff07542b186170fb218542a2809682a30cec10741158a962032030c55f0c2d004e0a88115064e0c94009867509361aa439b877d00c220b422a80f50ed901860c28060802705440308013022a0c9c19289690ce605fc3be87830e6e1c2424e86ef056905fe009815112d219cc030817f0a7203d40c2883282ff045424e84b910c61db40bf80f510650546030801305de054438187010e121e043cf839d05420c8449784911a1e1a3c40588c8864304541ec8323030a1ed2150c06100260544384839d0e061e0434183cf022a1364190832709a6258c35d88150fde1f2415088c90c5a1a5c3da84188543045440f841f0f6a1894150439d822a0c9c19286750936)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ac447d8bac8f430c2c05f8cef0222060441f87a112be2b1424c88468f430c2c05f8cef02220604358849b0d52257c55784550dce12fc542879f0f42326432387010dfa162c04a889892bf07bc68949418aee2efa0d4c54919de043c08881a89133060442582f3061602fc677879b059222620d4c2f5224e06a244cc105109603d444c8293026d1bce0128842837f06fc3798972837f006c90a86f3037e2722261c9d70d6e27f400d83b9132613544a089e8837f1bcc35689c50d621bcc00d81bf0986261c3c8c4d512822732261c4c30b470f4c4df44c3803606e424e86a9098612fc226879112be0bbc74f8d5f0b452586380874a8b470bbc8a68d43078a041405389610b1615fc409844710aa44dc34785a30cc6238a4b0d2072456196442a495f8d52006c0dc879111f6279a3c8c99113060bbc74f80ff07ea158c07c8f75000207747c944c38f3e1c040dc874b1af6260a0dfc1bf077221ba0dfc6a9093a227c4f381b907a626dc3c884bf089a06fc18191150fce350c1e28105014e461c1b285ab226e130c34c4791860a07bc3ce879f222a1c041e28791014e023c689800b119525763a5898e88031004693495b87a627a24acc95915621ae456a49598d621ab455648bd8d5a22f24abc923097d15662e2855892a71ab45b8494f8b8a14aa41bc3d3106d24a616c8ad68de71bcc8ce4905920a1ac435c8a70920b29243568a4c9083210435886b714e5229e3a58cd51561211e4828ab08de7006c18285250c52229c494884714e20f64379484789361ab44238a2b0dce0f4c52d4929860a18a429289570d5a2cac24e84550ff61b9a453c9290a4a229c51e8a3f0936006c1dc8a0311f20f4c51a4929893a006c182862912520bbc1dc8e9f01fe24f44a7801b07722a0c47c83d31649253e079816107a6253a0b0c49d02c1253e54c81a108aa251622e8f62927b1e7c38087bb0e962a0a494c8a700360c14314849d126e24a45c149378f3e1c043dd8b2c8de71154379493587a646a20f8c79f0e0207c2495c49d0dce2caa450c945097d227e177914d060a07bc2f585931256359a2ccc0c3113e15c42cc802d114229d401280bd010524c63dd874b140124ae2c9889e914f006c354893d093a06e429288a7170a24a61e98160914f1e7c38087bb165d20de1ec8a5a80d721c400c401b80d6149400d883715e21ab45764837914e006c578801b0d522bba225c57917f9006e0358525003624a45bd401b80d614944a78837125201ac00d8953126a24ac22581811261112e687846f08e20a7464c863705de224c3148651058219ac44c8541089524d60c0897e925711540c086f3945e1bcc373401b80d620dc4a7892912b2254c4958c99089a24d449b85a10ca2224c00d492b893a12fc3ce91151dfa24aa4acc94f1252255c4fd82a113d1255e22a8953093a25563738b2e92a70f4c1ec8be6929f01ac29288a7106d252e1e98b84906f20dc494806b0a4a2dea472d1c70e1920de494806b0a4a23944a58181106d252e03588e51252252a4a6c74b012633ca4a5c52512962ff41508be892971acc5cb48e591ca01ac494893d8302149451f48e580d624a4472806b1252149448989e891cb149449e894b053a0fd44724913922617ca4a5c525165e1eec37f91151dfa2e124a4c3d32465251e1e986e68be712742f9494587a62fa2494c9290d5a2ddc34a88a70d522de4494c06b125206043568a3b02322e024a1c4550dcd24a64948695114f1174453493d87ea24f2494c9290d5228f408c8b82928315c43e9493f8f762a1a49ec56309aa0334461492b970a1ab45c042298b1e2682113c92b04523c641138f0c9277033c787493985de18dc3238c550c520a741608cf6926f18dc14e866c83e31d2c54f41a9804a1ed410e821b03e607c40d48022926b11544fd45598ab21852499c74b141d24c650985a114e124be3a5898a914f158c1fa84d50a56162c6f281990336229c19e492d943216bc510492ba13e41a41128f3c92530604035485b8d72216a493c6730d85000e2908002904713a4411491f915a2ee2448c2fb1121210e17a8842877331541dc41998ad2066248dc24306b9223e17c82fd05f62882413c2f905f62872035c06b1236209c35886b70d722f5c4938bda904f01ac48d86b10d72209c4478bca904f246c358806b08ba23cc2b1891f104e249c4f08b07168e3bf416b870d0e022232413c06b104e249c52b48f38d722dda035c91b00d60f4c1ec88f30d621adc5f28be9124f158c22e84b10c9e1a74334866f0eae16fc485c8e9054523ce03583d907a6246c3588b85111f1174327890b1701209e41388f312361ac435b809117b5209e47984b3123601ac048845d124e12f435886b9160e27845ec8563111e247c88880ff168e1c0c14b835d0dfa3e0409b8243020a209c55e492785f20bf458348f391e601ac1e9891b120f1ac435b809117d123ce048806b07b20f4c48d83d10d622c3c5f389070ac623ca492c0f3244d248e1e9890c923f18dc64c86470cd21944014491d87a60f645d5491b80d62d9c1e98b64922f245c5d083d31755245e1eb83d9173524564e583d31399244e2d5852a9217158c3348635121524465b8890f8d522dba486cbaf0d522eb23becbab08aa23e43738aa718aa2cca19ac74b156101ae035919c86670cd4199877c9217) (ReplayFast.packedGroup 6 0x282c27d8a58879b14c453141f1893a122c229810903e20f641e641f18916006c15287fb08a612740f884be8917006c152830909160f6431488d08917127456488210e961c043cf8965097d0a9618482a5091614c641b88468917298c1ec87b9144e1db44a142a5909614c4245810908a60a4c34982a5249d212e184884b07b21ee4468c455093a1b9c593484b861220843dc89651255159e8a98a4888fb00fc1ce847d2339136626c8bb488fb006c47d8453092e1a1423e85670e021e7c41b84be8acf257c35987bb145911f62298497021211f4245c3d307b22e0223ec693097e0bfc23e86b3126e06e4577447d95da06e4495443594c61acc532439d807e10d400d803f08aa11f400d83d9073a248c5cb447da39600cc1ce443594761ab451f43cd897e1a4c3cf82a50acd0e765c486ad17190ace46886ad0d662fa20cfc39d079900fe159819f007e060477c86a30b7e006c41c880b22c60f4424b8b6707a612fc3cf870110950f465d3849907a100fe0cf82b30d4616fc00d8ef9022a060401f89190716041436e863f096a056c33e84b711e211f424b8453086a12fc1e98af3175a2a9c172857903da09044a644358f3a1e1421a83f90926122a01fcef90d4616fc078855d075a033c065803f0c2d11f65d38aa908fa2ed2478cef90c921a8c2e1809709a923661768cda8567067c25b82b30d0a0632159c2b3033d1b6e0848a308567006c36d8473056623641e9884691b328d459286c115cd0ace22a88d905651b6e00d86db0f22211c1e98a3515ce0bfc36c870d0e02486c3778b4e908f114c3ecc497006712fc3cf877f0e0200cc3ce46db8db61e462e3852a8db72df41e98b7d070a0acc22686db12262ba236dc7d90e0a0fd42b1852b09aa1da42e18571207e2292278c3d30db50f4659a8947174d0ace3b688f1128a12fa0cfc3d10036067c0c0921909e21e4415986470ae224c44238ab09263114c33a88fd0f3e12fc54a874b026b1bfc381878102690ace3c8801b07a2067c0c0921908a6212c380879f097e1c0c3c087050e4a1bfc1fd80f5026a106c33a82b305520e541cb8ab1167a068410649038fa62e9a3c8c01b07a2067c0c08aa90e961c043cf92190f2212dc01084be89e3486426184f101260b9422981670e021e7c4ab446d83420a647af419f87a2467400d91cb033e11b449c894b171911b600d89391206248c2298675126224f43818709097e1e041fd80f5071e11b2491c25511fa1c32481c93d08aa12fc46cc3d316f9067e00d88d92396240c4a581b9053a18a416082f71246284c5398a210af2024c0f68c8d0c4a067a491c453021227cc349870d07a61c043a58ac492072fd456685791229236635491cb13f62e2a0cfc2e505d648c4145819f01da058c382872504190f4647a83d0915718ac6f443d191b2006c1e8818109e248642298923097e1e7c38088aa91b3006c1e8818109e24864229895711fa1e7a278c44917690f4647a8954801f114c1dc8c552396003c1e884bf0f3a1e7c88a870109e227cc48144f184aa258a007c5eb0c5e0ee462a85e108ee11bc17a85930cf608d430b8c511b9e236429e82c3001e13c24aac95500362e2c00d91cb13f6114c5398be902120f4c4f249fb88a627ec3ce89ff897e0f4c5c149fba22a095451e495580361aa48e589fb1719252e229894b12a927ee354845313f6252c25f49fba38e1e7a4f9d14f0db1279634983031731268650e825113fd25ae1878819075925a6317869d0b86008a114c1010b1e157430b80d50451259e189919c92cb0f4c4b249458f3a1e7c88a870112891ee6178867d0c6e191c20285870f7125961ec8bde86330bb418c49638f76288a4a2c9451dfa1f62019c3fb19a604cc07a803292bf1eec51549458f762d2248ec2d905ae2a4a48ac7d317c5241e1e98be292071eec517403388360aa401948fd8efe1c0422983fb01ea04cc91083938726106a47dcb8b0d662e22478c6e715b91f663dd8a268f230f4c5d3476f82322e9a379ca75012906fe26a85591102162c01488130c5e19a20b0c2fd05f6295a00dc1bf003648540b0849b8d622dea0b0c1bf02c22d92220c441174505860df852516f606fc0b081f98d5a2dda0b0c1bf137a006c41f81bf16f6006c0b081bf097a1aa45bc81f9003606e41778e9f01fe06fc54b8b2301e606844a24161837e26f400d81bf02c220fc5bd41618302006c0df86a903f228cc54b84f70ede05820fcc89f16f106fe0fc8791037e006c90a83d907a624743588be6837f006c41f879103f20f4c0df849b122a1ac44f4449b861602fc677810f0222126c37988f1020a12f41e8856309aa156422e82e50052493c14987d891e320fc55386b11589126e41f8907121907e60df849b03f21e44048889991321ae435689d6913327ec35889d28f43024448f41f9837e006c18580bf19de04440878791093612dc90a891f0f42256447e81f90d7215dc423c7d3175d07e65e081f917cd1e868a5802505ea449c0284791830206fa261c4c315621adc56b44c38d621aa4557449b837e006c0c0883f0936130c00d81bf0f42126c0c086b10f211e8624d830b017e33bc088810f030220fc3d0899313ae240c47847a18d6221bc37989868937060441f87a1093623e424c8b848efb162c04a852a8937211c24d86b10bb223ec3be48478d52)) (q (ReplayFast.packedGroup 6 0x9a4078919b012e0b044df83218ce60e142538efd0e1a1f7c39a868707f21894311420588c219ba0b0ccb1070502ae4e18047040a15bc05589cb13c20c8405589cb0ade060c0b091f9135a2624191c2d91af61c043a4824d106902ae0c180ab130e25d419189d50af21d2c04987050e1232343b483a313990c8e2b789d7030625d42548675091e103c3a589cf0e1230644e640ab8ade02ac4c983230d562642191c0ab091e47e42078983131a15bc4c9818312da12a433a83fb1af61c24361898a81570c8c20686ab05fa19d40c1882b12fa1d2c04984a90dfe1c1438491150fce1da46a183c5020a016c2d4847108de279c361838501560fec1ff83fd13de116c222863f0d3216dc2da83c1066516a60c1897d095219d420789ef1832279a206c32305fa060c24791f9081e103444e8970881b47e417e867509521d2c384889d135e30644d84323830615bc4bf874b01261c1438487690fca0c8c4fe85790e6227a41d1c385094e0e8c1cfc40d124d0c8e2b7874b0dfe44540c1897f05f60fdc24789e9094e05d40538323113a26e2191c2f30d1e44e431d8633012a00a430a854304750c8635589de84d3170c1914205938608140c189bd132e09a4190898484d3261c1cf8974840b270c0c189c3008e271c3628205139626244cd897713c2090c2f04205a3f209a44ba896d12fe25bc4b8888f03da090c1024269a3f216a44cc898104d226522d4d1f90b5226e44d589830486007c4d745a98b52091c16b82ff052a0c5c3a38749222a1c0477e892e8d8b123c0c945e1803e27622e0c8912279081633a82048b53261c1cfc74b0dfe445477e89cc86670ccc1cf44b985be07b412081a1058b024c672874a84d30bec44e4205812608143784227864a191a104c7c70e9507562bb80930e96431c1d04047808e270a0c4c6a31df2056c65385c103a9011e0c584b9008e27144de8985041216842bb899d031223fa104c2091396261c2bb874b01261c143b483a1139908264de820904a22612104c985030625cc8fc8227058a482c18685c91cee03c431a80ff05b20bec18b89a904d20822162c5770d5e1d2c04987050ed20e844f4422792c21d220c4c70501260e141ea9072808f12e40c4804713a6268c17c824723f226d4100c29505ae36f20ccc18312fd011e02389bc8313271425c82f50312011c4e586af13c1057e100800b03de0b14100815f23b5011e25c85e1091e0bd489c868f0a3a060c40d8199119a011c19e83f3001a002c05841999036123c3d9819705ea44e42c3868f0a3a0fcc230884d0fb2066446780cb01a2153c3b687fb0b521b141cb8226904303e44d5481b891e1ecc0cb82f52272161c347851d03de32c41f9851d08c221343ec8199119e032c2a7823a8ff7266435789a68fb30e0c2a0837a8edb092412989988d8b420c2f485fb211614f484345e189720bd424788450312265c4df82a112e512e64e1818b0937271c4dd86b51389126632787528917060c4ba447d88fa1a9c35789d488fb274c35589f888571574011439d806610ac1ce88f316c9119e5ce86b91799110642d8440873b003c019801b08ce11f441c8ef90c7e0dd4080839d0aba162c37f8785054a04143628b7288fb00cc23e86b716f111f6019842b16c9119e8ce842b8302003c1848629003600cc5b9845303f22c8c1eec29907b907e60848a32801f003c0198b7a801f003c01981f887b309541e8d1af09ed003e00780330935087e23e86fe801f003c019818116c900e60fa8018801f00cc00780391482295c49c86a914a900e60078033007224e45b24039801e00e401988b30372087c5ed88e513e5087e3548b78801f00cc51980330072087c00d8b7b04aa1c34380800f073b13dc49f421f8212114c10f8bdb168e03cc14c8816843f0c0c354921b168900e600d8b73006700cc01c86b9043e335422984970e021e7c3fd84be87232cac576891b153d0da65768469153d087e00d8033007204de35c8b88807f170c2954039843e00fc019801b107211cc09b849708a60dd41c881010aba162c01c83688723114c24b893d097e0f4c1c8874b0dfe44548e18a3487232a2450486c114f50dd63fe85e10bd61014405846f12d104de41c831301ea206c8ce81010aba162c22a91110e061bf409b8105054b0eb40678616843f087c1e980330d622e1210fc0330d62006c01f82a508a6125c25f879f0e02087c18988a6843f006c019803f054a125c10f42a58d62241c35882a5159a2f8c24c88f8854b1ac435c85eb1202315431284670972176c5ac421f8d721ac448041a7a22e04d616c82f906e900fe01986b7003600fc4b38b8b020204d4229849713fe1e7c380874b154104d62ae858f0072114c24b84bf0dce1e7c3809111232a03b40478b2d0c72069c178821e807f1adc3588bf50d62114c24b86b719aa1c043cf88a080670e7400d803309160f6442382a480671db41ce81f1007e006c09a83d900660c3c8b187d90f720f42019c455243200cc3d641358eda0e740f8803f00362ecc24b8453026a0c3c3dc8b39122e1b9a09ac453092e2f0433a83fb01ea23f43cf84bf026a04cc1cb839108551db61ce848b0a631acc5b7448b873a00fc5b6447d8f0a31c21e6c7d317bd0e760c081f1873a00fc25b847d03e20632152caa909f62e9a0f8c01b054a07c41e683d9108e) (ReplayFast.packedGroup 6 0x1c0418bc74905360c5a3b6c44f24651d4e35c8ae08df71ae437d473b92921d2a398c6b115c51bee3588b1c8d8b1adc58d46898d6e2d7a319c2dd12510c9641c8c550a0a191c4d38993064a2782310c505001d183e68784910739177e1f780a10b2a21b441d45c985f61e222ccc2ff239d15ee1fa8d3a8adf0fd48d6452d87de405a279d1ff2072183a231c6c51fe2154c75090271941075e0eb8ef485b30684506420b95fe47120b4c08501020062022c16909120112073d0eb214e44047a187e121e903860709180808b039c0c0816901ce011462a8d77031331540c44203a06e080c7a781271c11039e022816905ea19ec27980e703de345c182859881cf039c0b441a98a8a008a022cb29035201140b4889f030216a45c98a391af636ac37f8463222a1bea0d4c169008a0604073c8f515d6177c51c404582d20b64105811d01ce0634421852d008a07bc0ad80bf0616239c40240e7841605a416c85a903de0474503815b0f3602fc1858805046e15240d480e702f611bc0cb42d996d60b6459444ef85b615ea16cc16911ea29e410581690ade0b6425a85c909dd0b6616c8a1a896b0bd433d830f096a3be4405858703e61884064821c85b30b6453445df971e2dd41508b7e8adf05ac279ca07041513be1058b5d16322fe417c82d984960d72105c16911ea05a42448047030a15ba0b4c20b02d20bcc61c8a9d02d2082c49c8b7509de0b6433a820b02d2191c2b88b6b19aa11a43848aeb16fe12943198c990ef913be1058169104a011a207c29f19d10b66105816910722e4a0b4c20b05b206142778aab02d21394207416985b206142778aab023a05a455b44ef84160b640c284ef166e13cc272857f15be2d741268b4b003e1a22279c2d9030a2cdc08e8169168113be16c817d09dd0a5614a85de89df0b640c28b6b09e6082c2778b930aff12442c8868b0c5e30e415b8da30ffa03c466b802289df082c16c81850afe11cc5b582df05b2061408e816914a22c0c5e280f91dfa13bc386457f85b2061408e8bbd02d22f5218fc2e512990b6654e820b05b2480c5ba818114722ca402382ef01ee03fc3a580930dfe445418f8b9304aa2e1c74f81a11d1a158c26a83f508ba0344460431f88e6149457582ff063d0b6654e857f1651099e16c826709ed15fe5b589c305460a5c07f80f3049a3dc2014c57f0b1600a440984008c7723dc10644e5892216441f78da309ca1a2a100c2430401103e5468a7d05f218ea105cb8f081e0604105440f881e0614105c20b16d51c8e1f483b48d8b41ec81c8ff0881f2a740c686c503721b146878491081d1b160c682ef0d8a3a7c07f8b2901e64092362c2ef136603fc74f9236881f103c5ba45e185320684139873b0daa13da279c29505fa0b646bd82678e021d24922420b971e2a746b9820b09e60ae45ba420b9ae6178410585cb0bc2124410584b502b6099c08e82510cf6024477c86a31b4603fc2a280f122be0e1c34586590c3e195c1d680cb119117862798b748b970bcc686420b8416099e13389c302fa28e2133c3130ade1244687826689d312a46d7426789d2099c128850185f60802277c70102c913a6189856f057213ba1e7c4a3079d0ae61868da309d202dc15c85010292200401145018c5e4592274c4e90b96201a277caeb10ce2dfa1e2c451249d0c7e36c8b868417047418f41698ade011c0b4850104160f14344829f0c6e191c277858b05820b2412e8029012a331c11c43c588e61d2c37f911517260f1405385e11ad6191c277858b0582020e164825d010518ce5c383fb0d862dfa2f0c4731b6644f2280ca9d02d215bc2398db3113905a657580470ade1b140b4820b904a2a320b4c0470ade1b1416d86330e6219d417c824303da024c2f0829f0c8e15c410587230e4e095c36a81690a011cc6568822716b91c561c283208d8b2a7413185e185f2090c2f0468982fa28a231dc247040118ce3198a7d0c7620e456f463b94f22272319c6330c7605f4506463b8c7620e4546463b9af61bfc88a8ac08c6729e412188390bc335ac37841a7834e3bf22b7cb7516d615bc2e4c6af171d16de1ea91f08b6b111c42a819b227115be5b5856f171e1ad45c8456f97262e3c023817d0ade28e20a5c2f50c8e1ee431b829f0b0e0b04145880b029619b22b7c4f30ade16a618687ff08de482435085c9101515be5bf82a115d513ce5c78b7f03aa2a72245c45f193218dc14f84f31125103e54e85a115d5103623885870f6a1a24405862287f3024c5554321893e483a168c5c7090a193455f41998ffa202c77c40aba1fe0fec1684047808e062c4e140479386011c055819913760fe4355832087470a544d443218ade27220ccc199137906962ae858f0c2d06664e180470156066424581a513ae47bc4ea82e9133212a44e683850b721c4c77e87bf0c7e1c3438087df0a261cb41cc8dca84d318ac2ed41a5891647bc4ea82e907ee266413489cd034a15c42c78583012e03c419082c11ced06664e18047015606648f783338d56271a0ccc3f7066606641d181a486670fdc4e481a50666265a1ffc715124d069613486130c2e16fc2ae80f1004639dc16082b7058608643d381a50c62301407284710516199c814433387f2163c2c180f106661d4a1fcd1ef138d0e8e2c7810112e50cce16e89c90b06163c2b8867d095a))) (q (q (ReplayFast.packedGroup 6 0x1a14307883303e20aca0cac195172907c608482ff08a61a4c36c870d0e020f5c3778b94832b1aa45cb413f865e3872083c2eb0c520b0c88540ad8f7e1d02002c13f030a04fc00280ad020e24e4342862906220e7426b89ee820f04fc0c280ad000a04fc1578189020e1a14085cb8b0d522e32083d20308160e7423b898d0e960b8c37f40ad855e062409f8005020e06140568195015a1a1408540ad815a0c4c106838d03e227b415089e2841b12242054107855e062409f8005020e06141c6831303e227b42d0898c820f04fc0c2810682171acc20c410783120abc09f8005015a041c0ca86b302162b2a0cac2eb17e21aa43228bf28217219c3598be0820f141430789da815b02b4527818508ed02b62828434800b00140c2813e800b04fc19a8005055e006c29285d3020e02b422a8106815b02b434182b311ca3bf2083c505105902b624e829d193214141598efd0e1a4454380879d097e0f5c5fe871309ee117431f8ad30cde218442640a985ca07b417f80f509ee1bfc3828703222a1c943c0817502e6108420e80a9015a041c23583fd02161b1c12c81950eaa0fc401d803704191106120859e866b04fc0c28334845b08b42dc85b314e108b61168a5e866b04fc0c48335000b006c14e800486a3184c30a8557004d0cd600d85050a4a20ca116c5b114b504fe1578189027e08b419a8351088211a435b8b8a88d30bcc31b8c5510721a342b884690d622b3223bc03312f111060c482af027e08b419a835108821adc5e7444190721ac45e8440b873a276a1a8ca45173a244c5d34335845a04fc15781890036117c34b878712120d4400d845f0f0e1a5c64c921710820cd4640890d0be60e1408c8efd0b562f0c386889b0e02203c49d840b0dd90cd619a890c86a3006c22f87870d2e0d4435b86b117b50d4600d845f0f0e1a5c459433582323bf48d78334845b04fc1578441045a0fbc2828b690d6e2f8477e870d0e0244440768cd513de0a7c0acc56308ca021c8d6866f06a20562116c441027e0abc23b840d0efa08b223bcc5908ee2442116c6b10d6e326462c82ff081a130c5f481ed048602bc77e859f0e2216ac394822d036a158c1f38551004e183223bcc990eae110c01385bf00c2008a220c13f031231642208a450d6e2992220cc591082103622e878686230b0c15b910a82cf175c29e8616827f0abc0c4869b027e1eb45d986b717e2141432384670ae211a4564840d053e0e744f6413f8f66006c2b3813f115a110422185ab02ce1adc2f98be482cf17cc5d5413f8f66006c2b382ff08be0a7c64c867b05e618dc6878647091614cc33884770ae201a418889590a2a008c0f6856b05a6095c09f86b108d22f6209fcba11782024c33a82e5027e059a2b3c29f120a1bec2b347b38a0a1a763d98b6c8acf159c35b8a6e8d371ae434e84d9148a141434d84668d3b1acc35c869d00361fec3fe844105422eb23fec01b053e1ab435c8637091614cc55885a111d91fee14f8567120a1bee31b85328d3b1acc35c850516dd161e77e8baa8497161c1258243141d161e524824514090da652483d714850abe56c8369030a0aba1b4c3690d6e2b921b4c2af06d22bbc14f8c55081a1bec441440d8c6e343c3dc8647080a11bc1608587081a03c4335853d0d390da6157836915dd15be2b1856e86d30a7c31b8ce90c8e15c417986370d1e124457286b906d22c12299c45f0a650abe3fd8ad884230fec0848455093a0f5c25f86930f3a1e7c15791150f0a1cd410887ce8ff7265c3ec87fb0d0a1aa457847fb8c1e2bba3ecc18923391e1e32787570886158c2df88e90cd108a64da8033168506260c0822903122c82352cb610d522d7a30fc1e11d4232822e8c45d1171001622e8004845305f41144391822a47243524229872206240c089bb073a187c11485d08abf157c606461f8302187c3c387b58a622db210fc21f19a51e2606b8d3e8f0f18cc1ce406187ce01823a9c95d13b91d064ea86b313a51cc65d586b317590e460be839084230f0c10846c5915a12443da45cba2561e1a1c8c189072206046878647092215c400d800f1396188490c89cf13ae31541fd8675130e024c4e683d30e810e460c0890f03022dc2183c4f715ad06661838628831306240cc875302fa06640c48995073a18cc0cc81890e6106660be8198862f1ae4920419983120c5c1c886b90d6e172c1ce89ad136a0be40cc898304860e8c37845cb968a00cc4db4391862e0be40c485cb09221ae4422857f072226d22e5c31703121ae435b863316bd0c5e0c48317001e1ac44dc431785b60be40c486b10d6e26e45b18489111a2a4c3808243062d06260c485cb02fa0e7435889a70d8a1ae44d146c590721adc4d245cb83121e243ec85cb0d721b123ecc6330f111ed668788ac8f13141435886b7163d174605082f11df21a8c2a285d0864b090c8c74189864a1e240c487890c3f20e417986370d1a1a8c68688088927124c30f47898f121ed23dfc6b90d6e27e23dac6b90f671adc5ca478982fa1adc319839d138d18ce1f781010aba163430b4325864a18ca310c39d11310c960be83130d620c943108898864b0bcc61c839d064918ce18986330d621adc456877d02fa0e744fe477d85e216541f7910b249a185c0f985570bad18ce18986b1098618cc0be86b70d6227f412182f919aa) (ReplayFast.packedGroup 6 0x9343eb87b684d3029408a853300a20e742ef811b19a61c0c3c087411161045613481150d62029435b8b6310fe113c1fd80f90e061e0420d83310b710456152829f022a0fbc1fd844f0ac6021c2328ce9235a19bc69d8625067e18fc19885cb08610a9605288b1089e0fec2ed862b16dd045605288b3022a09a614f844f0ac6021c2329078822b02944588497089e0fec6bd80f90bb61bfc38187010c561e043cf8bc3083612fc33a87f0814b1b648f486d9022a125c239857f073a17ac4b9883901fe15fc1ba84230202162c2ae82a5123221d405289bf137a261404980ab01f2311a08ac6d9056602a434d81150d6e125c211915d04d2177c32582970f761c043a48633143e04d4508464b856602a42ef869b0d6e26944c882f9040109a61ce89df1af625244f341158db209a434186950bb2125c211883908e60dd42bf86bb073a272c07f864b0fde20444ba85eb130e045408080f9015613fc2ae86770cf2330c65b852f0d9109a636c826905671b742b3839d056509a636c80a904d21a6c3dd87030f021d064558b6e8d37062434d4269884612dc01089d50bd60fec1344115822a3be236cc6d9080a1bca389c44f097d16663ce879f222a1c0477e8598880b159c1f784048db31e4436c44fb8f3e1c0427d46fb87ea158c04384650ade14ac1c181a51b8a4722379c44f09ad1b661fa8563010e11942b783830f46404c227911a8d8f0a7c0ac469b944a1adc51646978d6e28f2346c64d19ad192e4e68033173519164a98b6c8c1b43fc4c345eb815206244b8422d845a183450e4593889e2eca202c087014216542b1856f01b2184403991c9084600142ef423585ea31542c982350bd6101430b8de51ace155c44a440988121d122bdc44f174d056667480870af60b2c0ac458d82fa223a0b3c3ef0b2a059c92642c585ca0b12030c58d00c114b62ef852c89d320bc023449d893a13a21e7c49d079d100632584008c4f137c411460f855e2b7a054c263015100161318004801f04740074033871a00ca1cec11d073906765478a9115161ab40ce8a928c1b08b449645d785de00246d186910b0a156c2e8457d893a15f22dcc0870af7158c2bd44d7810e0fd426b45b1810e0fd459a844f09ad15e62bc89408b4315d45ed45999af60aba26bc56308ca135a2b3c3ef0b8e121432483508abf1e0c57a4559940a292452085a1142d0bce2e38bd305e61454403424b849626822a8c5511af62a122a8c74b236a03e459844fba3ae2d92245cfb72132109c846446b9fa643dc21390e4886b137c2af4433848206847fc4419a26e27ac1bf440b91d62af21e1c44f15510e462278a62865f0f5c5d7430782921bd429087a50ce10bce2e3861282db05b41e1843282b30fd40ac42cd889e2e72061c30d0f71020e33e830d01860bc40508083059a2072041c2f103de0284046832f043a22dc041801885c7189c4f742b392fa1adc4ba425f93e21ac44e74233937a1d2c4c24223973220fc5c540bd853616f2028c263015201440dc919c81770e7435c89cb130e13ec4e6408d83ea02ec1c480990119020e05e80828183443c2e640a383360df2028c263015203040dc80510dba028c1dc800f0a65014606082630152014413182230151030613180a9061602fc0c080c10036088c36e839d0a660bcc31b868f0c8e11bc2c5817b01061062111c181017e006c185839d015a22641798647075a1a8c77c8c0102920e44290887522da2142060c26301520b8c05f830b0446190c0604223817e0b8c1f782b3086a0c2c245817b013e02fc18582e305660fbc21a840b091605ec23c846b209603f46a78233044621641a84233886a171411983070aba197412f43078c2e238c01384bd180a197c1d5409f88f611bc04f8306891721d48b6846b2095102e21a830b0816344c0058d4f08d60a3221ac6390c6202541a842b387de02fc64c82b306a2027c2e280d9004e1e22171c50503020c2c25b86c50f421a8c60084350292158405f83ad10ea45b4171830b1a36122c825453390de275c35b89fc88d706bc2908060874315cc1d044358c720524351441da02610721fec7d71941097e12f809481830fbc05f80d9013e0acc051830b0ac613dc21a80c107060e0439083af226e184411b91c905920aec23540c18ac6197c1fe8bfb04be30141d7847901820df221ac0bf09ee158c1f780d9013e0acc051830b081608dc3eb837d075e1352205c2c90576302c21a8cf70e42102a27bc63107f9030667e80c089af0e041c191370e4238fa245c3e90e420df423bc0d10f5d11ae6a7828e856702fc1858cef0222043c3e180d3056511a68b48950886b352c67f441d80960a3a20cc875027a06bc147440b91aa05ea1ffc30b02b607bc41e82f10de6001a1fec3e70ab2009c030881e807300e468941f783ee08f21f8cfcf085e437a1c8c2c912d50cd6164881880a302fc185815b03de0bc400380a114ea0142197c1ef05e221aa183c0d900860eca171c07707210ace0fa901c83e30ffc2cc40a98fb202a40f88259127222fa12cc9c50d5a27220f8c6850fb1041e27184df0ca502a600287d903120abc0f8862905ee096436c870d0fbe1c04160860f073a041c342829d05d60e34229849717f615c467b862505661aa40548aa085670c1c55182e50d0d09663078685041b28fc3548a3c83e3)) (q (ReplayFast.packedGroup 6 0x340be8021005228dc6bd86ff222a2ba477e8b7c80531d5c11f82c1056e1004014826b115d00860be80210d6e28f457788b5170500860be8a3115ca22d45b3400d815a0084006842301760c140c2862903020104356814b015226e451782ef08a60e74084831d2012045c24880f5021a3d5a0a5c041004202ec0c08185060a02b400686ad089e22f4177831d052609642638a3e8083008405d8181060a18a40c280ad001a010411480a90912052a020c00d017606040c28040817702b400680bb0d7219120b3c1d5175d02ee00680ad0c8a1ac45cb40ad82ce00841868629030a060405d80ad001a06c415c85a9073a26b44c181d5135d06c63598227145a08445a7416781761ae4010800d092e108c0b382b90b52245c27d84bf078615ec0ea82cc81770084056830d001a125c05d8181030a18a45a689b5045228ac22982b916be05b6174867302120fec07a8cd3244e1bfc88a8785064205b43e740bb815a008400681b100a202ec15c8228836302b4010830d001a08ac15c85a91656343c323863718020a7c2378307241102ee3448b38815b008400681b1015a02ec15c839d04ad02ee056800d036202ec3598497084645744e383b1170502ee0c08041947601044e240ad8362008400682b5015a0ae42d480ba815b1ae424b80ad09b61cc215ac1b10042003424b822b057216a41ce84e90eda1d4a115c00d0d3906c60c28021001a125c11586b903620ae42d4891709f61c4a134ca4303aa2812115c021001a125c0d882b9089e35ec3808b81126a2dda0a5c9b516c228ac1ec8a8e81531a9435986ad16c500860a580a9001a00841578189165626a4511845305fe042434983d71649089e4da86b3136d00860a582270042265c50a804188a60102010c2270042052c00684970456095c22986c10dce28ec1eb8a3484af125c4e2844f1af61c6c38086250f3e369c25f8491105108ae0a58227001a08ac35989c70d8228f2115c497147627145ca82ff02122492113c1810041052e0c28021892e052c05482270d721ab401089d7167a114c19786e6804308ac0a582270d72003412b80a9084612dc57282b509120e74010826912e90ad64dd82b5144a2ccc4338a84856b114c24b86e70d820da212bc22b0296089c054800d084612d4119cef90c9a1a8c35c80a9096e02ec8af8491004203fc159868b0cae19547cc85ef1f2d089e0a580a90456003411986b1044e188458e8899062e122417c891b12b1092e413897b04960d72113c257056a12241138aec856b0e744e24257892e062477c86a30c9a113c6bd82570e0218943cf84bf22be1a2c248839d09d108ce0068b6c8297052c00682330d621ae45f38b1d092e113c0be89051dfa13c43868bd90e021b146bd8316854b16b45474257889e1c6a0a5c2330d7208ac0068497084605f457682270296122412b8497089e0ad45c042578722294c515883708fd089e113850514762e0477e870d0e0235ec5954227892e108c12b82a506322d345618227178d0c6624b844f056b13c45bb42a5916a2e0212bc39114a620dc9198932846708cc3568257001a08ac57e817d120a2ebc150886711da12244ac4257846608ac006817d04ae113c134c49716ce0f5c2cc84be84af125c1b4844f097e1e7c38088870a0a052c2ac4233801a2be41158497084605f45248587222a1e7438687010466245c2c984be846714146bd8b388457003411587b50d722e52115c6b30d6e2db20d8c00d02fa02ae25b891f0156059e35c85308157200c5ca40a585da0fbc88580a10b2a18240f98c310c2e0c741158166801b02940c28051001a23d4052800d24060e740c08185092e06c40558269089e08ca055c9c9130a26f405589be84670e7424b82a5097d06c6901839d08e625cc20782330e19010608483dc801b010400680a5030a22fc106810908a60f74058cb2f0d522cb2020c1810149003612b83f5014a060418c81a5056a06c4006800b013a010405842b58bbe0e740528627063206f40c08185056a12f421542b5892e25cc20791150f3a0e3c25f4269935e0f4c4d642578f220fd40528627061206140c082b50a5a10c412b810908a6189c08a8649036e16ac1ee82af15061104592425788a6280c5118a150342090414c826f08c63fe412b8268886325cc207870d0e0210c2226c5630c3d04560138114886335ec4d4442b8ac6238a207c9bf1dfa265a15ac39d054a0ad41c7c5a313790ad624b8423097e11342b184d5114a220488c42a58f3e08ce380823284d3199433391650569045630986170b7e10aa052c115014a18dc2078050814b09a43588115014a0a941fa811b0c16113c24b839d13c226e44c990ff0e021e7c4ad84be854b0fd4052811502361bca134c269022a029421184b700420fd408d82a5092230e42c882d50d16189415981650e061e0438d8cc113550ace07a8820854b108c25b8021092e0e744e589d713562084306867507f60a92134c11504d212442c8868b0c4a1224211844f07f6176c2d842a58dfe1c0c38087370f021e7c1c784be84d30454052842307ea158c043811b1a760cc42a887030f02113c1fd85dd0b6108d60d091df09ad02ae33a80aa82370ee411a4115814a0454299839d00a2177c261811b07de114c21180f507f6334c381878108360cc4134829b04da01f4296856306fa) (q (ReplayFast.packedGroup 6 0x1be24681c280a3001456740418c0a1e9a019c005172100a635a86ab14e1007e002801e804315d42b98aa4803f068454e401b814209f2007c0a103de0bb410e8589042e22dc041830901e21a844658d6f08de11ec00583b3019e344a006c02707ce0eda004c0cb01650016014800f00420014019801f0036002402885d701510026002800f003e006c01980290042003414e80a90d0619ec1778009091212446d58e9f0d221944347810d0cc602ac63285490a9e0c140c084471dc20b4c11883a901ae03440ce804100de2cac3568455137101be195806e80832d443568b4c8067003c0028033003e006c2eb8033000a0bbc007801f0036124434786650cc6002432882630912368c0d68029004202ac2a78447020a010412c40ab801e006c1d584bd07d2238a019c029004200ca020c45507b900ce45e81948053001400781850036480c0108051016200140c28051001e006c29685df240600840148aa10d522a8a014c0290f761c0c37e87050e4a1bfc88a80f305320b840028185001e006c90183ef00420684137800105620aac25d84bd027601f40c0820d02ea029c06c808f0c7500a60078005030a006c9018021117d003e0108005001a00a40cf82ef003e01440208033001e124407a868f0f76189438187390912134c16f81a1053209ca020cb550d5a2d62019c9f10d5a27b2014c021000a00340c280292406003c4ed83f509aa046c2b8898d0fa626fa014c00d02160086002800d0a4a008400f802900660bbc0c082b90a0a040c2448691092a15c40208b5515160abc513886716910106020899f16262c2422a83b080832a6c12081ed05c2068410387270daa1eec4e04033801a001429288fb0053001401083090a4a003431383ef0302159c31481150bbe19240db85ab15d22a6c0f68241146e08bc5be4021803e0014292800d0159007e0c2800580821ae4358801f172e010435c80290042007c00692150886024400285ab00660abc5158b4d0be62d0c24482a4806700840148091242a010435c801f00661224055824b1af61bfc3e68b80815700840148033088608fc15b80b70a7a151c327845f10923252019c0210052010435c801f242a0244413801b08be00cc082857d1475010600f8645008200a40069215000a2c82020c041003e1912020c263005248540488041056647ac37f911514622b9477e8b66808300a4010845f0066041411f82f7012215f45184033847e0b0420082b70c9e110c2da88550c6a1a3a014c021003e00343d6802900661ae45aa80050c8e1414061857108ce0f3456440338052003400f87ad00422cd400286470a0a030c2b8846712062aa2014c00d003e098c09b800d003e1eb40108bb300520ae42448af5174e2aa42d98245006608cc2cf8a4480670ae457a8bb3048a2e9c2d9859f02fa2912014c01f001a2ecc3d6802108ce00a457a85a9174e07545544029901a12d440a4021896e007c00680210f4202aa010c4d90d721adc5f8401f803e00cc27280bb0082008400f803309ca0ee401486b1001a2d645e88acd0c8e15c448a4041803e00cc2728041017702ec00d40418042007c01984e5077200a4358800d17a22b34126889d03420ab416240338052007c00686b70d62088a014c01f001a00cc02084e5005202ec4128b348067007c006804109ca00a400f8041006602ee22f83f50ac606fa019c01f008200840068bb7243213945ce83b91552024c33a90ff0e0a1c243b48ba70e7610243614029803600ca00fc021001a001401480bb0036177c00f86b10d6e04641578a81163e269c16382970c4a09c41558322823300840068005005202ec00d85df003e1ac448e8119031226e45178b510f8e334a08cc01f05f21ac405d8021048e0d744e4401f95ca02ec08c8021001a0014014801b0bbe2dc45188a95003e2d9a08cc021001a001401480bb0036177c0c48911058e03fc85782a313762a54079846c8177046405d802111ea242208cc0bb0d6200840068005165e008405d86b115e2008405d817d0d62046450982470a01046601080bb220a080205dc04111ea0084006800502fa02ec1578b3d144a2a14599801f8482007a05dc00d000a00a405d845f0a5a2b9454a83ef0342000425e843281770084006800502fa02ec1578b3d144a2cc408c8b3281772b9454a84b916c9010601089108053003400280210052010461c85df058e0b5431280bb04be03d409a86b10a722c5c5ac891b159904d659a85e1155102ee006800500820fbc010852d0bbe02ec358858d162e2d641008acc8177003459a8235155101060068021000a003c12f80410d6216345ac8bd1113a1bec5664041804200345db8af5173a01043b78a4480830034010800f02fa097a014c449083d00863c8800d004201042bf8029015b0e744e04033939e00cc5ce4041801a00140208b210d6e2cb2020c021001a0014020801b0122110c2ef85ab015a1adc34b8aa115de090c2cf8b82815b28c45b38a9508822b92020c021001a0014171803300821adc14b8b15179e177c5658135057a1d22020c033173a1eec37f91150abe18cc5224021801a001401082af031201041ba857f00522a2c59f8b490412289a020c00d000a0084157869b00820bfc22185ab16421adc5a780af1dfa17cc3888b450e5210141928a9080832cd435b8b568043) (ReplayFast.packedGroup 6 0x56e05f8183030205f400183ad05c2005406c807d02b61aac106824503ee06220adc07d008a089c104824b052e062200ac0bf00060eb40be8181030600540ad417982f21c0a0adc04502b6033c0228033011e144c3558703048a088c0bcc7811155056e10482330d56083200ac0d1061602fc001817b08f20eb40c183db016e0ffc05b809f002a02ea04fc23d0c2a0b2415d85570aba052c3188c050cba11a200ac08f008a171426a857110ca3234312809f180a02540138329002a47241be409f90ca314443d83af06fa1f5c650865f07050066046809f0031000e0c183db016e158c0be8875027a06040c18045017e0c2c1638d1b000607bc07c82a303563dc47af81dd1f05013603b91c880070c2c05f817d066a000c15d8d1a800702fc1858d1b059e056c18582d303ea05e41ed80b707fe05f405f8875063e013424984d500060a3a18fc3f5063e03643d784f7051d0c7e2b183f5129e13541d782150fee229215ad13b01fd0ab637882ad063d08ae2ca834884431c5437f421388e245aa105c4ab0e31044e34180bb0442044c02241f785360a6411440f981ea03e4115414584162292089c11308c2158c0a2858b0b2207dc317819b119d07de089846103ee032c2b18417091e1a3c33482b70576151437b8237118507de0a28563022611841ec8381070647240059134828b158c30b811387ee011203ad1e10089019e7758fbf1f8a0ad47e0400780ea001c8b0404d871615b40fb4007809a001c4f58d36809b001c4f581450dee406c0268889095612cc03380e9853a0632033c04509be13ac439404d828a01d40748113000e406c26f88a3226e27ac4548213009a023419e40078fae27ac1c089eb00ea05140338c751146045c0e0815d01d2001c0c1837907b6011405b879b0c220b3c066817907490aa63bf870119a603d422883fb05520e4c39a43e180e6472218bc317045d0b8617082db0451007e00f80aa822b300408a41f983f22dca1efc48f00890f761cb87db206209ca180c0f316550be617c83011f42049c7134301825204c470942f99f4e402c0928e2c833f0be40d38301033d0be617e82f9032d0f6e1ed8181019d0f6e35a80ba87b312ac22d850a87af0a6c27743d38d5e29ca1e6c6a717490f0e7e08e57024e42ea1dccbe50d562f9a0f1c4610701075e2cd83b88393075c6ff8f1103923c020ebc1d71bfa072c6fd41d783c6075a1dcc33923210ec61df8ff706590eae00090c11dbe38f2037c3ed00dd0e8e1d1919313550ea621284271fb10af60148a6e846b0af40d382ff04690e762628046817b114405e4391891e1f721c7c46107ca142a1bac303243504e62548303027205ca1b4c4df1a3d04fe1b4813f026204bc70143699c2e3f0c0968f5081834554060435d88160d742bb85a086bb112c5ec4351821228ea1a4c3eb0c2d0cbe043856f0ac60ff20fdc2930316060466d82bb03da0cbc05381fb016202bc135432f831607b40c0832f042202c429287bb094e0b7c24186fe865f0a4c66d82eb031602aa196c3bf05490ca628c851f0c2d0c967f481cf1c5d0c8e19185c306a10976324825c86470fbc08a425d8c62300412e866b056e11a2190c4e302290c66050859507de0ed2073c4a302121432002c00501cd0b6600282d8808b00140224047800a011a18bc00507f10c1e002832885df001419642e3800a0d2216fc005180d0b760028b52859b00146d942c7800a3182162c00519b10af60028ab28573001453c42b5800a1f82159c00507bd0ac60028b86855f001453e42a7800a286a152c00507b509f6002845684e700141f14271800a0f82136c0050d7909ae0028aea84bf00145c94259800a298212bc0051761092e0028bec848b00145f74243800a28a211ac005148d08ce00289d0846300145dd422f800a2e7a115c005136508a60028b36844f00145ad4223800a2d72108c0051385083600289f6841300144fa4207800a2a72100c005141907b60028b7e838700145d441bf800a2c0a0dbc005162106c60028b0a834f001457b419f800a2ef20cec00514d9065e0028b18832b3dbc7d7812320d90626228826c82eb07bc6ee91208297025427e823c82771454383413794961a9c524411b976a1a9c5d941198cfe1a04011410d96e22db43538b6e82070b6c2e440f18306040c2b080f10ac6062c0868aef15ca1ad4576410d800a1cac2b18103030e011c0c58553021a046408d8efd054244543a38b9516da04d616e82470536365a08dcb8317021ad45b3411982322f1c5cd86b51791046677e870d0e022ddc1248ce7054e334a086ca3d0232043452086b514a5046652186b514b5043651d82490ae60f542d98603238e1f12081c461098103c607881028217123c0cb4103861a39da078c7c92415030e061817d000a2bdc5238b37116a2ea2067c00516d5030e0028187008a020c0be80c314d600140228b5b04a61402061c6b50107061c04180bb800a01145c84083830e020c05bc005171d020e0c3808301570014594408382fa02ac04140a9800a02a2056c0051ad502ae0c380ab000a480405b8a6117ba2b1c61a80ac816f00141fd80b1079e35ec5bf8709124d02c60028a388157061c05540ad9af61f1c58840ab800a2dd42b385df000a35ac51c80a995d62dfc0d38a9c810700140c38045006600140c386ab1725))))) (q (q (q (ReplayFast.packedGroup 6 0x5367f9814101ae000406580d11dee3a741cb823104663fd41b1814c8467017c1df8221068508c606b80010d9e0f747fa83631ff50506211800880b3031c7fc823300b2109c7cf8e2b1fba074c0a08ff082c3084c1b9405984623fcc02c811d018e3fe411e836704fa0584000423d818e3fe47fd852f04fa47941a341618f1645d41a3834302c20efc77b4233823a031c1168ff8846304740638ff9045a031c19f807d06620dfc7fc865508224002116c3072005031e063822987e60fd4007421d843a0d120a6c5fb1ff5031e0638ff506c20534113d1370f6d031e113814d067e0df40048227029a0cfc1be84231fe600047fd80c71dee017c8a0875c818f108c0a68ffb0a5e031c74e87db22821d3403291751fba0d043cc83bd1ffd089e0a68ffb06da389411381eb1fe1089e232836d1c4a0d4c7fa8059029a3fec29780010cbe11743329003044e400428185fb0aaa1eac8ba8347085e3e7c3ca87b6844f000477b82ef01b217c44908ffc829b05341bb8e24829b05341b88000844345f4152414d88c2053210ec75b0eee09c20a6c00f06be3fd41b5814d1fe5058629a853b1ffe1e647ee414d8bb205340b08ffd0a6a0a120b0c5d9029a3ff43028fff077a09c48be87d0820f041c33540f785ce068414c80f70c561b5c4554107820e254208dc21d02361abc0b0421d97ea1d8c5db41c3872e0e6c73641a98e42463410a873c812f025c314829d058230a426a85830ac60fd40ccc6710cde06a430a4097830a0bb431482c32216062c05d829d05820bdc46c81990372135429580970ae2011c2d580e5051619ac076863f02aa0b7c37686ff222a1f9c0e186991a86128412c40e58c4a0ba434387e30daa1bba04bc6610cb6155c1458d4b012e0394602420d88c213120e1c245033a065c815820c814b0fec05281c284331aac1eb820c835318740d442099d963b4c2138e98840b0bc410e41f1a122418c0e290208357416c84381c5203105e60d58178803f456c00f40838626020a052c4a703e1006e00d80a484030f9c21a414d80620b8a004c0d700110146028814c8277181409d41f7872201120f6c18307b505ae8fc804482a30c34168400b801605420b0c76317e1050e3768bf0815b2e24043c0870c9e03c40a1816b0a4a061c1514087a42a02ec05681ed001e117c0b5864f0bbe158c221823f0cd20adc16180871ace163c303816083db07b404880b083db09ac056820102d6003c2ef804703da3bf488a8747026902b60b5852503ee117c63280ad040207d410282af0c1e0684231845f0c9e003c2b180870cd21cfc3db4205840207dc22f8c650c9e003c2b1866f0cd2021c39f90fa8403149406741f782d61494151800f02d61d5c0de844c82d710340b540a9815202c20fac24d048e0aba0b5c16b001d00ae01583c282d7193c22d816b01e2213a0b5c45b09621314327852508b648543c3823f0586024424c91f903ee03c4334866f0c7207d4383911302d643720fbc23f056e0b0490a84b103ee0a3c1438663053e2214077889683ef116c32781f501e219ba0fac28101e219a20b5c64f0f0e05ac0788669047e0bdc8fc829f052612c40fa83f30996082c24681052332011c8e2838300fa13bc12981f7172907d629281f502d60a7c292818d02d60a7c258839d0c9e149414f80f10cd247e45b7829307e61cac1058105233247141c1807d03ef03d464141f588b6033a007c00f016d01ee03d8427084a3ef20d5c3a91faa10bc881417b9f6a01ec214909682f33f34873842921d905d6118822f0386095c33982210a25056e21d843d074904fe09f815a80f3153c03c84f8827f014409f40df8002395c0ed9076817f037c1f98044804b009446f4033806602fa0adc13f029b1a7c09181271c1504964628131024a3ee2015c02b0262235a07dc8bb01f6048c0968e1a829708b4084814c824339747c2812d218504461ef82f50d1d043e0c5804481f73e447aa81271c19037e02291f9030e037c079c18b054503be07a804681bf0114244810b0ab6037c2a5820481bf1184469403381be00cc83b40df8bfe179c85f40d581aa17f42fd907681ab42f4300907a817f42f42f490c4813f03bc43b84e080a3048409481251c1d00e62fc839516ed00ce2f2907e805739a40948e1a803f1f5c8db8236801f02ec35a80cf008a00cc0288685001e0614108400f815617640c28525061219f41ed8045013e1fd416f8117007244dc8b08c7500e2005c00580fb003e0bb40f7800f2296232c06a802b1b1a08646b7837c805700ac1308706803f3df400f80f31e9500e62ec81850a4a0f6c04f811705be011401c80bf05b2080412780f31f3e40f47a740bf85320f3c05f403986ca003c0648038817f1eec49286ff055644541378171064e007a04fc1850a4a0f6c16f826b03da02c425382ff1249014612f80450d4e00ca01cc1ef060a0bb48988175118e2afa00ac0df0435000e00180bf061633bc087811103060f6c05b83f508ba158c00a803d007100561fa80d9010a00e2001c18307b602dc1fa830b017e000c0bd8479075a05f40c0818307b602dc022801501b2056c1ff809f0b8a033c0a5817903560a4c05d82cd00a21aac12684ef041906ae605864282f303647cd8f490c2d052e31c86310295056e0c1817d030201140ad8b6f04ae08cc11481790f75) (ReplayFast.packedGroup 6 0x3a0c1d22d001d05f6917800e828f1ba40074141a30a003a09bd13f001d04c6255800e824b11640074107830e003a080c4ad001d03e6257800e81ef0f9400740f38996003a072c48d001d01a606781ac80ab015403440cf801e062c2ec80f30935030633482a3050609e407540bb88c2003a058c18b001d02ae007848d0a7a0302052c437001d025e0c1800e80af015c1d1406d80da4722014c029026d024611c83e1046d020e0658ca0803704947d8400f8036003a020c0830062010442b40838fd2079437c4041838e077c71b401b8082006c041829f065d006e00d808701ed0106067801b87ea0294295818501f2024400d821101760b7c020829d04d60b1404b82b10122128405889250155025e048819d044612744924041830a006c1088041012e0bac31482c10ac60fd430b81070ae20392020c0f923da0fd408082ed063a0b0c020817d0c2d040607c91ed0282187a022cf5f1ec604c4702401b89aa15a4302804500360a740c0404589aa15a40228101012e0a7431485a7019a1484144410189aa051c8ff810082fb07846c98ca0828f13540aa860511de02ec17484d5030a011c2b886250d0e1f8c36a817c828340e4080401b8a5a006c080c0f9040e02ac0a0826a81f313541fa810101ee06e40c280f9017615c437687090fca051c055418188ba44342e840e581ca02ea0bec7bb0155047671881cf1fd503de08e80ba819f02440c640b784ca19a2048c17d0302033c04880bb000603da048c3db012202da051c0a30c29065e110834483233edc2fd8fba82eb147c4704159a026086c28f870682a30fec2288190829f2e8c3578bda826b0f94246836f06ee132c068847b227d0456440819881ef067c3558197048e0862074c45101ea0fec250830304aa486c368870f0e1a1904380877f0266106c154850f006e0cdc365862c81530c0c07340a589aa03a407b80a5015209741918158815303dc34282c7020202a2074c0f701220a7c074410182a215ac17940a98122029405480ce81ef0244080818d022a0a4c080808703a603fc07c80a50176024416f81171e9e03dc2e3848509e619747a581dd1eb103de16f80f901ee090c16e860f079e0bfc3f640f7856203dc1034115820203fc07c808701220b7c08b81fb1ea1040604380838bb2020c0c280ce81870a447d440a58122021c05d8673186a045406182110202053c11a82df01620f3c0b991150e8e04d4052414f829e069a052c257014a08ba0a7c1b7054e06fc28481b08203030c1088c350122021c08b82df01760c24314862703f603fc07a81bd1e9e320c0e78f4c8187021c0c28c35018604543634091808a0604048810111e2053c18b8174829f23c40c0800302fa053c15c82c703ea13ba0bdc41d067901ee03d817a80af0a6c02b411d823a033a11fc4610ce108f65d580af149108c630a83e106f9059e35a86a71562059c5d2422d85ae1722113c46106f500a601483d3057904de09b8a4c83d70ee45d541e78ece298a0f1c4ab226e22241b9402196de008455685750af22dda0e6c1cd03ce3c4208ac3110229074e0c58210835b06840d680f308f906b60c580b6834327240a7c2110e56011a08ac31910761a341f781151add040618783db016e040434683ef06410506120814081e701140b580f3021e011c6d1816b091206b4089814f03a61cac0d041d396560a544c741a1808e368c0b58489035a094c01886af132606844dc414f93a6261c4d5824f028105362c291e082830684018411d8d56097a063c535077a17b410e4015802a0ed203fc46b07e210a42128fca80e301c403f8429085e3cca03fc5bb1ddd01de07881e280e33cdc7a284271de5016670b86671c39015e8c98b2080ab02fc46340538a2a48e2018c0d71c4a015c7f8803103d63fea018c0d71c4a014c7cf8055018e3fe4093805920061c7c1838ff504fa0d543c78ff30dc200c403f40598a7e031c7fc80d71c4a014c7cf81270ac619548008411001e3fcc078836706aa00041098ff506e6016421389ed0bd217d47ff91551ff9015e06b80571fea089c02b8ff5018e3fe41aa807080af035c71280531f3e01540638ff9024e109c183827d20061e2c8ba83470a5e19747fd405381ae38940638ff900ae035c71280531fea0164063811d06f60fa40234071a3063fca029c0d71c4a031c7fc805300af04c47f8811d1fe605048c18ffa80a7031c7fc80d71c4a04747f981411ff60d6c03b803100a6053403f405381ae38940298ef702823fec2a0805700e23f720a6c6df0f1a09f4211820e823b05047fd80d71c4a0d547fa811d1fba074c7f8877b01ae389402c80c71ff20534183411d82823fec1aa8ff501ae38940638ff9023a38ac116414181ae38940638ff90aa605043db8e2b023a400c89b83071fe9047606b8e25018e3fe408e814d825a08f20a0c0d7018e154c20c87b681af05341ab8ff506de3fec297804301ae00040638ff902823d74118875b0eee105480091c5071a17ec1394141829e050408e80fe829f08fc0a683571fea0dbc7fd852f01ae00040638ff90506400428182451f3e053c3af87b10bf61552122c141023a03840a6423f828204740a680c71ff23fc4094812f1f3e08f60708f5c828305341ab8ff506de3fec2978141018e3fe413e878b22ea08c60a080d700020d041df80cb1ded)) (q (ReplayFast.packedGroup 6 0x75c32e83631cb9027e17d809f019a1abc12982ad15ad03361108bfc813f1ad4355913d15a901ce0788563016201cc2b180f10162025c01482fb222246bc6a18173094e08645f34073812e00a40398b6e809302ec2b180f10162025c0148107008e007c37a829b16de0124097812900e71bb437f91151a86059c5e04049a14a07640f290351f3639d200fc56301e2174c05d853d0216158c08a8073067e04ec05880f1045216ac00181ef020e011c024865d0372033407f8d8d056e0b5400f8131088a089c0828237014e00a407a809f02ca1bfc88a817702e2129c5d7409f85f605bc04f870d16561c048f540cd8176012432e853d0216158c08a807302be07bc001833f027602c407885ab2226081442e8fdb011e0bdc08382290052027c0f584a7017205cc3868701232a2db205cc105036e065a04ec385094e02741e4409f820e011c1148219029e0e141ea84a701f60f24082809d89da1dc2024c107008e07bc05d853d0216158c08a807306aa04ec05880f104520124047809d01920114178887d046e0b0404f813d005602e410c83d5029d02e65b687f31729027e0838047045223241458625013e02e43008b77072a04846468146808b1cbc07f88c901ea01140ed81d91c1501260f7853d021602ec2b180f10ac2086c0668f050092449c09f863d087e19b208ac53d021604ec2b180f1010a034429e821b04ba0afc0f985ce8227402c8088425200d01660cb80b10ac603c405d811b00f61e5c0ed8e211c32109402c40cd8452036410d820507c235bc0fd4073817608a40fd8863013a056201fc23101b100261fa8009032600fc04385630176135457f87cb11490066198815080130fd400c810703a6011c0048563022602ec05884d5012e14ac44085ab03020a4c066851d034a062c31f811516de01cc5b8411591220454551913d16f5045635581150d32139c2528a5c819b14ac26a81d3022603348c44115a3b21faa00cc3f50176158c08981070032025c3698331022a04cc4e48151171904561fa80bb0a5616ac04b80b10226041c5b78b7100e626ea00cc097031618940048019022a044c08381338d56271c51e80e9171500660c586250012006408ac113016213545b785711919006608389c903161894004811309aa15c400c870d191a29cc076d1c317e9006638081328013002404b8018819b02ec1fa817f0ac6220429584d5016206e40838155031602942a3890a803302ec1fa81070ac606f4023852b0b5602c4089801900e62dc451f8891019a039c5c640cd820e158c0de804709aa02ec1fa8155036e2e1407a8105094e489a039c6ab14620c0c25484f5222a1f9c12a817309ce09645b4401981762dbc51e8b9911220b6c00c86ff19a5006625491150fce09540b984e704b22e2a004c3f50ac6044c00480970162135400c888103020a4c03980ed019a2dbc2e08aa081db024c55140cd81261aac54a407396ca2dec3558b788033044c26a852b019a21ec8c486530a3a062a004c0bb03a601cc04781df08f604dc1ab810701f2045c1fa820100fa158c08980b10196020429581150e420a4c0048019047e068200cc01903fa393c0c4822f16d1006607c825f00f646842a2801909a203b41308b6f0db6320a130c2db0311097e5b48b8d0d562e2a039c08f0ac602ec1fa838101b214ac12f807303a6472212fc0bb0ac60fd41c0838302261354295832910f6066a12ec21b1e0a1cba0f9c1f304090966082863f036d067605d819c84af43c487084271fa104461a88b8880eb044437a8074832f092c08d4147862a2dba08fc11f0bf617d40a3411f832e047a125c49b021200a2122cf930bfa3dd2121cbfd01d229ba0e7c131024a03ca0e1c0bf16dd065e11485ef0bee426a0a3c6012155047e114909d0bfa43e208ec0f51f09019608f814700ca10b41b58e5f1cda38c47288601026a070c6fc80c91c02017c1df821d0a6e197c1dd406580ca047c73a8e51020e011c0918e1f13d60472032c11f1c62090c08f81cf071a39b40a389eb1c8614ec0328197077e3804064822a84870e347188e51048639b20e7c38d023e39447368e1f039e048c73a824386d6397c3008134839f041c0e7411f820e047c0e7c56300d1047e05d812d023e3f5c85289eb039e41ba0a3ce67017643a40968147020e011a0a3ce6706f6051c1d380a1212606a40ed9022828f041c023814700d108fe19989ba847b0f041e390df217204a47e54179845205e403f85ff00f508e6589825315e908d609881be845f1b3456541479862051a115c0e5186203ca113c9eb0cba06da0e4d0fb047a0722111caf9049a29fa110c2fd0d5644f4569421984321ad43578be884332dbc3538bae842743c484c81d120c9084607283b308f603ca106c14f16ed082e3d88554829f053c35a83cc826b09cc818803a823b04740ed81c51c85003e09a800e83c7078c0074207847e003a0fdc227001d07d6106800e82c3058400741a98352003a0efc831001d01de03b800e83af0dcc007414d829a003a03cc079001d074e445800e838f1cf400741bf898a003a0dec22b001d06e6109800e836f082c00741b187b2003a0d3c38f001d067e0eb800e81e303c4007419d8a16003a085c10b001d01be037800e8327064c00741998e56003a0c6d029001d062e396800e830f1ef40074185882e) (ReplayFast.packedGroup 6 0x2404380b100d20a6c086400d86363302001c02d000602ec00680f706f60e0428c855b002a1c844268009020e01a404b8199067602c407281cf005e00cc0b58197023600f400d8e2b22da02e40f281d91c520044716401b8036076417c403d81ca03dc0e7800901620664019816b023602ec04b8107032e0034001838106f61464426855b002a1c84016802f00d20cec06f803d027a11447e1403d82d6046c1c080b9051a18043128655153e090c08981ff03fa3232019c00d020e000c0588009017603dc1c0837b0a32066404b884d0ab60054390802d01ca073c017806906760112017c2930cc619744f5814d00b100b600180bb001a03dc1bd83810a32156c00a8721109a00240838069033202c407280411c7e198c0a681cf08a2046a00ac0a10029001608081be8007025c00481070006005c0348005016200b4129824f04922bcc11c8a1714ee114424f80bf02da2dba016c229001e00140398229000602ec072818701e500160838017022e003400180170176041c114800f06f206b4002802f005a122c1c682730ee645d422890a3211e032c3a18f1a805b0e345ef8a63162603d477e802d0e1a1c8438080bf028500be0da8c7f00f62f7c5318b1301ea3bf417f80af0e1a1c44380872918960592002c0cb0006005c08380bb001a08a400781ad005e045c002402f97be298c58980f51dfa091c3868bb30e02043c0a14005810201f401781bb0332174c2289071000a00cc5868293047900ce2e99071000a287458e814b027100be0388c7f039a0664058802f153e0904111402f817e090c17481110789009684f90ad212a0bbc78f4017817608d2001c009011a000c0588025001a041c00b822901960db40b4802f047631d401e854d0066100c0f1403380d2045c01981110086019c7d8404385362db2019c17900660a6c5b4403d8196041c00b8025016200bc11d8c7506da034402182290dee0a8c02682b7058600f443b8668807b05ac10b803c809b05ac11d8c7506da452c01ec369045500be012836d045206e4072800d004a02341b6833902d2041c040802f029200f400181170382441c058801700a601346b74053820e045c06081e0809b096c42780ea807b04c4201922510260292016c0cb01ae238c46e823303e2072c82240278db62da2012c229001a005c05d8378803b009c0d5401784520dbc02980170196133c11d4017812a05240554011884a38d2006c107009a0ce401e800d002e004400e8023070e0d4c07b833902320cec03c80e5076e15c4016835722361edc06c8069052246dc098815b10e2030c07e8123024e381200ec04d007a003400b83570022153c07b83ab071a007434180250b3a1edc06982730ef21e4c1368061849a2a7a012c0f71862069a00ec04d06a600f407b822b001a0da401e8017009a0d5c2a7834f0676152c2a383530022018400e802505e202da030c0f700ca036406281ef10d244a2026c03d026e11ec0fa403f860206b2013c1cb2085005e1aa8137070e2132006c03d01ee00341aa835f0421003601e8027067200341a5854f002d00360728023070e003200bc02706ae004421c8339007a03dc01f8c31002e151c308403f804e0ce407b84c8804f00f407b8723004e0d2c01f813708f60d840df403d81a200f403780f7009a0e0c1d78616809b00f403780f706a601840518616807b02ec00880a100de02c406880f701ca0e0c01e8339074e041c04b809900d201ac3eb87b701a603240e482230476013408880c280df02c41af83550a82004407b80e500de008c88785850b02045403cc079037d04560cc835f06c603dc0728e3f039e046c041c10708a201a2037c35f06aa03dc28a818280d704c469b834d023201aa008c06f0e4202840378721067203dc00a834b069e004200ac0e50046214c924401180de020c00a8353228e0044334406f8106005407b806f09be0d2c2438115042a04dc240838901760e0c0a981691b26025c12d811701d5045607b811480df03dc03780830046148408ac72301760452037c0e500dd020e07b80e50a820d5428d802300df0e1c8878215038d005607b812f0106005442f806f08f606fa099c3dd20e9020e39084770705005607b80a1002a067c429819b0a9e020c11d412f86c204941fe406f81ee06a41ab806e81a70eac3db82910bfe0c92017c15d01a600ba08ac0d1070503360838047022a03345ce8375174904560048b77020e08a408a40cd80122ddc0838047025e033409086af04a202fc55e412f80121fe45bb41299aa618042fe8e6a824302c408ec107045200245bb820d010e0456078804703da07e408b810b832218042fe8fd081f319bc3268144819b0a5c11640b98406001c464401781ca04648a28023002e0e1c203409f89d6451203ad081084e3eca039c0730bd217ec8564073a136178c84f406581f206fa024c2290bee18040328f9480432ebc5588bc103aa2e9200fc5630162007c37a8107008e00841ef816b00ea0ad478b866300ae047411480490bee491a024c301153e3d7c0ff8f708043041c023801f0162158c078820d00920d7401086ab0d5e0a6c0664049817603c42b180b1041a08a404b8029020e011c00f86f50092027c5b780732186197405c80f5102d01ce05d80f10ac608a405880970372041c02380f500e604140cb80b9024e))) (q (q (ReplayFast.packedGroup 6 0x48c7ba400780060d5c1b18229010a041c8b68007001e420c84c84131ee9003e114821303a2014c82b40038452032c04b8085010206e4083800d001e0de400180131e323cec79181dd0049004e0018229001e0de40658097010a02040dc8107001a004c85e802d004b00042938d6f0282073c2d28024805b003c00182290026041c00690bd005a001c46d402d801e000c11480d100263b54083800d217a438484d8379010a095c01686690dee236a016c1fd006a017c291865921fa14dc1a387590dca1f540454013800608a400783790196021404081b9020e003400990bb213207740e8800120ca149c43c8d6f0e42459c13a800701d609ec04d817a8027000c114800f06f2032c04280810372041c0068013211a42e40e8905f000e07740128000802708a40078379010a017c29780130846073c1a381410f961d7c27f811f0415004e0018229001e0de406581b90026007c0168085010208a401288e2805b025c032401f820e0034114907703a24142009c00f0452004c0038e2b0cdd004e02f801f0112000c114800f019602040588107001a004c83b8067084e01141e381c1217d004e29780030452003c1bc80cb010a02040dc81070dee01fc1a387610ebe1ec401280b3031e00d40ee850700263edc2aa80db01ba03f4122402590f235bc3908275202603ac04d401f800608a404080d10162041c0068ec11d963adc0e88eab0dee001c0db8209008a0f1c0e08ed68007003c06580d10006007c7668ed9004a3a1200fc22901a2032c0078003003e0de404b80b1020e00340168e7f1d0e01340b09013000e39e40e58e7a809b3a0c73e8107008e020402d83bd1d1207040e88e7a805b041c11480d10196003c001801f008e0de4006802d1d9e3ad475f81d11d521bdc0038e9702463a541658668805b041c042822901a2032c0078003003e011c04b80b1001a017c1df80251d763b0c300805b043a058429d80f522da001c74740258bf60bba00fc22901620e3400b81bf020230c401682730ee645d400f804d1cfa3aec1778eb4803f3b3476c87431d09000e114800f06f2032c0688097016201f400f838d002e06fc0808c31005a0094001804d0012041c0348057077e0cac30c915503a21524830404d8012020c5d9811b049a02fc5644003804a08a4065800f003e0e340df810101a230c40168017012e02c400482290102041c0348057000613ac89380550099015e5f38bdf1756296c35580e880ab0ef47a381d122c211d2026cf3503a245847854025803e0e3411480cb001e06fc08080d1186200b400b80970162041c0068003001201a4893804d00d63244012404d820e08a4034912700d60f04012402d845217642fd860100e6424478e91550a5200b200fc00f0196007c02685fb0c0242441df8f1c809b015405f8009009a2dda02ac229001e0de4004812101a201348098175043501360498a9e807709342e4401f8452003c1bc80d10012007c0e783df202605d4090811f0436024c561401f845200240838047001e0de419880b1003e180402281511755007e0048107008e08a404b80b1001a01ac08f80730a3e15a402a8707030a1732007c22901960214058800f00ae01640268397023a0f7c28b80bf003e073c0d780b3026a00ec2f486010ea2425478f87770659013602b8107001e011c11480cb01a2025c04280b1001a01c40378161009a45b407a8e9280e301c474183bd003e3a22038c3bf0782007c768406f820e011c006805b00d617a400f8ebc80d700245d58a5b02062f7a02dc0090c0201145d58a5b23c6470a02cc057001e0dbc06580d100b601ac02c8ec51d023acc02f80c7003e3b22035c107001a42c4790907500be031c00f90b680b742148658f2b00be031c00f90d680b3013402b800f06de08a40658085020e01647ed916d016603f406d90090506016c0fb8f271e2a3bb409080630732031c797813b1e61016e02d8263050601aa02dc05f00b63f1a035c089006a063c35f80130ec201ac8408075205901ae3b98717006a18040fe827103460efc28890cc80b301340838047012e02c4032805901ea3dcc7a98f89084e0efc02240599dc6048c7764057820e003c023836f0452025c0068057219e4324859804d00b23e2c09181171f9101661b78229020e420c0658f29219e003c04280b122da3f242138045078e007c86a4057820e003c02382290196015c02c80f51dc90166083800d0452032c02b8f231e72104480482831e7d015e0428059020e003c0238229012e003402b90df217201947e581231f1a1044804828321c50196083811680b308a4083800d02c2013409e80652175015e114800f020e0214058800d00ae42ec02c916d00cb104c7bf4059845241dc7e08427008a0f1c00f90be80af08a404b80b1020e045c151800902d603c432e807f0235014e2098f6a808b00240228bde809b08a40dc865d014901161298ba680870f74008807280831bdc0db87d6807b151c8a2808702ad00ce0838069008e006c30a402f813e000a016c05f0761006e00b838300da0de2008c5ff07b900360048011003601a401680b10236025c0cb8293016202ec04b802905362dbc01782e90c7e19b4312800c805f128c5b782e9043d00b611480bb0526066407880f9040d006e058816b00ad004611481b1002100561e88d428023) (ReplayFast.packedGroup 6 0x176404b8107000a011c114800b0d6a003c05f818503ce00443578a12801f025c51e400b812e17640588229010e06c40144007948202fc1344005800e005c0588097001629140838975000a2dbc17480e5045200341e280bb00120634125400b802e001c058800516de003c004800b0d2a02a408d400b8012003c00b8007016200145b782e9012e041c00681990039001600b8107000a164403480070162025c11480bb030a004c013800a802702ec08380050b2201a400380b1012e08a40098a4901ea11440b580ff1eee18047c840138176041c002859100d204241148185017e1a0c00380b101d2114455882e5001a493a005c107000a164403480bf000e02c404b8a45155200545db40078032001404b81070452001c05f859100d206640d8816b153e2cac14b800b0eca099a005c00702d602fc002822900321644083803f01fe2a7c005824d1ee9002e0038019000a164405d810700d208a40d8819902d603fc01f8b2b052e02fc2cb8003001606cc54f82db003600ec009401b81760e3409a80831ec5001e08380070332039411481cf020e003416d80b1012e002400d811a8033066400c8107019e176407280b1012e08a466a86ff222a1ad43578029039e03b200cc0e5017e006408380cf012e08a400686af039e02ec0c68765159a09442774019820e039400686af020e033c22880bf012e08a405d818d002203d42de8a12800b02ec114822b001e03d400c80b1012e023c05081630dfe44540028025004628145588255002e2aa2012c0090032003c07a8005011e058c37f91150162025c5248bc104aa005c5d94023801205f400c800f01ea001405080d101ca02c40118b6f020e047c32382b506aa1c7400080490bea3dea011c2e50162025c08382290d06003435381cf003b2edc00dc197078900660be8009001e039411480f3186202841988229039e03cc080801305f612540018107001a02c40a88cd501ea13bc08d86ff0e06191c34582b5222a1e0438e862502e6108402881270cc63814708812903fe2b22009c09702a2079a008c09708a2094421181070022013c8b680f51eed004612880110006080a008c003020e353c21182290032083a000c0130002041c11480030035000605d82290002000c1c040018006003c05d80130022041c114837b0a32007407d8e1b00963f6c0318001031e038c0dc80251c7a198c2a1865d1cde39c431185110a6e09dc30d80230ebe159426e402584520714725401d8176009200dc00d1cad004e114807d01760e04007801d003600947db80fb1fb6004a012c229012e041c08b9199002e218a00ec01d001d007e083800c803b006c03e8107045200741be801f001a3f0200fc07d045227ac270401d803601f4083822909c20074070801f20ee07a44f590bc803f08a40f2812b1ee900761148fb703ca3f0200dc07d0452041400d800f017600aa00dc1070036001c082807d045202ec371401b817608a40ed8001020a01f408383811fb603ec003401383b60002008c0bb001e08a40018e61020e437c1bd8127025a3f2c0708f8c801f041c003c00900d1000e05d8107001a08a404280d10196000c1b18357000e003c06a8ec3217a42d47928397006e04d4139900d0eea1d3c37283371fca022a007c00700060d5c1b18081045203440588011001e004c30a807316ee005c017401386ae0d8c00f4011845203440658003226e001c1ab836300223b547638eaf1d0e1804112801d0036004c30b80391db5007674382291daa185476e823b0f51004e040802d0005004604080cb000644dc003835706c6007430080131e5a416c044805d044a009400883990782436401690da804b001c001836306ae08a40658f2d01620acc1e090db003f006c03681b10239004e00e86010452032c0019137000e0d8c1ab8033072e00dc09a82730eea1dcc3a785d5066e13342878031006a004c00f80248027004c8048283207500d60ca80131fd100c601b874f066e1334003822900060d8c1ab803301960214083916d004a007c07a8f6e804b3d042098ee6803f01747f6401d845202140019137000e0d8c1ab8033020e4344878801d1fa245b42098f92803b08a409180251f250046300839704e23cb482d87730112017411286eb0169003e114909b1d760e5c84340078452020406880cb000644dc0088357000e17ec1b18033001e00741ee801f003642147b981231f661ccc07983df02420e640169088803f08a430a8034803b3acc75c84131d21003e11480d10196000c00791370022001c1ab8363002600c400e8615006a010c00f40358476410c78a87c12115007611480d10006003c89b801106ae004c018800706c6006c03681cf07be048400e801f83963a8a00ec39700390046068800306ae004400f800f03a23ab40ee8e9b0026104c747402d801200f200fc1d11d4d00460018357000e00440e89059001e07747f091670026417420a8f68801f001c2fd800306ae0344083800d001e00b400f801103a2413a016c1331d61007e0e88ea4801f44dc001400780060204003801f0a9e4582003c0030452001c02080070452000c1b183570066003c8328fad024600947b5401384fe4022007c0070452000c1b183570066004c0074025a01209fc471401383a208a484190990822402414190a0801f08a40078fb72132)) (q (ReplayFast.packedGroup 4 0x42421180b105420e141ea8001067e1f5c1ac80a70022008457e81ef047602442d582f7013900461ea8001067e001c18185af0139003e0038107000a011c0588baf06061a9c90d8b6f02d62cca006c003001602c40078b6f05d2041c0028047000e042400683c48007002c058801100062db2008c011001600140588229173a04940c281208007004400580b10026075400180871551000e1ea8001067e0e1400384a7016208a405f8b6f0006005437686ff0e0a1dac3b483cb0e160e8200ac107000a03ba009c011001602c40438ba68023002c0588b6d000a02c41148011039e0f7c5b78121020e001402382e919a61c243f287050ed2001c05886a70ae633e45d785b7094e0e7a008c00501622e745d38bb703aa1a9c0e18aa88017002c1298107000a011c00f800705f613ba007c10104520672005c00f010e002c5cb400f820e0034005800505b6001c023800f17e604241e2400f8006041c00682db000e00140238097045202ec0788077022202b408b8383226e172480980c2801708a400581b10d562e52005c695000a001c083804701ea02f40838005008e001c17d80b1001a046c27780bf00c1001e0048007012e28ea003c00b0bb2041c00280470162025c11480070052021c0788117004e042a003c005012e02c4003800b8176) (q (ReplayFast.packedGroup 1 0x2f0418182550e1a1c043a58aad017e039c5b74001801a001400380030846002c0588001019a2cc40b5814e8003002c001800d001e041c0028047000e) (ReplayFast.packedGroup 0 0x48007020e001402380b10016000c006800116ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31372 : (runProg 6 (evenMask 217) (s31372,get4 s31372 0) p31372).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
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
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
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
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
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
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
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
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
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
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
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
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h14 h20 h27 h42 h64 h72 h80 h88 h91 h100 h103 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u106 := (R u42 Z2136 42)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u42 (R u14 Z2336 14) 42) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s31372 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4064,(R Z7509 u88 88),(R u1 Z5 1)⟩,⟨Z1111,Z5209,Z1111,Z1111⟩,⟨(R u109 Z2121 109),Z5954,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u64 Z2860 64),Z6743,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u100 (R u72 Z174 72) 100),Z4348,(R Z7643 u88 88),(R u100 (R u72 Z174 72) 100)⟩,⟨Z1348,Z5430,Z1348,Z1348⟩,⟨(R u109 Z2322 109),Z6114,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6891,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z509 u106 106),Z4530,Z7819,(R Z509 u106 106)⟩,⟨(R u29 Z1568 29),Z5553,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2523 49),Z6378,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3452,Z7089,Z3452,Z3452⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4952,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u100 Z1869 100),(R (R (R Z5683 u27 27) u91 91) u103 103),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2763,Z6520,Z2763,Z2763⟩,⟨Z3710,Z7241,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4092 u103 103),Z7533,(R u65 Z30 65)⟩,⟨(R Z1147 u88 88),Z5234,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R u42 Z2162 42) u46 46),Z5994,(R (R u42 Z2162 42) u46 46),(R (R u42 Z2162 42) u46 46)⟩,⟨(R u113 Z2934 113),Z6777,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u72 Z289 72),Z4388,(R Z7664 u88 88),(R u72 Z289 72)⟩,⟨(R u124 Z1458 124),(R (R Z5452 u27 27) u91 91),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2394 45),Z6154,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3260 u128 128),Z6953,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z568,Z4604,Z568,Z568⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5587 u27 27) u91 91),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2555 113),Z6416,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3506,Z7118,Z3506,Z3506⟩⟩,⟨⟨(R u20 Z894 20),Z4974,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1948 u46 46),Z5721,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2782,Z6564,Z2782,Z2782⟩,⟨Z3760,Z7309,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4202,(R Z7567 u88 88),(R u65 Z64 65)⟩,⟨(R u20 Z1202 20),Z5259,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2236,Z6030,Z2236,Z2236⟩,⟨Z3011,Z6812,Z3011,Z3011⟩⟩,⟨⟨Z340,Z4455,Z7712,Z340⟩,⟨(R u93 Z1489 93),(R Z5483 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u80 Z2468 80),Z6210,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3318,Z6984,Z3318,Z3318⟩⟩,⟨⟨(R u80 Z597 80),(R Z4647 u103 103),(R u80 Z597 80),(R u80 Z597 80)⟩,⟨(R Z1786 u36 36),Z5620,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2604 113),(R Z6452 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3594,Z7152,Z3594,Z3594⟩⟩,⟨⟨(R (R Z986 u84 84) u91 91),(R (R Z4996 u27 27) u91 91),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z1987,Z5749,Z1987,Z1987⟩,⟨Z2817,Z6614,Z2817,Z2817⟩,⟨Z3823,Z7345,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4248,Z7598,(R u1 Z102 1)⟩,⟨(R Z1304 u91 91),Z5298,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u124 (R u100 Z2285 100) 124),Z6066,(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,⟨(R u124 Z3092 124),Z6848,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4494 u27 27) u91 91),Z7770,(R u65 Z434 65)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5517,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2507 113),Z6264,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3359,Z7039,Z3359,Z3359⟩⟩,⟨⟨(R u14 Z688 14),Z4718,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u100 Z1853 100),Z5649,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u124 (R u100 Z2668 100) 124),(R Z6484 u88 88),(R u124 (R u100 Z2668 100) 124),(R u124 (R u100 Z2668 100) 124)⟩,⟨Z3651,Z7207,Z3651,Z3651⟩⟩,⟨⟨(R u20 Z1004 20),Z5028,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R (R Z2055 u8 8) u36 36),(R Z5826 u103 103),(R (R Z2055 u8 8) u36 36),(R (R Z2055 u8 8) u36 36)⟩,⟨Z2844,Z6662,Z2844,Z2844⟩,⟨Z3875,Z7491,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4072,Z7514,(R u1 Z18 1)⟩,⟨Z1118,(R Z5214 u103 103),Z1118,Z1118⟩,⟨(R u42 Z2138 42),Z5964,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z2872,(R Z6752 u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u1 Z195 1),Z4362,(R Z7647 u88 88),(R u1 Z195 1)⟩,⟨Z1355,(R Z5435 u103 103),Z1355,Z1355⟩,⟨(R u109 Z2326 109),(R Z6124 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3201,Z6897,Z3201,Z3201⟩⟩,⟨⟨Z519,Z4538,Z7844,Z519⟩,⟨(R u93 Z1583 93),(R Z5560 u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2527 49),Z6386,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3458,(R Z7095 u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u80 Z822 80),Z4957,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u109 Z1906 109),(R (R Z5694 u27 27) u91 91),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2770,Z6534,Z2770,Z2770⟩,⟨Z3719,Z7248,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z35,Z4108,Z7539,Z35⟩,⟨Z1158,Z5242,Z1158,Z1158⟩,⟨Z2199,Z6002,Z2199,Z2199⟩,⟨(R u42 Z2963 42),Z6797,(R u42 Z2963 42),(R u42 Z2963 42)⟩⟩,⟨⟨Z314,Z4415,(R Z7671 u88 88),Z314⟩,⟨(R u29 Z1472 29),Z5458,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2398 45),Z6182,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u64 Z3267 64),Z6962,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z575,Z4614,Z575,Z575⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5593 u27 27) u91 91),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2575,Z6424,Z2575,Z2575⟩,⟨Z3540,Z7129,Z3540,Z3540⟩⟩,⟨⟨Z928,(R (R Z4979 u27 27) u91 91),Z928,Z928⟩,⟨Z1962,(R Z5727 u103 103),Z1962,Z1962⟩,⟨Z2786,Z6580,Z2786,Z2786⟩,⟨Z3773,Z7314,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4208 u27 27) u91 91),(R Z7571 u88 88),(R u65 Z69 65)⟩,⟨(R u20 Z1208 20),Z5264,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2240,Z6036,Z2240,Z2240⟩,⟨(R u124 Z3026 124),(R Z6819 u88 88),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4467,Z7733,(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1493 93),Z5495,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u80 Z2479 80),Z6216,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3325,Z6997,Z3325,Z3325⟩⟩,⟨⟨(R u80 Z603 80),Z4688,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1791,(R Z5626 u103 103),Z1791,Z1791⟩,⟨(R u113 Z2614 113),(R Z6460 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3615,Z7165,Z3615,Z3615⟩⟩,⟨⟨(R u20 Z992 20),(R (R Z5001 u27 27) u91 91),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1998,(R Z5794 u103 103),Z1998,Z1998⟩,⟨Z2828,Z6624,Z2828,Z2828⟩,⟨Z3843,Z7354,Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4314,Z7608,(R u65 Z116 65)⟩,⟨Z1321,Z5303,Z1321,Z1321⟩,⟨(R u45 Z2306 45),Z6074,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R u124 Z3099 124) u128 128),Z6856,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4499 u27 27) u91 91),Z7777,(R u65 Z447 65)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z5526 u27 27) u91 91),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2511 113),Z6278,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3378,Z7054,Z3378,Z3378⟩⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u46 46),Z4731,(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,⟨(R u100 Z1857 100),(R (R Z5657 u27 27) u91 91),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u113 Z2708 113),Z6496,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3675,Z7217,Z3675,Z3675⟩⟩,⟨⟨(R u20 Z1008 20),(R Z5035 u103 103),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u100 (R u72 Z2069 72) 100),(R Z5837 u103 103),(R u100 (R u72 Z2069 72) 100),(R u100 (R u72 Z2069 72) 100)⟩,⟨(R u64 Z2848 64),Z6674,(R u64 Z2848 64),(R u64 Z2848 64)⟩,⟨Z3881,Z7495,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4077,Z7520,(R u65 Z22 65)⟩,⟨Z1128,Z5220,Z1128,Z1128⟩,⟨(R u42 Z2150 42),Z5978,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R Z2889 u88 88),Z6759,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u14 Z256 14),Z4371,(R Z7654 u88 88),(R u14 Z256 14)⟩,⟨Z1359,Z5441,Z1359,Z1359⟩,⟨(R u109 Z2363 109),Z6134,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3208 u128 128),(R Z6905 u88 88),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z556,Z4548,Z556,Z556⟩,⟨(R Z1604 u91 91),Z5572,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u49 Z2531 49),Z6396,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3464,Z7101,Z3464,Z3464⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4964,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1928,(R (R Z5700 u27 27) u91 91),Z1928,Z1928⟩,⟨Z2774,Z6544,Z2774,Z2774⟩,⟨Z3733,Z7265,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4118,Z7544,(R u1 Z39 1)⟩,⟨Z1186,(R (R Z5247 u27 27) u91 91),Z1186,Z1186⟩,⟨Z2210,Z6010,Z2210,Z2210⟩,⟨(R u124 Z2976 124),Z6801,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z321 u8 8),Z4426,Z7688,(R Z321 u8 8)⟩,⟨(R u29 Z1477 29),Z5463,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2420 109),Z6190,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u64 Z3274 64),(R Z6971 u88 88),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z585,Z4620,Z585,Z585⟩,⟨Z1712,Z5599,Z1712,Z1712⟩,⟨(R u49 Z2579 49),Z6432,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3550,Z7133,Z3550,Z3550⟩⟩,⟨⟨(R Z933 u84 84),Z4985,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1971,Z5738,Z1971,Z1971⟩,⟨Z2796,Z6588,Z2796,Z2796⟩,⟨Z3799,(R Z7332 u88 88),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z88,Z4219,Z7580,Z88⟩,⟨Z1216,Z5280,Z1216,Z1216⟩,⟨(R u42 Z2246 42),Z6050,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u124 Z3033 124),(R Z6824 u88 88),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z4472 u27 27) u91 91),Z7742,(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1498 93),Z5502,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2492 49),Z6228,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3333,Z7005,Z3333,Z3333⟩⟩,⟨⟨Z607,Z4696,Z607,Z607⟩,⟨(R Z1817 u103 103),(R Z5631 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2626,(R Z6468 u88 88),Z2626,Z2626⟩,⟨Z3635,Z7177,Z3635,Z3635⟩⟩,⟨⟨(R u20 Z996 20),Z5007,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z2030,Z5806,Z2030,Z2030⟩,⟨(R Z2836 u103 103),Z6636,(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨Z3854,Z7371,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4326,Z7614,(R u65 Z126 65)⟩,⟨Z1330,Z5309,Z1330,Z1330⟩,⟨(R u109 Z2314 109),Z6082,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u124 Z3104 124) u128 128),Z6861,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R u14 Z465 14),(R (R Z4508 u27 27) u91 91),Z7797,(R u14 Z465 14)⟩,⟨(R u93 Z1531 93),(R (R Z5531 u27 27) u91 91),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2515 113),Z6352,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3388,Z7061,Z3388,Z3388⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4924,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u100 Z1861 100),(R (R Z5662 u27 27) u91 91),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2734,Z6504,Z2734,Z2734⟩,⟨Z3688,(R Z7227 u88 88),Z3688,Z3688⟩⟩,⟨⟨(R u93 Z1076 93),Z5046,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u100 Z2073 100),Z5858,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2852,Z6690,Z2852,Z2852⟩,⟨Z3890,(R Z7501 u88 88),Z3890,Z3890⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4087,Z7525,(R u65 Z26 65)⟩,⟨(R Z1143 u88 88),(R Z5227 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R u42 Z2157 42) u46 46),Z5986,(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,⟨Z2893,Z6770,Z2893,Z2893⟩⟩,⟨⟨(R u72 Z277 72),Z4378,(R Z7660 u88 88),(R u72 Z277 72)⟩,⟨(R u20 Z1427 20),(R (R (R Z5446 u27 27) u91 91) u103 103),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u45 Z2384 45),Z6146,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3237,Z6924,Z3237,Z3237⟩⟩,⟨⟨(R Z562 u91 91),(R Z4590 u103 103),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u80 Z1638 80),Z5580,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2551 113),Z6408,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3496,(R Z7110 u88 88),Z3496,Z3496⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4968,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1940,(R (R Z5707 u27 27) u91 91),Z1940,Z1940⟩,⟨Z2778,Z6552,Z2778,Z2778⟩,⟨Z3741,Z7273,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4195,Z7553,(R u1 Z44 1)⟩,⟨(R Z1196 u88 88),(R (R Z5253 u27 27) u91 91),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2224,Z6018,Z2224,Z2224⟩,⟨(R u124 Z2987 124),Z6807,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u72 Z328 72),(R Z4440 u103 103),Z7697,(R u72 Z328 72)⟩,⟨(R u93 Z1485 93),Z5477,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u64 Z2441 64),Z6200,(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨(R u64 Z3284 64),(R Z6975 u88 88),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4635 u103 103),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u100 Z1750 100),Z5604,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u49 Z2590 49),Z6440,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3566,Z7145,Z3566,Z3566⟩⟩,⟨⟨Z981,Z4990,Z981,Z981⟩,⟨Z1975,Z5743,Z1975,Z1975⟩,⟨Z2807,Z6606,Z2807,Z2807⟩,⟨Z3816,(R Z7336 u88 88),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4231,Z7590,(R u1 Z92 1)⟩,⟨(R Z1278 u27 27),(R Z5286 u103 103),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u100 Z2273 100),Z6058,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u124 Z3082 124),Z6832,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R (R (R Z4484 u27 27) u91 91) u103 103),Z7754,(R (R u72 Z402 72) u88 88)⟩,⟨(R u29 Z1502 29),(R (R Z5509 u27 27) u91 91),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2502 49),Z6250,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3351,Z7016,Z3351,Z3351⟩⟩,⟨⟨Z615,Z4714,Z615,Z615⟩,⟨(R u100 Z1849 100),Z5642,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u100 Z2660 100),(R Z6476 u88 88),(R u100 Z2660 100),(R u100 Z2660 100)⟩,⟨Z3644,Z7182,Z3644,Z3644⟩⟩,⟨⟨(R u20 Z1000 20),(R Z5021 u103 103),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z2044,Z5813,Z2044,Z2044⟩,⟨Z2840,Z6654,Z2840,Z2840⟩,⟨Z3861,Z7386,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4336,(R Z7636 u88 88),(R u65 Z130 65)⟩,⟨Z1337,Z5422,Z1337,Z1337⟩,⟨(R u109 Z2318 109),Z6090,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6887,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u42 (R u14 Z478 14) 42),Z4518,Z7803,(R u42 (R u14 Z478 14) 42)⟩,⟨(R u29 Z1555 29),Z5538,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2519 113),Z6362,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3430,Z7085,Z3430,Z3430⟩⟩,⟨⟨(R u80 Z757 80),Z4931,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u100 Z1865 100),(R (R Z5678 u27 27) u91 91),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2754,Z6512,Z2754,Z2754⟩,⟨Z3692,(R Z7232 u88 88),Z3692,Z3692⟩⟩,⟨⟨Z1091,Z5052,Z1091,Z1091⟩,⟨Z2083,Z5865,Z2083,Z2083⟩,⟨Z2856,Z6726,Z2856,Z2856⟩,⟨Z4055,(R Z7505 u88 88),Z4055,Z4055⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4068,(R Z7510 u88 88),(R u1 Z6 1)⟩,⟨Z1114,(R (R Z5210 u27 27) u91 91),Z1114,Z1114⟩,⟨(R u109 Z2122 109),Z5956,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2863,Z6748,Z2863,Z2863⟩⟩,⟨⟨(R u72 Z178 72),Z4350,(R Z7644 u88 88),(R u72 Z178 72)⟩,⟨Z1349,(R (R Z5431 u27 27) u91 91),Z1349,Z1349⟩,⟨(R u109 Z2323 109),Z6118,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3158,Z6892,Z3158,Z3158⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),Z4531,Z7821,(R (R Z511 u78 78) u106 106)⟩,⟨(R u29 Z1569 29),Z5554,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2524 49),Z6380,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3454,Z7091,Z3454,Z3454⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4953,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u100 Z1870 100),(R (R (R Z5685 u27 27) u91 91) u103 103),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2764,Z6524,Z2764,Z2764⟩,⟨Z3715,Z7242,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4098,Z7534,(R u65 Z31 65)⟩,⟨Z1148,(R (R Z5235 u27 27) u91 91),Z1148,Z1148⟩,⟨Z2189,Z5996,Z2189,Z2189⟩,⟨Z2942,Z6793,Z2942,Z2942⟩⟩,⟨⟨Z292,(R Z4392 u103 103),(R Z7667 u88 88),Z292⟩,⟨(R (R Z1460 u84 84) u91 91),(R (R Z5453 u27 27) u91 91),(R (R Z1460 u84 84) u91 91),(R (R Z1460 u84 84) u91 91)⟩,⟨(R u45 Z2395 45),Z6156,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3261 u128 128),(R Z6959 u88 88),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z569,Z4606,Z569,Z569⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5589 u27 27) u91 91),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2556 113),Z6418,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3527,Z7120,Z3527,Z3527⟩⟩,⟨⟨Z908,Z4975,Z908,Z908⟩,⟨(R Z1949 u46 46),Z5723,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2783,Z6570,Z2783,Z2783⟩,⟨Z3763,Z7311,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4203,(R Z7568 u88 88),(R u65 Z65 65)⟩,⟨Z1203,(R Z5260 u103 103),Z1203,Z1203⟩,⟨Z2237,Z6032,Z2237,Z2237⟩,⟨(R Z3020 u60 60),Z6813,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z343,Z4456,Z7713,Z343⟩,⟨(R u93 Z1490 93),(R Z5484 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u80 Z2470 80),Z6211,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3319,Z6986,Z3319,Z3319⟩⟩,⟨⟨(R u80 Z598 80),(R Z4648 u103 103),(R u80 Z598 80),(R u80 Z598 80)⟩,⟨(R Z1787 u36 36),Z5621,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2605 113),(R Z6454 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3595,Z7154,Z3595,Z3595⟩⟩,⟨⟨(R Z988 u91 91),(R (R Z4997 u27 27) u91 91),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1990,Z5752,Z1990,Z1990⟩,⟨Z2818,Z6616,Z2818,Z2818⟩,⟨Z3824,Z7346,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4251,Z7599,(R u1 Z103 1)⟩,⟨Z1307,Z5299,Z1307,Z1307⟩,⟨(R u124 Z2287 124),Z6068,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 Z3093 124),Z6849,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4495 u27 27) u91 91),Z7773,(R u65 Z440 65)⟩,⟨(R u29 Z1507 29),Z5520,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2508 113),Z6268,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3372,Z7043,Z3372,Z3372⟩⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z4719,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R u100 Z1854 100),Z5652,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u124 (R u100 Z2671 100) 124),(R Z6486 u88 88),(R u124 (R u100 Z2671 100) 124),(R u124 (R u100 Z2671 100) 124)⟩,⟨Z3671,Z7208,Z3671,Z3671⟩⟩,⟨⟨(R u20 Z1005 20),(R Z5030 u103 103),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R (R Z2056 u8 8) u36 36),(R Z5827 u103 103),(R (R Z2056 u8 8) u36 36),(R (R Z2056 u8 8) u36 36)⟩,⟨(R u64 Z2845 64),Z6664,(R u64 Z2845 64),(R u64 Z2845 64)⟩,⟨Z3878,Z7492,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4074 u27 27) u91 91),Z7515,(R u65 Z19 65)⟩,⟨Z1119,Z5216,Z1119,Z1119⟩,⟨(R u42 Z2140 42),Z5966,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨Z2878,Z6753,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z201 1),Z4364,(R Z7648 u88 88),(R u1 Z201 1)⟩,⟨Z1356,Z5437,Z1356,Z1356⟩,⟨(R u109 Z2328 109),Z6126,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3205 u128 128),Z6901,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z534,Z4540,Z7846,Z534⟩,⟨(R u93 Z1593 93),(R Z5561 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2528 49),Z6388,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3460,Z7098,Z3460,Z3460⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z4958 u103 103),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R Z1920 u103 103),(R (R Z5696 u27 27) u91 91),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2771,Z6536,Z2771,Z2771⟩,⟨Z3725,Z7249,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4113,Z7540,(R u1 Z36 1)⟩,⟨Z1167,Z5243,Z1167,Z1167⟩,⟨Z2204,Z6004,Z2204,Z2204⟩,⟨(R u42 Z2965 42),Z6798,(R u42 Z2965 42),(R u42 Z2965 42)⟩⟩,⟨⟨Z315,(R (R Z4422 u27 27) u91 91),(R Z7673 u88 88),Z315⟩,⟨(R u29 Z1473 29),Z5459,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2409 109),Z6184,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u64 Z3268 64),Z6963,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨Z579,Z4616,Z579,Z579⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5594 u27 27) u91 91),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2576 49),Z6426,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3542,Z7130,Z3542,Z3542⟩⟩,⟨⟨(R Z930 u84 84),Z4980,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1963,(R Z5728 u103 103),Z1963,Z1963⟩,⟨Z2787,Z6582,Z2787,Z2787⟩,⟨Z3793,Z7318,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4210,(R Z7572 u88 88),(R u65 Z70 65)⟩,⟨Z1210,Z5266,Z1210,Z1210⟩,⟨Z2241,Z6038,Z2241,Z2241⟩,⟨(R u124 Z3028 124),(R Z6821 u88 88),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4468,Z7734,(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1494 93),Z5497,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2482 u128 128),Z6218,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3326,Z7001,Z3326,Z3326⟩⟩,⟨⟨(R u80 Z604 80),Z4691,(R u80 Z604 80),(R u80 Z604 80)⟩,⟨(R u100 Z1799 100),(R Z5627 u103 103),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2615 113),(R Z6462 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3620,Z7174,Z3620,Z3620⟩⟩,⟨⟨(R u20 Z993 20),Z5003,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1999,(R Z5795 u103 103),Z1999,Z1999⟩,⟨Z2831,Z6630,Z2831,Z2831⟩,⟨Z3848,Z7362,Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4316,Z7609,(R u65 Z117 65)⟩,⟨Z1322,Z5305,Z1322,Z1322⟩,⟨(R u45 Z2307 45),Z6076,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R u124 Z3100 124) u128 128),Z6857,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z455,(R (R Z4500 u27 27) u91 91),Z7778,Z455⟩,⟨(R u93 Z1527 93),(R (R Z5527 u27 27) u91 91),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2512 113),Z6280,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3382,Z7057,Z3382,Z3382⟩⟩,⟨⟨Z724,Z4732,Z724,Z724⟩,⟨(R u100 Z1858 100),(R (R Z5658 u27 27) u91 91),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2714 113),Z6498,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3680,Z7219,Z3680,Z3680⟩⟩,⟨⟨(R u20 Z1009 20),Z5042,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z2070,Z5853,Z2070,Z2070⟩,⟨(R u64 Z2849 64),Z6676,(R u64 Z2849 64),(R u64 Z2849 64)⟩,⟨Z3882,Z7496,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4078,Z7522,(R u65 Z23 65)⟩,⟨Z1139,Z5221,Z1139,Z1139⟩,⟨(R u42 Z2151 42),Z5980,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R (R Z2890 u88 88) u128 128),Z6765,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R u14 Z267 14),(R (R Z4374 u27 27) u91 91),(R Z7655 u88 88),(R u14 Z267 14)⟩,⟨Z1413,Z5442,Z1413,Z1413⟩,⟨(R (R Z2381 u78 78) u106 106),Z6136,(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨Z3209,Z6906,Z3209,Z3209⟩⟩,⟨⟨(R Z559 u91 91),Z4550,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1606,Z5573,Z1606,Z1606⟩,⟨(R u49 Z2532 49),(R Z6402 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3465,Z7103,Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4965,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1931,(R (R Z5701 u27 27) u91 91),Z1931,Z1931⟩,⟨Z2775,Z6546,Z2775,Z2775⟩,⟨Z3735,Z7266,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4119,Z7546,(R u1 Z40 1)⟩,⟨Z1187,(R (R Z5249 u27 27) u91 91),Z1187,Z1187⟩,⟨Z2211,Z6012,Z2211,Z2211⟩,⟨Z2979,Z6803,Z2979,Z2979⟩⟩,⟨⟨(R Z322 u8 8),Z4428,Z7689,(R Z322 u8 8)⟩,⟨(R u29 Z1481 29),(R Z5473 u103 103),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2421 109),Z6194,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u64 Z3278 64),(R Z6972 u88 88),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4627 u103 103),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u42 Z1729 42),(R Z5600 u103 103),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u49 Z2586 49),Z6434,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3551,Z7138,Z3551,Z3551⟩⟩,⟨⟨Z934,Z4986,Z934,Z934⟩,⟨Z1972,Z5739,Z1972,Z1972⟩,⟨Z2797,Z6590,Z2797,Z2797⟩,⟨Z3810,(R Z7333 u88 88),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4223 u103 103),Z7582,(R u1 Z89 1)⟩,⟨(R u20 Z1219 20),Z5281,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2249,Z6052,Z2249,Z2249⟩,⟨(R Z3051 u91 91),(R Z6826 u88 88),(R Z3051 u91 91),(R Z3051 u91 91)⟩⟩,⟨⟨(R u72 Z392 72),(R (R Z4480 u27 27) u91 91),Z7743,(R u72 Z392 72)⟩,⟨(R u93 Z1499 93),Z5504,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2493 49),Z6238,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3335,Z7009,Z3335,Z3335⟩⟩,⟨⟨(R u80 Z608 80),Z4702,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u100 Z1846 100),Z5638,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2628,(R Z6470 u88 88),Z2628,Z2628⟩,⟨Z3639,Z7178,Z3639,Z3639⟩⟩,⟨⟨(R u20 Z997 20),Z5008,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z2032,Z5807,Z2032,Z2032⟩,⟨(R Z2837 u103 103),Z6640,(R Z2837 u103 103),(R Z2837 u103 103)⟩,⟨Z3855,Z7375,Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4328,Z7625,(R u65 Z127 65)⟩,⟨Z1333,Z5312,Z1333,Z1333⟩,⟨(R u109 Z2315 109),Z6084,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6863,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u14 Z471 14),(R (R Z4510 u27 27) u91 91),Z7798,(R u14 Z471 14)⟩,⟨(R u93 Z1533 93),(R Z5534 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2516 113),(R Z6354 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3390,Z7066,Z3390,Z3390⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z4925 u27 27) u91 91),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u100 Z1862 100),(R (R Z5674 u27 27) u91 91),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2748,Z6506,Z2748,Z2748⟩,⟨Z3689,(R Z7228 u88 88),Z3689,Z3689⟩⟩,⟨⟨(R u93 Z1077 93),Z5047,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u100 (R u72 Z2074 72) 100),Z5859,(R u100 (R u72 Z2074 72) 100),(R u100 (R u72 Z2074 72) 100)⟩,⟨Z2853,Z6692,Z2853,Z2853⟩,⟨(R Z3942 u103 103),(R Z7502 u88 88),(R Z3942 u103 103),(R Z3942 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4088,Z7527,(R u65 Z27 65)⟩,⟨(R Z1144 u88 88),Z5230,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R u42 Z2158 42) u46 46),Z5988,(R (R u42 Z2158 42) u46 46),(R (R u42 Z2158 42) u46 46)⟩,⟨(R u49 Z2895 49),Z6771,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z283,Z4379,(R Z7661 u88 88),Z283⟩,⟨(R u20 Z1430 20),(R (R Z5448 u27 27) u91 91),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u45 Z2385 45),Z6148,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3254,Z6946,Z3254,Z3254⟩⟩,⟨⟨(R Z563 u91 91),(R Z4591 u103 103),(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u80 Z1644 80),Z5582,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2552 113),Z6410,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3498,(R Z7111 u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4970,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1943,(R Z5717 u103 103),Z1943,Z1943⟩,⟨Z2779,Z6554,Z2779,Z2779⟩,⟨Z3756,Z7285,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4196,Z7554,(R u1 Z45 1)⟩,⟨(R Z1197 u88 88),(R (R Z5254 u27 27) u91 91),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2230,Z6020,Z2230,Z2230⟩,⟨Z2990,Z6808,Z2990,Z2990⟩⟩,⟨⟨(R u72 Z329 72),Z4446,Z7705,(R u72 Z329 72)⟩,⟨(R u93 Z1486 93),Z5479,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u64 Z2443 64),Z6202,(R u64 Z2443 64),(R u64 Z2443 64)⟩,⟨(R u64 (R Z3286 u60 60) 64),(R Z6976 u88 88),(R u64 (R Z3286 u60 60) 64),(R u64 (R Z3286 u60 60) 64)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4636 u103 103),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u100 Z1751 100),Z5606,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2591 49),Z6442,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3569,Z7146,Z3569,Z3569⟩⟩,⟨⟨(R (R Z983 u84 84) u91 91),(R (R Z4991 u27 27) u91 91),(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨Z1976,Z5745,Z1976,Z1976⟩,⟨Z2809,Z6608,Z2809,Z2809⟩,⟨Z3817,(R Z7337 u88 88),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4239,Z7591,(R u1 Z99 1)⟩,⟨(R u93 Z1286 93),(R Z5288 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u124 Z2274 124),Z6060,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3086 124),Z6833,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z406,(R (R Z4490 u27 27) u91 91),Z7755,Z406⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5510,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2503 49),Z6254,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3352,Z7022,Z3352,Z3352⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4715,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u100 Z1850 100),Z5645,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u124 (R u100 Z2662 100) 124),(R Z6478 u88 88),(R u124 (R u100 Z2662 100) 124),(R u124 (R u100 Z2662 100) 124)⟩,⟨Z3645,Z7202,Z3645,Z3645⟩⟩,⟨⟨(R u20 Z1001 20),Z5023,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R (R Z2052 u8 8) u36 36),Z5816,(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨Z2841,Z6656,Z2841,Z2841⟩,⟨Z3866,Z7390,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z139,(R Z4338 u103 103),(R Z7637 u88 88),Z139⟩,⟨Z1344,(R Z5423 u103 103),Z1344,Z1344⟩,⟨(R u109 Z2319 109),Z6092,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6888,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z506 u78 78),Z4520,Z7805,(R Z506 u78 78)⟩,⟨(R u29 Z1556 29),Z5540,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2520 113),Z6366,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3433,Z7086,Z3433,Z3433⟩⟩,⟨⟨Z776,Z4933,Z776,Z776⟩,⟨(R u100 Z1866 100),(R (R Z5679 u27 27) u91 91),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2755,Z6514,Z2755,Z2755⟩,⟨Z3696,(R Z7233 u88 88),Z3696,Z3696⟩⟩,⟨⟨Z1095,Z5053,Z1095,Z1095⟩,⟨(R u45 (R u42 Z2084 42) 45),Z5868,(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨(R u64 Z2857 64),Z6734,(R u64 Z2857 64),(R u64 Z2857 64)⟩,⟨Z4056,(R Z7506 u88 88),Z4056,Z4056⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4070,Z7512,(R u1 Z8 1)⟩,⟨Z1116,Z5211,Z1116,Z1116⟩,⟨(R u109 Z2128 109),Z5958,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2867,Z6750,Z2867,Z2867⟩⟩,⟨⟨(R u100 (R u72 Z180 72) 100),Z4354,(R Z7645 u88 88),(R u100 (R u72 Z180 72) 100)⟩,⟨Z1353,Z5432,Z1353,Z1353⟩,⟨(R u109 Z2324 109),Z6120,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 Z3169 64),Z6894,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z512,Z4532,Z7825,Z512⟩,⟨(R u93 Z1581 93),Z5555,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2525 49),Z6382,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3455,Z7092,Z3455,Z3455⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),(R (R Z4954 u27 27) u91 91),(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u45 Z1873 45),(R (R (R Z5686 u27 27) u91 91) u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2768,Z6526,Z2768,Z2768⟩,⟨Z3716,Z7243,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4099,Z7535,(R u65 Z32 65)⟩,⟨Z1154,Z5236,Z1154,Z1154⟩,⟨Z2197,Z5998,Z2197,Z2197⟩,⟨Z2946,(R Z6794 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R Z298 u78 78),Z4401,(R Z7668 u88 88),(R Z298 u78 78)⟩,⟨(R u29 Z1468 29),Z5455,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2396 45),Z6160,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3263,Z6960,Z3263,Z3263⟩⟩,⟨⟨Z573,Z4607,Z573,Z573⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5590 u27 27) u91 91) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2557 113),Z6420,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3531,Z7122,Z3531,Z3531⟩⟩,⟨⟨Z926,Z4977,Z926,Z926⟩,⟨Z1956,Z5724,Z1956,Z1956⟩,⟨Z2784,Z6572,Z2784,Z2784⟩,⟨Z3765,Z7312,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4206 u27 27) u91 91),(R Z7569 u88 88),(R u65 Z67 65)⟩,⟨Z1205,Z5262,Z1205,Z1205⟩,⟨Z2238,Z6034,Z2238,Z2238⟩,⟨(R (R Z3023 u27 27) u60 60),Z6815,(R (R Z3023 u27 27) u60 60),(R (R Z3023 u27 27) u60 60)⟩⟩,⟨⟨(R Z352 u103 103),Z4462,Z7719,(R Z352 u103 103)⟩,⟨(R u93 Z1491 93),(R Z5487 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u80 Z2474 80),Z6212,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3320,Z6992,Z3320,Z3320⟩⟩,⟨⟨Z599,Z4680,Z599,Z599⟩,⟨(R Z1788 u36 36),Z5623,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2612 113),(R Z6456 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3613,Z7156,Z3613,Z3613⟩⟩,⟨⟨(R u20 Z990 20),(R (R Z4998 u27 27) u91 91),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1995,(R Z5791 u103 103),Z1995,Z1995⟩,⟨Z2820,Z6618,Z2820,Z2820⟩,⟨Z3827,Z7347,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4252,Z7605,(R u1 Z104 1)⟩,⟨Z1309,Z5301,Z1309,Z1309⟩,⟨(R u124 (R u100 Z2288 100) 124),Z6070,(R u124 (R u100 Z2288 100) 124),(R u124 (R u100 Z2288 100) 124)⟩,⟨(R u124 Z3094 124),Z6850,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4496 u27 27) u91 91),Z7774,(R u65 Z441 65)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z5521 u27 27) u91 91),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2509 113),Z6270,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3373,Z7045,Z3373,Z3373⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),Z4720,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨(R u100 Z1855 100),(R (R Z5654 u27 27) u91 91),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2681,(R Z6488 u88 88),Z2681,Z2681⟩,⟨Z3672,(R Z7215 u88 88),Z3672,Z3672⟩⟩,⟨⟨(R u20 Z1006 20),(R Z5032 u103 103),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u100 Z2067 100),(R Z5833 u103 103),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2846,Z6666,Z2846,Z2846⟩,⟨Z3879,Z7493,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4075 u27 27) u91 91),Z7516,(R u65 Z20 65)⟩,⟨Z1120,Z5217,Z1120,Z1120⟩,⟨(R u42 Z2144 42),Z5974,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R Z2887 u128 128),Z6756,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z244,Z4366,(R Z7652 u88 88),Z244⟩,⟨Z1357,Z5438,Z1357,Z1357⟩,⟨(R u109 Z2357 109),Z6130,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3206 u128 128),Z6903,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z536 u27 27),Z4546,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u93 Z1594 93),(R Z5562 u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2529 49),Z6390,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3462,Z7099,Z3462,Z3462⟩⟩,⟨⟨(R u80 (R Z826 u78 78) 80),Z4960,(R u80 (R Z826 u78 78) 80),(R u80 (R Z826 u78 78) 80)⟩,⟨Z1924,(R (R Z5697 u27 27) u91 91),Z1924,Z1924⟩,⟨Z2772,Z6538,Z2772,Z2772⟩,⟨Z3729,Z7257,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4115,Z7542,(R u1 Z37 1)⟩,⟨Z1169,Z5245,Z1169,Z1169⟩,⟨Z2205,Z6006,Z2205,Z2205⟩,⟨(R Z2968 u60 60),Z6799,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z317,(R (R Z4423 u27 27) u91 91),(R Z7674 u88 88),Z317⟩,⟨(R u29 Z1474 29),Z5460,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2411 109),(R Z6186 u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u64 Z3272 64),Z6964,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z580,Z4618,Z580,Z580⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5596 u27 27) u91 91),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2577 49),Z6428,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3546,Z7131,Z3546,Z3546⟩⟩,⟨⟨(R Z931 u84 84),Z4982,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1967,(R Z5730 u103 103),Z1967,Z1967⟩,⟨Z2789,Z6584,Z2789,Z2789⟩,⟨Z3794,Z7324,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4211,(R Z7575 u88 88),(R u65 Z71 65)⟩,⟨(R u20 Z1212 20),Z5267,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2242,Z6046,Z2242,Z2242⟩,⟨(R u124 Z3030 124),(R Z6822 u88 88),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u72 Z386 72),(R (R Z4470 u27 27) u91 91),Z7738,(R u72 Z386 72)⟩,⟨(R u93 Z1496 93),Z5498,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2490 49),Z6220,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3327,Z7002,Z3327,Z3327⟩⟩,⟨⟨Z605,Z4692,Z605,Z605⟩,⟨(R u100 Z1800 100),(R Z5628 u103 103),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2616 113),(R Z6464 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3632,Z7175,Z3632,Z3632⟩⟩,⟨⟨(R u20 Z994 20),(R Z5004 u103 103),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z2001,Z5803,Z2001,Z2001⟩,⟨(R Z2834 u103 103),Z6632,(R Z2834 u103 103),(R Z2834 u103 103)⟩,⟨Z3850,Z7364,Z3850,Z3850⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4318,Z7612,(R u65 Z118 65)⟩,⟨Z1327,Z5306,Z1327,Z1327⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),Z6078,(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,⟨(R (R u124 Z3101 124) u128 128),Z6858,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨Z459,(R (R Z4506 u27 27) u91 91),Z7785,Z459⟩,⟨(R u93 Z1528 93),(R (R Z5528 u27 27) u91 91),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2513 113),Z6284,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3384,Z7058,Z3384,Z3384⟩⟩,⟨⟨Z741,Z4922,Z741,Z741⟩,⟨(R u100 Z1859 100),(R (R Z5659 u27 27) u91 91),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2719 113),Z6500,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3682,Z7220,Z3682,Z3682⟩⟩,⟨⟨(R u29 Z1044 29),Z5043,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u72 Z2071 72),Z5855,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2850,Z6678,Z2850,Z2850⟩,⟨Z3885,Z7497,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4079,Z7523,(R u65 Z24 65)⟩,⟨Z1140,(R (R Z5223 u27 27) u91 91),Z1140,Z1140⟩,⟨(R u42 Z2152 42),(R Z5982 u88 88),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R (R Z2891 u88 88) u128 128),(R Z6767 u88 88),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4375 u27 27) u91 91),(R Z7656 u88 88),(R Z270 u8 8)⟩,⟨(R u20 Z1424 20),(R (R Z5443 u27 27) u91 91),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2382,Z6138,Z2382,Z2382⟩,⟨Z3211,Z6908,Z3211,Z3211⟩⟩,⟨⟨Z560,Z4551,Z560,Z560⟩,⟨(R u64 Z1624 64),Z5575,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2549 113),(R Z6404 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3467,(R Z7108 u88 88),Z3467,Z3467⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4966,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1936,(R (R Z5703 u27 27) u91 91),Z1936,Z1936⟩,⟨Z2776,Z6548,Z2776,Z2776⟩,⟨Z3737,Z7267,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4120,Z7547,(R u1 Z41 1)⟩,⟨Z1193,(R (R (R Z5250 u27 27) u91 91) u103 103),Z1193,Z1193⟩,⟨Z2212,Z6014,Z2212,Z2212⟩,⟨(R u124 Z2983 124),Z6804,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R Z323 u8 8),Z4435,Z7691,(R Z323 u8 8)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5475,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2424 109),Z6198,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u64 Z3279 64),(R Z6973 u88 88),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4628 u103 103),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u42 Z1730 42),Z5602,(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨(R u49 Z2587 49),Z6436,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3560,Z7139,Z3560,Z3560⟩⟩,⟨⟨Z936,Z4987,Z936,Z936⟩,⟨Z1973,Z5741,Z1973,Z1973⟩,⟨Z2801,Z6592,Z2801,Z2801⟩,⟨Z3811,(R Z7334 u88 88),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4224 u103 103),Z7583,(R u1 Z90 1)⟩,⟨(R Z1225 u8 8),Z5283,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u42 Z2255 42),(R Z6054 u88 88),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u124 Z3080 124),Z6829,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R (R (R Z4482 u27 27) u91 91) u103 103),Z7744,(R u80 (R u72 Z394 72) 80)⟩,⟨Z1500,Z5505,Z1500,Z1500⟩,⟨(R u49 Z2498 49),Z6242,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3337,Z7010,Z3337,Z3337⟩⟩,⟨⟨(R u80 Z610 80),Z4703,(R u80 Z610 80),(R u80 Z610 80)⟩,⟨(R u100 Z1847 100),Z5639,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R (R Z2649 u36 36) u60 60),(R Z6472 u88 88),(R (R Z2649 u36 36) u60 60),(R (R Z2649 u36 36) u60 60)⟩,⟨Z3641,Z7180,Z3641,Z3641⟩⟩,⟨⟨(R u20 Z998 20),Z5010,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z2033,Z5810,Z2033,Z2033⟩,⟨(R Z2838 u103 103),Z6644,(R Z2838 u103 103),(R Z2838 u103 103)⟩,⟨Z3856,Z7377,Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4333,(R Z7633 u88 88),(R u65 Z128 65)⟩,⟨Z1335,(R (R Z5419 u27 27) u91 91),Z1335,Z1335⟩,⟨(R u109 Z2316 109),Z6086,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6864,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u42 (R u14 Z472 14) 42),(R (R Z4511 u27 27) u91 91),Z7799,(R u42 (R u14 Z472 14) 42)⟩,⟨(R u93 Z1535 93),Z5536,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2517 113),(R Z6356 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3422,Z7082,Z3422,Z3422⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4926,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u100 Z1863 100),(R (R Z5675 u27 27) u91 91),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2749,Z6508,Z2749,Z2749⟩,⟨Z3690,(R Z7230 u88 88),Z3690,Z3690⟩⟩,⟨⟨(R u93 Z1082 93),Z5049,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u100 (R u72 Z2075 72) 100),Z5862,(R u100 (R u72 Z2075 72) 100),(R u100 (R u72 Z2075 72) 100)⟩,⟨(R u64 Z2854 64),Z6696,(R u64 Z2854 64),(R u64 Z2854 64)⟩,⟨Z3958,(R Z7503 u88 88),Z3958,Z3958⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4090 u103 103),Z7531,(R u65 Z28 65)⟩,⟨(R Z1145 u88 88),Z5231,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R u42 Z2159 42) u46 46),Z5990,(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,⟨(R u113 Z2921 113),Z6772,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 Z285 72),Z4380,(R Z7662 u88 88),(R u72 Z285 72)⟩,⟨(R u124 Z1452 124),(R (R Z5449 u27 27) u91 91),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2386 45),Z6150,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3258 u128 128),(R Z6947 u88 88),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z565,(R Z4592 u103 103),Z565,Z565⟩,⟨(R (R Z1654 u88 88) u128 128),Z5583,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2553 113),Z6412,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3500,(R Z7112 u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4971 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1945 u46 46),Z5719,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2780,Z6556,Z2780,Z2780⟩,⟨Z3758,Z7307,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4197,Z7555,(R u65 Z62 65)⟩,⟨(R Z1198 u88 88),(R (R Z5256 u27 27) u91 91),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2233,Z6022,Z2233,Z2233⟩,⟨(R Z2997 u106 106),Z6810,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u72 Z332 72),Z4447,Z7706,(R u72 Z332 72)⟩,⟨(R u93 Z1487 93),Z5480,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u64 Z2452 64),Z6204,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨(R u64 (R Z3290 u60 60) 64),(R Z6978 u88 88),(R u64 (R Z3290 u60 60) 64),(R u64 (R Z3290 u60 60) 64)⟩⟩,⟨⟨(R u80 Z592 80),(R Z4643 u103 103),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R Z1763 u106 106),Z5607,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2602 113),Z6444,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3570,Z7148,Z3570,Z3570⟩⟩,⟨⟨(R (R Z984 u84 84) u91 91),(R (R Z4993 u27 27) u91 91),(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨Z1983,Z5746,Z1983,Z1983⟩,⟨Z2810,Z6610,Z2810,Z2810⟩,⟨Z3818,(R Z7341 u88 88),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4240,Z7594,(R u1 Z100 1)⟩,⟨(R u93 Z1287 93),(R Z5290 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u124 (R u100 Z2276 100) 124),Z6062,(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,⟨(R u124 Z3087 124),Z6834,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4491 u27 27) u91 91),Z7761,(R u1 Z408 1)⟩,⟨(R u29 Z1504 29),Z5515,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2505 49),Z6256,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3353,Z7023,Z3353,Z3353⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4716,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u100 Z1851 100),Z5646,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u124 Z2665 124),(R Z6480 u88 88),(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3647,(R Z7203 u88 88),Z3647,Z3647⟩⟩,⟨⟨(R u20 Z1002 20),Z5025,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R (R Z2053 u8 8) u36 36),(R Z5823 u103 103),(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,⟨(R u64 Z2842 64),Z6658,(R u64 Z2842 64),(R u64 Z2842 64)⟩,⟨Z3868,(R Z7489 u88 88),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z141,(R Z4340 u103 103),(R Z7638 u88 88),Z141⟩,⟨Z1345,Z5426,Z1345,Z1345⟩,⟨(R u109 Z2320 109),Z6102,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6889 u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),(R Z4523 u103 103),Z7806,(R (R Z507 u78 78) u106 106)⟩,⟨(R u29 Z1557 29),Z5541,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2521 113),Z6368,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3434,Z7087,Z3434,Z3434⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4935,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u100 Z1867 100),(R (R (R Z5681 u27 27) u91 91) u103 103),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2757,Z6516,Z2757,Z2757⟩,⟨Z3707,(R Z7235 u88 88),Z3707,Z3707⟩⟩,⟨⟨Z1107,Z5056,Z1107,Z1107⟩,⟨(R u45 (R u42 Z2089 42) 45),Z5871,(R u45 (R u42 Z2089 42) 45),(R u45 (R u42 Z2089 42) 45)⟩,⟨(R u64 Z2858 64),Z6735,(R u64 Z2858 64),(R u64 Z2858 64)⟩,⟨Z4062,(R Z7507 u88 88),Z4062,Z4062⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4071,Z7513,(R u1 Z10 1)⟩,⟨Z1117,Z5213,Z1117,Z1117⟩,⟨(R Z2133 u106 106),Z5962,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2869,Z6751,Z2869,Z2869⟩⟩,⟨⟨(R u100 (R u72 Z185 72) 100),Z4356,(R Z7646 u88 88),(R u100 (R u72 Z185 72) 100)⟩,⟨Z1354,Z5434,Z1354,Z1354⟩,⟨(R u109 Z2325 109),(R Z6122 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3183 u46 46),Z6895,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z513,Z4534,Z7835,Z513⟩,⟨(R u93 Z1582 93),Z5558,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2526 49),Z6384,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3456,Z7093,Z3456,Z3456⟩⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z4955,(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨(R u109 Z1905 109),(R (R Z5693 u27 27) u91 91),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2769,Z6528,Z2769,Z2769⟩,⟨Z3718,Z7245,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4107,Z7537,(R u65 Z34 65)⟩,⟨Z1155,Z5241,Z1155,Z1155⟩,⟨Z2198,Z6000,Z2198,Z2198⟩,⟨(R u42 Z2952 42),Z6795,(R u42 Z2952 42),(R u42 Z2952 42)⟩⟩,⟨⟨Z300,Z4407,(R Z7669 u88 88),Z300⟩,⟨(R u29 Z1470 29),(R Z5456 u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2397 45),Z6178,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u64 Z3266 64),Z6961,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z574,Z4608,Z574,Z574⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5592 u27 27) u91 91),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2558 113),Z6422,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3533,Z7128,Z3533,Z3533⟩⟩,⟨⟨Z927,Z4978,Z927,Z927⟩,⟨Z1957,(R Z5726 u103 103),Z1957,Z1957⟩,⟨Z2785,Z6578,Z2785,Z2785⟩,⟨Z3767,Z7313,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4207 u27 27) u91 91),(R Z7570 u88 88),(R u65 Z68 65)⟩,⟨(R u20 Z1206 20),Z5263,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2239,Z6035,Z2239,Z2239⟩,⟨(R Z3025 u27 27),(R Z6818 u88 88),(R Z3025 u27 27),(R Z3025 u27 27)⟩⟩,⟨⟨(R u72 Z380 72),Z4464,Z7725,(R u72 Z380 72)⟩,⟨(R u93 Z1492 93),Z5494,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u80 Z2476 80),Z6214,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3323,Z6995,Z3323,Z3323⟩⟩,⟨⟨Z600,Z4687,Z600,Z600⟩,⟨(R Z1789 u36 36),Z5624,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2613 113),(R Z6458 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3614,Z7159,Z3614,Z3614⟩⟩,⟨⟨(R u20 Z991 20),(R (R Z5000 u27 27) u91 91),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1996,(R Z5792 u103 103),Z1996,Z1996⟩,⟨Z2822,Z6620,Z2822,Z2822⟩,⟨Z3830,Z7353,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4313,Z7606,(R u65 Z115 65)⟩,⟨Z1310,Z5302,Z1310,Z1310⟩,⟨(R u45 Z2302 45),Z6072,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 Z3098 124),Z6851,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4498 u27 27) u91 91),Z7776,(R u65 Z446 65)⟩,⟨(R u29 Z1509 29),(R (R (R Z5524 u27 27) u91 91) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2510 113),Z6274,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3375,Z7047,Z3375,Z3375⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),Z4730,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨(R u100 Z1856 100),(R (R (R Z5655 u27 27) u91 91) u103 103),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u49 Z2682 49),Z6494,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3674,Z7216,Z3674,Z3674⟩⟩,⟨⟨(R u20 Z1007 20),(R Z5034 u103 103),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u100 Z2068 100),(R Z5834 u103 103),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2847,Z6668,Z2847,Z2847⟩,⟨Z3880,Z7494,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4076 u27 27) u91 91),Z7517,(R u65 Z21 65)⟩,⟨Z1121,Z5218,Z1121,Z1121⟩,⟨(R u42 Z2145 42),Z5976,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R (R Z2888 u88 88) u128 128),Z6757,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z247,Z4367,(R Z7653 u88 88),Z247⟩,⟨Z1358,Z5439,Z1358,Z1358⟩,⟨(R u109 Z2358 109),Z6132,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3207 u128 128),Z6904,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z551,Z4547,Z551,Z551⟩,⟨(R u93 Z1595 93),(R Z5565 u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2530 49),Z6394,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3463,Z7100,Z3463,Z3463⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4962,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1925,(R (R Z5698 u27 27) u91 91),Z1925,Z1925⟩,⟨Z2773,Z6540,Z2773,Z2773⟩,⟨Z3732,Z7258,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4116,Z7543,(R u1 Z38 1)⟩,⟨Z1172,Z5246,Z1172,Z1172⟩,⟨Z2209,Z6008,Z2209,Z2209⟩,⟨(R u124 Z2973 124),Z6800,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z320,(R (R Z4424 u27 27) u91 91),(R Z7680 u88 88),Z320⟩,⟨(R u29 Z1476 29),Z5462,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2412 109),(R Z6188 u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u64 Z3273 64),Z6965,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨Z581,Z4619,Z581,Z581⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5597 u27 27) u91 91),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2578 49),Z6430,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3547,Z7132,Z3547,Z3547⟩⟩,⟨⟨(R Z932 u84 84),(R Z4983 u103 103),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1969,(R Z5731 u103 103),Z1969,Z1969⟩,⟨Z2795,Z6586,Z2795,Z2795⟩,⟨Z3795,Z7326,Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z87,Z4212,Z7578,Z87⟩,⟨(R u20 Z1214 20),Z5279,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u42 Z2243 42),Z6048,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u124 Z3031 124),(R Z6823 u88 88),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R (R Z4471 u27 27) u91 91),Z7741,(R u80 (R u72 Z388 72) 80)⟩,⟨(R u93 Z1497 93),Z5501,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2491 49),Z6224,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3328,Z7003,Z3328,Z3328⟩⟩,⟨⟨Z606,Z4694,Z606,Z606⟩,⟨(R u100 Z1801 100),(R Z5630 u103 103),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u113 Z2617 113),(R Z6466 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3633,(R Z7176 u88 88),Z3633,Z3633⟩⟩,⟨⟨(R u20 Z995 20),Z5006,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z2003,Z5805,Z2003,Z2003⟩,⟨Z2835,Z6634,Z2835,Z2835⟩,⟨Z3852,Z7370,Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4324 u27 27) u91 91),Z7613,(R u65 Z125 65)⟩,⟨Z1328,Z5308,Z1328,Z1328⟩,⟨(R u109 Z2313 109),Z6080,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u124 Z3103 124) u128 128),Z6860,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R u14 Z460 14),(R (R Z4507 u27 27) u91 91),Z7789,(R u14 Z460 14)⟩,⟨(R u93 Z1530 93),(R (R Z5530 u27 27) u91 91),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2514 113),Z6350,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3385,Z7059,Z3385,Z3385⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4923,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u100 Z1860 100),(R (R Z5661 u27 27) u91 91),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2731,Z6502,Z2731,Z2731⟩,⟨Z3684,Z7221,Z3684,Z3684⟩⟩,⟨⟨(R u93 Z1070 93),Z5045,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u72 Z2072 72),Z5856,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨(R u64 Z2851 64),Z6680,(R u64 Z2851 64),(R u64 Z2851 64)⟩,⟨Z3888,Z7498,Z3888,Z3888⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4080,Z7524,(R u65 Z25 65)⟩,⟨(R Z1142 u88 88),Z5224,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u42 Z2156 42),(R Z5984 u88 88),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R (R Z2892 u88 88) u128 128),Z6768,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z4376 u27 27) u91 91),(R Z7658 u88 88),(R u72 Z276 72)⟩,⟨Z1425,(R (R Z5445 u27 27) u91 91),Z1425,Z1425⟩,⟨(R u45 Z2383 45),Z6140,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u64 Z3216 64),Z6923,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R Z561 u91 91),Z4552,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R Z1627 u16 16),Z5576,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2550 113),Z6406,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3488,(R Z7109 u88 88),Z3488,Z3488⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4967 u27 27) u91 91),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1937,(R (R Z5704 u27 27) u91 91),Z1937,Z1937⟩,⟨Z2777,Z6550,Z2777,Z2777⟩,⟨Z3738,Z7272,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4194,Z7550,(R u1 Z42 1)⟩,⟨(R Z1195 u88 88),(R (R Z5252 u27 27) u91 91),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2223,Z6016,Z2223,Z2223⟩,⟨(R u124 Z2985 124),(R Z6806 u88 88),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R Z325 u8 8),(R Z4439 u103 103),Z7693,(R Z325 u8 8)⟩,⟨(R u93 Z1484 93),Z5476,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2435,Z6199,Z2435,Z2435⟩,⟨(R u64 Z3280 64),(R Z6974 u88 88),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4633 u103 103),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1735 u36 36),Z5603,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2589 49),Z6438,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3561,Z7143,Z3561,Z3561⟩⟩,⟨⟨(R Z962 u27 27),Z4989,(R Z962 u27 27),(R Z962 u27 27)⟩,⟨Z1974,Z5742,Z1974,Z1974⟩,⟨Z2804,Z6604,Z2804,Z2804⟩,⟨Z3813,(R Z7335 u88 88),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4230,Z7589,(R u1 Z91 1)⟩,⟨Z1254,Z5284,Z1254,Z1254⟩,⟨(R (R Z2267 u36 36) u60 60),(R Z6056 u88 88),(R (R Z2267 u36 36) u60 60),(R (R Z2267 u36 36) u60 60)⟩,⟨(R u124 Z3081 124),Z6831,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R (R (R Z4483 u27 27) u91 91) u103 103),Z7750,(R u80 (R u72 Z397 72) 80)⟩,⟨(R u29 Z1501 29),Z5508,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2499 49),(R Z6246 u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3339,Z7012,Z3339,Z3339⟩⟩,⟨⟨Z611,Z4706,Z611,Z611⟩,⟨(R u100 Z1848 100),Z5641,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u124 Z2659 124),(R Z6474 u88 88),(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3642,Z7181,Z3642,Z3642⟩⟩,⟨⟨(R u20 Z999 20),Z5011,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z2038,Z5812,Z2038,Z2038⟩,⟨(R Z2839 u103 103),Z6648,(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3857,Z7378,Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4334,(R Z7635 u88 88),(R u65 Z129 65)⟩,⟨Z1336,Z5420,Z1336,Z1336⟩,⟨(R u109 Z2317 109),Z6088,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6876,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u42 Z475 42),(R (R Z4512 u27 27) u91 91),Z7801,(R u42 Z475 42)⟩,⟨Z1553,Z5537,Z1553,Z1553⟩,⟨(R u113 Z2518 113),Z6358,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3427,(R Z7083 u88 88),Z3427,Z3427⟩⟩,⟨⟨(R Z750 u13 13),Z4928,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u100 Z1864 100),(R (R Z5676 u27 27) u91 91),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2750,Z6510,Z2750,Z2750⟩,⟨Z3691,(R Z7231 u88 88),Z3691,Z3691⟩⟩,⟨⟨(R u93 Z1083 93),Z5050,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u72 Z2076 72),Z5864,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u64 Z2855 64),Z6704,(R u64 Z2855 64),(R u64 Z2855 64)⟩,⟨Z4054,(R Z7504 u88 88),Z4054,Z4054⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4091 u103 103),Z7532,(R u65 Z29 65)⟩,⟨Z1146,Z5233,Z1146,Z1146⟩,⟨(R (R u42 Z2161 42) u46 46),Z5992,(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,⟨(R u113 Z2927 113),Z6774,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u72 Z286 72),Z4386,(R Z7663 u88 88),(R u72 Z286 72)⟩,⟨(R u124 Z1455 124),(R (R Z5450 u27 27) u91 91),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2393 45),Z6152,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R Z3259 u128 128),Z6950,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z567,Z4599,Z567,Z567⟩,⟨Z1659,Z5586,Z1659,Z1659⟩,⟨(R u113 Z2554 113),Z6414,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3501,(R Z7114 u88 88),Z3501,Z3501⟩⟩,⟨⟨Z883,Z4973,Z883,Z883⟩,⟨(R Z1946 u46 46),Z5720,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2781,Z6560,Z2781,Z2781⟩,⟨Z3759,(R Z7308 u88 88),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4199,Z7559,(R u65 Z63 65)⟩,⟨(R Z1199 u88 88),(R (R Z5257 u27 27) u91 91),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2235,Z6024,Z2235,Z2235⟩,⟨Z2999,Z6811,Z2999,Z2999⟩⟩,⟨⟨(R u72 Z334 72),Z4450,Z7708,(R u72 Z334 72)⟩,⟨(R u93 Z1488 93),(R Z5482 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2457 u16 16) u46 46),Z6208,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3317,Z6983,Z3317,Z3317⟩⟩,⟨⟨Z594,(R Z4644 u103 103),Z594,Z594⟩,⟨Z1765,Z5619,Z1765,Z1765⟩,⟨(R u113 Z2603 113),(R Z6450 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3589,Z7149,Z3589,Z3589⟩⟩,⟨⟨(R Z985 u84 84),(R (R (R Z4994 u27 27) u91 91) u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1984,Z5748,Z1984,Z1984⟩,⟨Z2815,Z6612,Z2815,Z2815⟩,⟨Z3821,Z7344,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4247,Z7597,(R u1 Z101 1)⟩,⟨(R u93 Z1299 93),(R Z5291 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u124 Z2278 124),Z6064,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3088 124),Z6843,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4492 u27 27) u91 91),Z7769,(R u1 Z415 1)⟩,⟨(R u29 Z1505 29),Z5516,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2506 113),Z6258,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3355,Z7029,Z3355,Z3355⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4717,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u100 Z1852 100),Z5648,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u100 Z2666 100),(R Z6482 u88 88),(R u100 Z2666 100),(R u100 Z2666 100)⟩,⟨Z3649,Z7204,Z3649,Z3649⟩⟩,⟨⟨(R u20 Z1003 20),Z5027,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z2054 u8 8),(R Z5824 u103 103),(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z2843,Z6660,Z2843,Z2843⟩,⟨Z3874,Z7490,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4347,(R Z7639 u88 88),(R (R Z163 u8 8) u36 36)⟩,⟨Z1347,Z5427,Z1347,Z1347⟩,⟨(R u109 Z2321 109),Z6106,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6890,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),(R Z4524 u103 103),Z7810,(R (R Z508 u78 78) u106 106)⟩,⟨(R u29 Z1567 29),(R Z5551 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2522,Z6374,Z2522,Z2522⟩,⟨Z3451,Z7088,Z3451,Z3451⟩⟩,⟨⟨(R u80 Z809 80),Z4936,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u100 Z1868 100),(R (R (R Z5682 u27 27) u91 91) u103 103),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2762,Z6518,Z2762,Z2762⟩,⟨Z3708,Z7240,Z3708,Z3708⟩⟩,⟨⟨Z1108,Z5208,Z1108,Z1108⟩,⟨(R u45 (R u42 Z2090 42) 45),Z5875,(R u45 (R u42 Z2090 42) 45),(R u45 (R u42 Z2090 42) 45)⟩,⟨Z2859,Z6742,Z2859,Z2859⟩,⟨Z4063,(R Z7508 u88 88),Z4063,Z4063⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31372 ok31372)
