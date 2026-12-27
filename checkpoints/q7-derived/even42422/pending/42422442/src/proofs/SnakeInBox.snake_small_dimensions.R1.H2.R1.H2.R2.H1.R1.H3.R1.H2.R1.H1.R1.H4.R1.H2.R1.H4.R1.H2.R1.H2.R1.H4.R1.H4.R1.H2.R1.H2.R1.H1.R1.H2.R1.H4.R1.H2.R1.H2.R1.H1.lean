import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s35805 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13872483031964266987576) (lf 9076897092324469669996) (lf 57349)) (node (lf 1302559) (lf 878288799225069596) (lf 1302559) (lf 1302559)) (node (lf 4362575925) (lf 963886878691082324) (lf 4362575925) (lf 4362575925)) (node (lf 8389369941) (lf 1098963530625744908) (lf 8389369941) (lf 8389369941))) (node (node (lf 13355901063) (lf 3391773) (lf 13355901063) (lf 13355901063)) (node (lf 8486322021408760414342) (lf 116559508168788) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 11953940561512599404548) (lf 9297942726354516951070) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 8929278100447367282850) (lf 1098968479434702884) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 43433863667727) (lf 3408193) (lf 43433863667727) (lf 43433863667727)) (node (lf 91277957943849737030778894) (lf 1080969471201927232) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 52232238784583) (lf 8265096202707324796972) (lf 52232238784583) (lf 52232238784583)) (node (lf 59930564993069) (lf 1044953871208480856) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 47832447049751) (lf 3195245) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730989123407855654) (lf 1008893188150919198) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426780905495) (lf 1080969471202017344) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507124990184) (lf 135247849455648) (lf 132507124990184) (lf 132507124990184)))) (node (node (node (lf 1597575) (lf 16510730462) (lf 1597575) (lf 1597575)) (node (lf 1297071879269629980) (lf 85767142006812) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 12684992669) (lf 7526983236581629083676) (lf 12684992669) (lf 12684992669)) (node (lf 1826911) (lf 747682760227078164) (lf 1826911) (lf 1826911))) (node (node (lf 11342520453) (lf 3195173) (lf 11342520453) (lf 11342520453)) (node (lf 1044936279962452104) (lf 963864884029186092) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 14564253893) (lf 8265105202209998159902) (lf 14564253893) (lf 14564253893)) (node (lf 16443613413) (lf 108862053597232) (lf 16443613413) (lf 16443613413))) (node (node (lf 1147016) (lf 3391821) (lf 1147016) (lf 1147016)) (node (lf 62126769446957) (lf 116553870327875) (lf 62126769446957) (lf 62126769446957)) (node (lf 5839167571) (lf 8265060175009817395246) (lf 5839167571) (lf 5839167571)) (node (lf 139104396091621) (lf 738665111048454152) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 118209782145171) (lf 3416479) (lf 118209782145171) (lf 118209782145171)) (node (lf 135801968320663) (lf 94568201175084) (lf 135801968320663) (lf 135801968320663)) (node (lf 8191327264458147414166) (lf 9298167931624653324364) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7852679221) (lf 1108015258624950304) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 4630683653) (lf 4630683653)) (node (lf 99517413531813) (lf 819744752982736926) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819292319) (lf 7084369465202851627036) (lf 12819292319) (lf 12819292319)) (node (lf 6510321697) (lf 85222218137622) (lf 6510321697) (lf 6510321697))) (node (node (lf 13624270987) (lf 3408175) (lf 13624270987) (lf 13624270987)) (node (lf 59926672416781) (lf 1008901980485607470) (lf 59926672416781) (lf 59926672416781)) (node (lf 5302231115) (lf 954868685393788992) (lf 5302231115) (lf 5302231115)) (node (lf 16040927463) (lf 1062950677531951160) (lf 16040927463) (lf 16040927463))) (node (node (lf 46731190509573) (lf 3391829) (lf 46731190509573) (lf 46731190509573)) (node (lf 64324987412517) (lf 1080987066810892384) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327672045589) (lf 9298023803242437673012) (lf 64327672045589) (lf 64327672045589)) (node (lf 1957999) (lf 1107963581577822222) (lf 1957999) (lf 1957999))) (node (node (lf 119307280490633) (lf 95667712540707) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115288719529) (lf 918833290231250996) (lf 106115288719529) (lf 106115288719529)) (node (lf 14564384921) (lf 698136016694919176) (lf 14564384921) (lf 14564384921)) (node (lf 1135041812513980596) (lf 8707836070477622345764) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 2617319431) (lf 3440907) (lf 2617319431) (lf 2617319431)) (node (lf 56628540203047) (lf 1134996726899245086) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953567420) (lf 8265105201110486532124) (lf 12953567420) (lf 12953567420)) (node (lf 843843) (lf 134148203479067) (lf 843843) (lf 843843))) (node (node (lf 10537246853) (lf 3408183) (lf 10537246853) (lf 10537246853)) (node (lf 1062952877763674252) (lf 1008906378532118582) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100344237589254090412032012) (lf 1135039058768003184) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132506789388457) (lf 972886381565771846) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 117108257235077) (lf 3473755) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702322458773) (lf 85772108152860) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510330671253) (lf 1008906378532208694) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129856946225) (lf 972859988789952534) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1269899) (lf 116558433779779) (lf 1269899) (lf 1269899)) (node (lf 417819) (lf 954868684320047168) (lf 417819) (lf 417819)) (node (lf 1810643) (lf 1098963530357309448) (lf 1810643) (lf 1810643)) (node (lf 7986913337) (lf 8560181070686570725444) (lf 7986913337) (lf 7986913337))))) (node (node (node (node (lf 548869) (lf 2072701) (lf 548869) (lf 548869)) (node (lf 86441664369572614550798350) (lf 774704902311346204) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4094074909) (lf 1008923974476496982) (lf 4094074909) (lf 4094074909)) (node (lf 8389369885) (lf 747682759824424974) (lf 8389369885) (lf 8389369885))) (node (node (lf 145136138895364) (lf 3522845) (lf 145136138895364) (lf 145136138895364)) (node (lf 128104447402149) (lf 123158389915744) (lf 128104447402149) (lf 128104447402149)) (node (lf 14295801989) (lf 8264961087021922041886) (lf 14295801989) (lf 14295801989)) (node (lf 7047258181) (lf 882796796832153638) (lf 7047258181) (lf 7047258181))) (node (node (lf 10671480971) (lf 3195205) (lf 10671480971) (lf 10671480971)) (node (lf 105015105872015) (lf 1135014321366990912) (lf 105015105872015) (lf 105015105872015)) (node (lf 61028197523471) (lf 7084360467899201519662) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727060930605) (lf 1071984265065775208) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10256777044238822162438) (lf 3309935) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 93696104730988573316399126) (lf 98967322034228) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103367511405016791359471638) (lf 8855392024062220468288) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16175186152) (lf 891820483057057824) (lf 16175186152) (lf 16175186152)))) (node (node (node (lf 1335443) (lf 135255903944894) (lf 1335443) (lf 1335443)) (node (lf 303139) (lf 1008892084880695324) (lf 303139) (lf 303139)) (node (lf 1564735) (lf 774711505353801756) (lf 1564735) (lf 1564735)) (node (lf 6376054863) (lf 882790749048438804) (lf 6376054863) (lf 6376054863))) (node (node (lf 11342520453) (lf 3162407) (lf 11342520453) (lf 11342520453)) (node (lf 11745468587) (lf 1135001675037114412) (lf 11745468587) (lf 11745468587)) (node (lf 14564253833) (lf 1008900885806055468) (lf 14564253833) (lf 14564253833)) (node (lf 16443547813) (lf 129752774836272) (lf 16443547813) (lf 16443547813))) (node (node (lf 82814444134824463330082835) (lf 3539277) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1369155863667154988) (lf 131954482479182) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 16309199059) (lf 8265105211006091182126) (lf 16309199059) (lf 16309199059)) (node (lf 139104396091565) (lf 1107962482066194444) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 6715326495144419672198) (lf 3539325) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076626847213796245654) (lf 1080958478770372652) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798001593970114710) (lf 1135030259721961550) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566517) (lf 90165322580004) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 11074084997) (lf 3449251) (lf 11074084997) (lf 11074084997)) (node (lf 125906229469349) (lf 878307491057238046) (lf 125906229469349) (lf 125906229469349)) (node (lf 1564831) (lf 864776895597117468) (lf 1564831) (lf 1564831)) (node (lf 6510223393) (lf 90170355646496) (lf 6510223393) (lf 6510223393))) (node (node (lf 42333143932939) (lf 3522863) (lf 42333143932939) (lf 42333143932939)) (node (lf 90673421238059478307651620) (lf 864790088998453300) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758980235) (lf 954875282463555660) (lf 13758980235) (lf 13758980235)) (node (lf 16577847527) (lf 891820486613844036) (lf 16577847527) (lf 16577847527))) (node (node (lf 10182981059645083369476) (lf 3539285) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 93091568025198314593337380) (lf 1135030259721961539) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974726248130400632852) (lf 8265105214304626065460) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13503521126143666995278) (lf 9076861011850404134926) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 972861642219094152) (lf 98966247596084) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115288703129) (lf 1008905282778824756) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101272217) (lf 738675560167014408) (lf 15101272217) (lf 15101272217)) (node (lf 2023543) (lf 1098969576328790054) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4764852231) (lf 3195149) (lf 4764852231) (lf 4764852231)) (node (lf 88859811120685952352403462) (lf 107213927809068) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 581699) (lf 9298239962830412316700) (lf 581699) (lf 581699)) (node (lf 1990885) (lf 747687708499165220) (lf 1990885) (lf 1990885))) (node (node (lf 13758603405) (lf 3522871) (lf 13758603405) (lf 13758603405)) (node (lf 26941189349415) (lf 918841539252813888) (lf 26941189349415) (lf 26941189349415)) (node (lf 112713566560397) (lf 8264952087519248678956) (lf 112713566560397) (lf 112713566560397)) (node (lf 1925227) (lf 1062958374113345606) (lf 1925227) (lf 1925227))) (node (node (lf 117110136348821) (lf 3375457) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002839869819446395028) (lf 1080949682677350428) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8117540287063797563540) (lf 8855446061760190873654) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7584211025) (lf 7969822184643240591382) (lf 7584211025) (lf 7584211025))) (node (node (lf 33537319477261) (lf 117660831645782) (lf 33537319477261) (lf 33537319477261)) (node (lf 1564861) (lf 1135012669415194688) (lf 1564861) (lf 1564861)) (node (lf 1827019) (lf 85221546655756) (lf 1827019) (lf 1827019)) (node (lf 7986815065) (lf 1098987168514834502) (lf 7986815065) (lf 7986815065))))) (node (node (node (node (lf 1106053) (lf 139104597410012) (lf 1106053) (lf 1106053)) (node (lf 855771350710796430) (lf 810733699330375708) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8389107741) (lf 1135030261601239136) (lf 8389107741) (lf 8389107741)) (node (lf 15101304989) (lf 882783600545136654) (lf 15101304989) (lf 15101304989))) (node (node (lf 17716813830) (lf 3473695) (lf 17716813830) (lf 17716813830)) (node (lf 101716168319113) (lf 878297596391964716) (lf 101716168319113) (lf 101716168319113)) (node (lf 1630279) (lf 7896071241543333707806) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 1044926383417786406) (lf 7315693605) (lf 7315693605))) (node (node (lf 11745353871) (lf 3342661) (lf 11745353871) (lf 11745353871)) (node (lf 855780147877691534) (lf 963882476215304259) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100949364644899552838074382) (lf 8264961095818015064110) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68726792233005) (lf 1099008061853302892) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 87421443301511) (lf 3506547) (lf 87421443301511) (lf 87421443301511)) (node (lf 101717107859607) (lf 116559508078676) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610110881991) (lf 9298122889031309770816) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577896691) (lf 1107994367903711264) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 872488965) (lf 8389402689) (lf 872488965) (lf 872488965)) (node (lf 1400995) (lf 1080949679992627228) (lf 1400995) (lf 1400995)) (node (lf 4228309039) (lf 1080956280015552540) (lf 4228309039) (lf 4228309039)) (node (lf 1843423) (lf 1044920335634071572) (lf 1843423) (lf 1843423))) (node (node (lf 11342651529) (lf 3326247) (lf 11342651529) (lf 11342651529)) (node (lf 15772016811) (lf 864786796906020910) (lf 15772016811) (lf 15772016811)) (node (lf 15637979273) (lf 1135002774884286510) (lf 15637979273) (lf 15637979273)) (node (lf 7986815079) (lf 134148203610139) (lf 7986815079) (lf 7986815079))) (node (node (lf 12013723795) (lf 3457359) (lf 12013723795) (lf 12013723795)) (node (lf 12282405043) (lf 963886874261880899) (lf 12282405043) (lf 12282405043)) (node (lf 8929188018558074372242) (lf 7084369478396991160372) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 130307497500845) (lf 972854491231944716) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7896026205551489900678) (lf 107212853936156) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 35737953558581) (lf 918829991696367662) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510288983) (lf 8855446079352376918102) (lf 6510288983) (lf 6510288983)) (node (lf 139104664576213) (lf 882795692287361060) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 13221601413) (lf 3178761) (lf 13221601413) (lf 13221601413)) (node (lf 125905692565637) (lf 86866653634590) (lf 125905692565637) (lf 125905692565637)) (node (lf 35737953509409) (lf 8855301932278463594524) (lf 35737953509409) (lf 35737953509409)) (node (lf 123709958095064) (lf 107762541953056) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 9887797112474035109892) (lf 3309873) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 130303739125925) (lf 954870335466537012) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388921925) (lf 1135019267558703180) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577781927) (lf 972885279906660420) (lf 16577781927) (lf 16577781927))) (node (node (lf 117108257235091) (lf 3473751) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702591025331) (lf 711654513232298012) (lf 134702591025331) (lf 134702591025331)) (node (lf 134704738771155) (lf 7527136373262611120182) (lf 134704738771155) (lf 134704738771155)) (node (lf 16175194343) (lf 738671708118220820) (lf 16175194343) (lf 16175194343))) (node (node (lf 1269787) (lf 105564056256576) (lf 1269787) (lf 1269787)) (node (lf 864792845495992472) (lf 918834389742878774) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1007709) (lf 828747552714588168) (lf 1007709) (lf 1007709)) (node (lf 16577880279) (lf 129749620490288) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 9597689991) (lf 3358995) (lf 9597689991) (lf 9597689991)) (node (lf 100616656707719) (lf 98967322124340) (lf 100616656707719) (lf 100616656707719)) (node (lf 1630403) (lf 918826693564137502) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 891802896575283236) (lf 1990887) (lf 1990887))) (node (node (lf 112711552835717) (lf 3359035) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941189316623) (lf 954868685058244672) (lf 26941189316623) (lf 26941189316623)) (node (lf 130305886822541) (lf 7822284272944942678060) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040960235) (lf 1098987168984891462) (lf 16040960235) (lf 16040960235))) (node (node (lf 7822230220957885309074) (lf 3195235) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 31339772796967) (lf 783713206781984798) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002018649834291348) (lf 7822338327135587500096) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7584194641) (lf 9003083047152732979222) (lf 7584194641) (lf 7584194641))) (node (node (lf 85837127663780156267462668) (lf 131952335323248) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564851) (lf 1008918476918358092) (lf 1564851) (lf 1564851)) (node (lf 1663131) (lf 828747552983023628) (lf 1663131) (lf 1663131)) (node (lf 958521) (lf 1071984262045827152) (lf 958521) (lf 958521))))) (node (node (node (node (lf 1597573) (lf 1139544861982818492) (lf 1597573) (lf 1597573)) (node (lf 35736342749213) (lf 878307490923020316) (lf 35736342749213) (lf 35736342749213)) (node (lf 16980123837) (lf 6420178592157042720796) (lf 16980123837) (lf 16980123837)) (node (lf 16980353229) (lf 1062934733740933134) (lf 16980353229) (lf 16980353229))) (node (node (lf 1122439) (lf 3244321) (lf 1122439) (lf 1122439)) (node (lf 828755251310133384) (lf 918828892922937388) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12027736546106338197510) (lf 8265060166213724373022) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906709733) (lf 1107976778201088038) (lf 15906709733) (lf 15906709733))) (node (node (lf 9530605704) (lf 3260743) (lf 9530605704) (lf 9530605704)) (node (lf 1071961176664227982) (lf 1080976073842098252) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62128917192781) (lf 7896071250339426730030) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057873069) (lf 1099009161364930670) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 118207768879239) (lf 3187075) (lf 118207768879239) (lf 118207768879239)) (node (lf 135801968418983) (lf 138549740634236) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804250415255) (lf 8265096220299510841420) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577880243) (lf 135247849717792) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1409392645) (lf 7584096321) (lf 1409392645) (lf 1409392645)) (node (lf 55528894341157) (lf 1135014318951071772) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575599) (lf 7084333436405832597532) (lf 12953575599) (lf 12953575599)) (node (lf 1826975) (lf 85222217875478) (lf 1826975) (lf 1826975))) (node (node (lf 9597722763) (lf 3457325) (lf 9597722763) (lf 9597722763)) (node (lf 24741897609229) (lf 95668451000366) (lf 24741897609229) (lf 24741897609229)) (node (lf 127556637982856) (lf 1080962877890625588) (lf 127556637982856) (lf 127556637982856)) (node (lf 7449927719) (lf 882806692436803640) (lf 7449927719) (lf 7449927719))) (node (node (lf 29139004465171) (lf 3211601) (lf 29139004465171) (lf 29139004465171)) (node (lf 16308953267) (lf 1135023662652096579) (lf 16308953267) (lf 16308953267)) (node (lf 64327135158293) (lf 7822284277342989189172) (lf 64327135158293) (lf 64327135158293)) (node (lf 8855504637150434525356) (lf 1098955282677628940) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 119307280507029) (lf 11275624600) (lf 119307280507029) (lf 119307280507029)) (node (lf 1405158271937331252) (lf 1080959578282000430) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 14564384981) (lf 10402881584) (lf 14564384981) (lf 14564384981)) (node (lf 139104664461493) (lf 1062939679261327396) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 7231862348606289805445) (lf 3293449) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8412526037914533249156) (lf 1008893184392323102) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 96716463925156082222497824) (lf 9298077833243826683932) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 843877) (lf 108859906113568) (lf 843877) (lf 843877))) (node (node (lf 11610988683) (lf 3473717) (lf 11610988683) (lf 11610988683)) (node (lf 130303739076749) (lf 1135006070465912884) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 1008922876038611028) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175145191) (lf 1071964473856475204) (lf 16175145191) (lf 16175145191))) (node (node (lf 86321931657349) (lf 3277145) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702591025317) (lf 810733705034629148) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510599237781) (lf 8265006136212335362102) (lf 121510599237781) (lf 121510599237781)) (node (lf 16040911023) (lf 1098959680724140052) (lf 16040911023) (lf 16040911023))) (node (node (lf 221195) (lf 112163273506892) (lf 221195) (lf 221195)) (node (lf 499755) (lf 1080963976328511542) (lf 499755) (lf 499755)) (node (lf 1007699) (lf 972862740790706184) (lf 1007699) (lf 1007699)) (node (lf 16577650871) (lf 1108015258624950320) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 10134610055) (lf 3277077) (lf 10134610055) (lf 10134610055)) (node (lf 127005875298439) (lf 112161461657676) (lf 127005875298439) (lf 127005875298439)) (node (lf 55531042086981) (lf 7084324430306089467934) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925315) (lf 972867689868099620) (lf 1925315) (lf 1925315))) (node (node (lf 25840603750411) (lf 3506491) (lf 25840603750411) (lf 25840603750411)) (node (lf 34637770711055) (lf 1008911880586788928) (lf 34637770711055) (lf 34637770711055)) (node (lf 1062970472097464460) (lf 9298023798844391161900) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040943787) (lf 129752774836304) (lf 16040943787) (lf 16040943787))) (node (node (lf 1237015) (lf 3211625) (lf 1237015) (lf 1237015)) (node (lf 30239992635415) (lf 918821195603345438) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426915254343) (lf 9298077853035035983936) (lf 65426915254343) (lf 65426915254343)) (node (lf 7584161841) (lf 1107976775717404704) (lf 7584161841) (lf 7584161841))) (node (node (lf 990878240020267148) (lf 138548666662979) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1466523) (lf 117657945423950) (lf 1466523) (lf 1466523)) (node (lf 6510321741) (lf 972862741059141644) (lf 6510321741) (lf 6510321741)) (node (lf 860249) (lf 1099009158747635792) (lf 860249) (lf 860249)))))) (node (node (node (node (node (lf 90117) (lf 1024123) (lf 90117) (lf 90117)) (node (lf 18144022421519) (lf 92369916755996) (lf 18144022421519) (lf 18144022421519)) (node (lf 4362575917) (lf 1008922874964869204) (lf 4362575917) (lf 4362575917)) (node (lf 6241820701) (lf 698139315632504846) (lf 6241820701) (lf 6241820701))) (node (node (lf 13356032135) (lf 3440925) (lf 13356032135) (lf 13356032135)) (node (lf 8486322024707295297670) (lf 117659019796566) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11953940565910645915652) (lf 7084360459103108497438) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1876069) (lf 1107975678689460260) (lf 1876069) (lf 1876069))) (node (node (lf 9961448981879698046982) (lf 3506497) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 96218744414351) (lf 1080971125838446656) (lf 96218744414351) (lf 96218744414351)) (node (lf 61028331806791) (lf 8265105209906579554348) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129722662989) (lf 1062968269717995608) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 47832446984199) (lf 3162479) (lf 47832446984199) (lf 47832446984199)) (node (lf 93696104730989123407855638) (lf 1080950782188978206) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151174) (lf 1135012667535769664) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507124990184) (lf 972878680487821344) (lf 132507124990184) (lf 132507124990184)))) (node (node (node (lf 1204363) (lf 16510730430) (lf 1204363) (lf 1204363)) (node (lf 1297089471455674396) (lf 107212853329948) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 16980091053) (lf 7895918118056491204636) (lf 16980091053) (lf 16980091053)) (node (lf 6510338135) (lf 85222083657748) (lf 6510338135) (lf 6510338135))) (node (node (lf 1122437) (lf 3260709) (lf 1122437) (lf 1122437)) (node (lf 1400875) (lf 1008900880973979692) (lf 1400875) (lf 1400875)) (node (lf 15637995717) (lf 8855446048566051340318) (lf 15637995717) (lf 15637995717)) (node (lf 15906676933) (lf 10402529328) (lf 15906676933) (lf 15906676933))) (node (node (lf 1204243) (lf 3440973) (lf 1204243) (lf 1204243)) (node (lf 1369129474381430828) (lf 123156241842254) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 7718215763) (lf 1008901980485697582) (lf 7718215763) (lf 7718215763)) (node (lf 132507057823949) (lf 1098953083654111240) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 100615985488007) (lf 3441021) (lf 100615985488007) (lf 100615985488007)) (node (lf 7010591510958326464662) (lf 954857689203769388) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571222) (lf 1008922871206674510) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727329415253) (lf 1108016358136594464) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 4630814725) (lf 3293443) (lf 4630814725) (lf 4630814725)) (node (lf 95119098552453) (lf 864777994168983582) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564855) (lf 8264961085922410414108) (lf 1564855) (lf 1564855)) (node (lf 6510288977) (lf 82471627128854) (lf 6510288977) (lf 6510288977))) (node (node (lf 7453250302387237781643) (lf 3440943) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538124849165) (lf 1135002774548742190) (lf 33538124849165) (lf 33538124849165)) (node (lf 5167996939) (lf 1008911880922333248) (lf 5167996939) (lf 5167996939)) (node (lf 16577798375) (lf 1071957876786708536) (lf 16577798375) (lf 16577798375))) (node (node (lf 46732801187861) (lf 3424597) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339638464533) (lf 1080987063388209219) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135043605) (lf 8265060178308352278580) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856700463) (lf 738668409583337486) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 119309428007061) (lf 95668451606574) (lf 119309428007061) (lf 119309428007061)) (node (lf 106115288719513) (lf 98966247686196) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101272277) (lf 698139315229851656) (lf 15101272277) (lf 15101272277)) (node (lf 1135041812513849524) (lf 9076861023945032040484) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 4764803079) (lf 3457291) (lf 4764803079) (lf 4764803079)) (node (lf 10846928735012479320070) (lf 1134993975838007326) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12953567416) (lf 9298122869240100470812) (lf 12953567416) (lf 12953567416)) (node (lf 106994141370981130044981282) (lf 135247849324571) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11610988677) (lf 3424567) (lf 11610988677) (lf 11610988677)) (node (lf 8707709974640019669132) (lf 1135007172595253302) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947084) (lf 783720898397323308) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638241449) (lf 972886379418288198) (lf 15638241449) (lf 15638241449))) (node (node (lf 117110136316053) (lf 3490139) (lf 117110136316053) (lf 117110136316053)) (node (lf 6936804533563976614036) (lf 954848893110747164) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134705007206549) (lf 8265096208204882935862) (lf 134705007206549) (lf 134705007206549)) (node (lf 7584211049) (lf 1107967979624333334) (lf 7584211049) (lf 7584211049))) (node (node (lf 1286173) (lf 116561320018004) (lf 1286173) (lf 1286173)) (node (lf 1007667) (lf 963875883574804544) (lf 1007667) (lf 1007667)) (node (lf 1810635) (lf 1107970729612066824) (lf 1810635) (lf 1810635)) (node (lf 974953) (lf 9002902928456405270596) (lf 974953) (lf 974953))))) (node (node (node (node (lf 90119) (lf 114852565098911132447113276) (lf 90119) (lf 90119)) (node (lf 86441664369572064459407374) (lf 783715955829489692) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8389107765) (lf 1080981568514555990) (lf 8389107765) (lf 8389107765)) (node (lf 15101305045) (lf 85221681004558) (lf 15101305045) (lf 15101305045))) (node (node (lf 145136138895364) (lf 3359007) (lf 145136138895364) (lf 145136138895364)) (node (lf 101716168335497) (lf 138549740724348) (lf 101716168335497) (lf 101716168335497)) (node (lf 125908377247941) (lf 7527136360068471586846) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258149) (lf 891803996086911014) (lf 7047258149) (lf 7047258149))) (node (node (lf 11745222795) (lf 3227973) (lf 11745222795) (lf 11745222795)) (node (lf 131404458746023) (lf 112161125417036) (lf 131404458746023) (lf 131404458746023)) (node (lf 100949364644900102929465414) (lf 8264952088618760306734) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129722466349) (lf 1099005862830047336) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 87421443301523) (lf 3482023) (lf 87421443301523) (lf 87421443301523)) (node (lf 101717107957927) (lf 105564391800896) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038389123694614) (lf 9298113881832055013440) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16175169768) (lf 107757508788256) (lf 16175169768) (lf 16175169768)))) (node (node (node (lf 1597587) (lf 1024113) (lf 1597587) (lf 1597587)) (node (lf 319523) (lf 1008895937198424092) (lf 319523) (lf 319523)) (node (lf 4362592311) (lf 864783497901375516) (lf 4362592311) (lf 4362592311)) (node (lf 6376054815) (lf 882786899080019988) (lf 6376054815) (lf 6376054815))) (node (node (lf 11342651529) (lf 3211559) (lf 11342651529) (lf 11342651529)) (node (lf 11611234443) (lf 1135001672419401772) (lf 11611234443) (lf 11611234443)) (node (lf 15637995657) (lf 1135001675372658732) (lf 15637995657) (lf 15637995657)) (node (lf 15369543845) (lf 129750627352624) (lf 15369543845) (lf 15369543845))) (node (node (lf 10134659219) (lf 3359055) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 138549404860494) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 9298122879135705120814) (lf 14295916691) (lf 14295916691)) (node (lf 132507057627309) (lf 738667310071709708) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7895918115861830975622) (lf 3383707) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653869361651826838) (lf 1135001674298916908) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 8265105231896812109908) (lf 1777753) (lf 1777753)) (node (lf 7852564533) (lf 972867685371478052) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 13221568645) (lf 3482023) (lf 13221568645) (lf 13221568645)) (node (lf 125905424130181) (lf 918821190502998046) (lf 125905424130181) (lf 125905424130181)) (node (lf 1581121) (lf 7822284264148849655836) (lf 1581121) (lf 1581121)) (node (lf 106389051217826615441096736) (lf 91269867290656) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 42333143932933) (lf 3178801) (lf 42333143932933) (lf 42333143932933)) (node (lf 90673421238059478307651596) (lf 918833285130903604) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15772246155) (lf 963882481718313036) (lf 15772246155) (lf 15772246155)) (node (lf 16040911047) (lf 107762542051396) (lf 16040911047) (lf 16040911047))) (node (node (lf 10182981059645553156100) (lf 3359063) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 93091568025198314593337364) (lf 1135039058432458864) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974708232082422267924) (lf 8855446060660679245876) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 110620845065368920025317422) (lf 972858889278324756) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 972878684850667668) (lf 100066498117686) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 101716973658265) (lf 1080962876816883764) (lf 101716973658265) (lf 101716973658265)) (node (lf 1008925627905638552) (lf 747682759421771784) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 7986896951) (lf 9076861025044543668262) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 2617434119) (lf 3244301) (lf 2617434119) (lf 2617434119)) (node (lf 100617059377319) (lf 95668787241006) (lf 100617059377319) (lf 100617059377319)) (node (lf 614467) (lf 774711505488019486) (lf 614467) (lf 614467)) (node (lf 1876163) (lf 90170355744804) (lf 1876163) (lf 1876163))) (node (node (lf 13758734477) (lf 3211577) (lf 13758734477) (lf 13758734477)) (node (lf 26941189349391) (lf 105564055650368) (lf 26941189349391) (lf 26941189349391)) (node (lf 130305886871693) (lf 7084369473998944649260) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449976939) (lf 1071965573368102982) (lf 7449976939) (lf 7449976939))) (node (node (lf 117110136283269) (lf 3408225) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002857884217955877012) (lf 1134992878205894684) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834406036) (lf 9298167919530025418806) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7584210993) (lf 9076626829067826954262) (lf 7584210993) (lf 7584210993))) (node (node (lf 51129505521677) (lf 123156242301024) (lf 51129505521677) (lf 51129505521677)) (node (lf 1548467) (lf 112160387219532) (lf 1548467) (lf 1548467)) (node (lf 1826971) (lf 738675560435449868) (lf 1826971) (lf 1826971)) (node (lf 7986815033) (lf 9076861042636729712710) (lf 7986815033) (lf 7986815033))))) (node (node (node (node (lf 1138821) (lf 139104597409980) (lf 1138821) (lf 1138821)) (node (lf 999886538786652302) (lf 819740898585133084) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953559221) (lf 1135039057694261360) (lf 12953559221) (lf 12953559221)) (node (lf 14832804045) (lf 891797947900542990) (lf 14832804045) (lf 14832804045))) (node (node (lf 17716813828) (lf 3490079) (lf 17716813828) (lf 17716813828)) (node (lf 128105521160357) (lf 864785697394393132) (lf 128105521160357) (lf 128105521160357)) (node (lf 56630687948871) (lf 8265006123018195828766) (lf 56630687948871) (lf 56630687948871)) (node (lf 7852564549) (lf 1062940781927301158) (lf 7852564549) (lf 7852564549))) (node (node (lf 783713206178758790) (lf 3162439) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1071961176664260774) (lf 1008918473160097859) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53331750412365) (lf 9297978763947629002798) (lf 53331750412365) (lf 53331750412365)) (node (lf 110016824881924623630630988) (lf 1108015258624950299) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 100615985504407) (lf 3252619) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802102669479) (lf 117659019706454) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610110881943) (lf 8855446067257749012544) (lf 122610110881943) (lf 122610110881943)) (node (lf 16443662547) (lf 118753162035232) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 1409359877) (lf 925793) (lf 1409359877) (lf 1409359877)) (node (lf 1466531) (lf 1080971123422527516) (lf 1466531) (lf 1466531)) (node (lf 4228309023) (lf 1134999475544096796) (lf 4228309023) (lf 4228309023)) (node (lf 15101321375) (lf 1062934734143586324) (lf 15101321375) (lf 15101321375))) (node (node (lf 1138699) (lf 3375405) (lf 1138699) (lf 1138699)) (node (lf 8633859947400709554314) (lf 864786790463569966) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15638143113) (lf 918833291304992820) (lf 15638143113) (lf 15638143113)) (node (lf 7047274567) (lf 134150821412912) (lf 7047274567) (lf 7047274567))) (node (node (lf 14161207443) (lf 3490127) (lf 14161207443) (lf 14161207443)) (node (lf 12148170899) (lf 1008922871206674499) (lf 12148170899) (lf 12148170899)) (node (lf 1744981) (lf 8264961099116549947444) (lf 1744981) (lf 1744981)) (node (lf 139104127393965) (lf 1098955282677366796) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7896026205551422750854) (lf 89620802109470) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3825655861) (lf 95667712802862) (lf 3825655861) (lf 3825655861)) (node (lf 6510288981) (lf 9298167937122211463254) (lf 6510288981) (lf 6510288981)) (node (lf 139104664576181) (lf 891802891542118436) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 11074183301) (lf 3211529) (lf 11074183301) (lf 11074183301)) (node (lf 6641602578041397330052) (lf 107212987547678) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362543153) (lf 9298023790048298139676) (lf 4362543153) (lf 4362543153)) (node (lf 15101313244) (lf 107760394469408) (lf 15101313244) (lf 15101313244))) (node (node (lf 9887797121270128132100) (lf 3375413) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 130303739125901) (lf 1008905279020490804) (lf 130303739125901) (lf 130303739125901)) (node (lf 42336231399437) (lf 117659019165774) (lf 42336231399437) (lf 42336231399437)) (node (lf 15503777959) (lf 1044942876092203076) (lf 15503777959) (lf 15503777959))) (node (node (lf 99516339626131) (lf 3490135) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702322573477) (lf 92369446961180) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311307530389) (lf 864791189248278582) (lf 119311307530389) (lf 119311307530389)) (node (lf 132507192058031) (lf 8707691946493453205524) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 237595) (lf 105563317362752) (lf 237595) (lf 237595)) (node (lf 833265998702641304) (lf 100065759313974) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 761883) (lf 882790748243132424) (lf 761883) (lf 761883)) (node (lf 16577880247) (lf 130849266335792) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 10134560903) (lf 3490067) (lf 10134560903) (lf 10134560903)) (node (lf 127005875314855) (lf 100066833752118) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663171) (lf 1008898686111711262) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 90165322481691) (lf 1892547) (lf 1892547))) (node (node (lf 112711552966797) (lf 3391803) (lf 112711552966797) (lf 112711552966797)) (node (lf 61026184060967) (lf 954868679756505152) (lf 61026184060967) (lf 61026184060967)) (node (lf 1062970472097464516) (lf 7896071249239915102252) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 15906726091) (lf 1107994370387132486) (lf 15906726091) (lf 15906726091))) (node (node (lf 7822230218758660702340) (lf 3309923) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 34638441930791) (lf 810734804546256926) (lf 34638441930791) (lf 34638441930791)) (node (lf 1761367) (lf 7896125303430559924288) (lf 1761367) (lf 1761367)) (node (lf 7584194609) (lf 90165322481696) (lf 7584194609) (lf 7584194609))) (node (node (lf 103914386137229) (lf 131951596798019) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564843) (lf 1080976070956417100) (lf 1564843) (lf 1564843)) (node (lf 999920077649821850) (lf 882790748511567884) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 7852597337) (lf 1071986461069115472) (lf 7852597337) (lf 7852597337))))) (node (node (node (node (lf 1138823) (lf 16577847519) (lf 1138823) (lf 1138823)) (node (lf 53328528793629) (lf 918820090991370268) (lf 53328528793629) (lf 53328528793629)) (node (lf 12685058221) (lf 6641539521041959993372) (lf 12685058221) (lf 12685058221)) (node (lf 14832738461) (lf 1071941932995690510) (lf 14832738461) (lf 14832738461))) (node (node (lf 92919001325703) (lf 3277089) (lf 92919001325703) (lf 92919001325703)) (node (lf 1044936279962468516) (lf 918841537910636588) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12027736550504384708614) (lf 1008893184392675358) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443580645) (lf 101165472088112) (lf 16443580645) (lf 16443580645))) (node (node (lf 9530605704) (lf 3293511) (lf 9530605704) (lf 9530605704)) (node (lf 35737416622125) (lf 1135019267223158860) (lf 35737416622125) (lf 35737416622125)) (node (lf 1513271052884099148) (lf 8265006131814288850990) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 139104127639757) (lf 1099009159217447022) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 118209782161559) (lf 3219847) (lf 118209782161559) (lf 118209782161559)) (node (lf 135801968418967) (lf 810742501127651372) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116164759) (lf 9298113888429124780108) (lf 135804116164759) (lf 135804116164759)) (node (lf 1108019665060905138) (lf 1108004263508508704) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 2483134469) (lf 3162371) (lf 2483134469) (lf 2483134469)) (node (lf 10773132750418740527108) (lf 92369916772382) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12953575583) (lf 8264925057125391384604) (lf 12953575583) (lf 12953575583)) (node (lf 1843297) (lf 882790749182656534) (lf 1843297) (lf 1843297))) (node (node (lf 11476770955) (lf 3506477) (lf 11476770955) (lf 11476770955)) (node (lf 59926403964941) (lf 107214061289518) (lf 59926403964941) (lf 59926403964941)) (node (lf 1044953874094915720) (lf 1135006073419169844) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 7986798663) (lf 891813891691561016) (lf 7986798663) (lf 7986798663))) (node (node (lf 46731190509587) (lf 3244369) (lf 46731190509587) (lf 46731190509587)) (node (lf 16308920467) (lf 1008923970718318659) (lf 16308920467) (lf 16308920467)) (node (lf 64327403610181) (lf 7896071253637961613364) (lf 64327403610181) (lf 64327403610181)) (node (lf 9298240007368015970476) (lf 8707836057283482812428) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 101715094462601) (lf 13087604888) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288719541) (lf 1135002773810544686) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311441764505) (lf 129752774959212) (lf 119311441764505) (lf 119311441764505)) (node (lf 139104664330421) (lf 1071946878650286116) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 1105927) (lf 3326217) (lf 1105927) (lf 1105927)) (node (lf 8412526040113556504708) (lf 1008895937332641822) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115624304824) (lf 1008892084881047580) (lf 106115624304824) (lf 106115624304824)) (node (lf 876645) (lf 10402529312) (lf 876645) (lf 876645))) (node (node (lf 13758472331) (lf 3506485) (lf 13758472331) (lf 13758472331)) (node (lf 846771849111306380) (lf 864791194952532022) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928820162573) (lf 1008923975550238806) (lf 59928820162573) (lf 59928820162573)) (node (lf 132506789404841) (lf 1098986071620747332) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 99516339658901) (lf 3359067) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702591025301) (lf 819740904289386524) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704738771141) (lf 8855301946572114755638) (lf 134704738771141) (lf 134704738771141)) (node (lf 1080995317913796782) (lf 9002983966861419020308) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1286299) (lf 10201186371) (lf 1286299) (lf 1286299)) (node (lf 1007677) (lf 1135007171857055798) (lf 1007677) (lf 1007677)) (node (lf 1007691) (lf 1044920334828765192) (lf 1007691) (lf 1007691)) (node (lf 1112522164304265398) (lf 9076861034940148318264) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 11208351879) (lf 3162391) (lf 11208351879) (lf 11208351879)) (node (lf 6715398561535624495238) (lf 112163273637964) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 46734412128261) (lf 8264916051025648255006) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925283) (lf 1044925283906158628) (lf 1925283) (lf 1925283))) (node (node (lf 43432789794827) (lf 3522875) (lf 43432789794827) (lf 43432789794827)) (node (lf 61026049777679) (lf 1008911876090257472) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854107422429315212) (lf 8265060173910305767468) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1071986469458493610) (lf 130852286480464) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 30238650327059) (lf 3228009) (lf 30238650327059) (lf 30238650327059)) (node (lf 34638307581975) (lf 86871619780638) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106488855) (lf 954868679756595264) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129454063665) (lf 101158828245024) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 990895282651873428) (lf 138551552573564) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1400987) (lf 123155503644750) (lf 1400987) (lf 1400987)) (node (lf 8389402717) (lf 1044920335097200652) (lf 8389402717) (lf 8389402717)) (node (lf 860217) (lf 9076861052532334362712) (lf 860217) (lf 860217)))))) (node (node (node (node (node (lf 155653) (lf 1007731) (lf 155653) (lf 155653)) (node (lf 86440483642843358226989070) (lf 107213659275292) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 4362575901) (lf 1080980469002928212) (lf 4362575901) (lf 4362575901)) (node (lf 8389369933) (lf 85221680873486) (lf 8389369933) (lf 8389369933))) (node (node (lf 7305658333200028598407) (lf 3473693) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716168335525) (lf 123156577935456) (lf 101716168335525) (lf 101716168335525)) (node (lf 14295867589) (lf 8264952079822667284510) (lf 14295867589) (lf 14295867589)) (node (lf 7315726437) (lf 91269867372582) (lf 7315726437) (lf 7315726437))) (node (node (lf 9961593105863866925062) (lf 3547567) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 131403384971431) (lf 1135012670153392192) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535523106831) (lf 8855446056262632734764) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129722662957) (lf 1071975468972752984) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 10256632915856606773254) (lf 3244399) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 93696104703966975552176150) (lf 1134993977717522462) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103366625961301253300994070) (lf 7896161332227578953792) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 132507124990184) (lf 1098979471933243424) (lf 132507124990184) (lf 132507124990184)))) (node (node (node (lf 1335435) (lf 16510599358) (lf 1335435) (lf 1335435)) (node (lf 1297089473536073758) (lf 954848888547205148) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 16980091037) (lf 8264852999531353325596) (lf 16980091037) (lf 16980091037)) (node (lf 6510338127) (lf 828747553519894548) (lf 6510338127) (lf 6510338127))) (node (node (lf 92919001325701) (lf 3309861) (lf 92919001325701) (lf 92919001325701)) (node (lf 3154485291) (lf 1080958479508570156) (lf 3154485291) (lf 3154485291)) (node (lf 13356277897) (lf 9298167906335885885470) (lf 13356277897) (lf 13356277897)) (node (lf 15906676901) (lf 118757658394672) (lf 15906676901) (lf 15906676901))) (node (node (lf 1543675923) (lf 3457357) (lf 1543675923) (lf 1543675923)) (node (lf 1369155862660497452) (lf 123151745400899) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 5704933395) (lf 1080959575597367342) (lf 5704933395) (lf 5704933395)) (node (lf 132507057823917) (lf 1098953083654373384) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 118208171532423) (lf 3473789) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076653869361651925158) (lf 963864888458526764) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076770979996205891734) (lf 1008923970718318670) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 64329148440629) (lf 1108019656671526944) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 9463472261) (lf 3326211) (lf 9463472261) (lf 9463472261)) (node (lf 125905692598437) (lf 864780749256523806) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819226783) (lf 8855256896282189807644) (lf 12819226783) (lf 12819226783)) (node (lf 53332287299617) (lf 1044920335768289302) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1155085) (lf 3457327) (lf 1155085) (lf 1155085)) (node (lf 59926403915789) (lf 1135002771931029550) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302214667) (lf 1080969474960392256) (lf 5302214667) (lf 5302214667)) (node (lf 15638257863) (lf 1098979471933243419) (lf 15638257863) (lf 15638257863))) (node (node (lf 10182836931262867980292) (lf 3473749) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 64325255864357) (lf 1080987068958376032) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400632900) (lf 1008905279020580916) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 61030076637231) (lf 9002839848374808018958) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 119309428007049) (lf 107214061895726) (lf 119309428007049) (lf 119309428007049)) (node (lf 101717107875993) (lf 954862087250280500) (lf 101717107875993) (lf 101717107875993)) (node (lf 123709622493337) (lf 698140414741495816) (lf 123709622493337) (lf 123709622493337)) (node (lf 1103514964915290292) (lf 1098969576328527910) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 1543626759) (lf 3490059) (lf 1543626759) (lf 1543626759)) (node (lf 10847144907794593103878) (lf 1135014319085289502) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12953551032) (lf 8855446047466539712540) (lf 12953551032) (lf 12953551032)) (node (lf 1892581) (lf 135250333057056) (lf 1892581) (lf 1892581))) (node (node (lf 13758472325) (lf 3473719) (lf 13758472325) (lf 13758472325)) (node (lf 1062952877763625100) (lf 1135007169977540662) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100344827939107644646129676) (lf 8264925065921484406828) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175145129) (lf 1044943975603830854) (lf 16175145129) (lf 16175145129))) (node (node (lf 99516339626117) (lf 3539291) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857885867424759972) (lf 963856092365504540) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470204565) (lf 8855392018564662329398) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856913489) (lf 738672807629848598) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 18143888187405) (lf 117658684162134) (lf 18143888187405) (lf 18143888187405)) (node (lf 1007659) (lf 1008911879848591424) (lf 1007659) (lf 1007659)) (node (lf 1810587) (lf 698136016963354636) (lf 1810587) (lf 1810587)) (node (lf 974937) (lf 972885277557784644) (lf 974937) (lf 974937))))) (node (node (node (node (lf 155659) (lf 139104664527069) (lf 155659) (lf 155659)) (node (lf 105014031999119) (lf 878297595318222876) (lf 105014031999119) (lf 105014031999119)) (node (lf 4094009373) (lf 1135024764043100246) (lf 4094009373) (lf 4094009373)) (node (lf 15101305037) (lf 78073580355598) (lf 15101305037) (lf 15101305037))) (node (node (lf 145136138895364) (lf 3408159) (lf 145136138895364) (lf 145136138895364)) (node (lf 128105521160359) (lf 138551552704636) (lf 128105521160359) (lf 128105521160359)) (node (lf 117111747289221) (lf 864777995108745246) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852630117) (lf 91269867634726) (lf 7852630117) (lf 7852630117))) (node (node (lf 10671480967) (lf 3260741) (lf 10671480967) (lf 10671480967)) (node (lf 131403384938639) (lf 112163272900684) (lf 131403384938639) (lf 131403384938639)) (node (lf 100948774286038799349235726) (lf 9297969756748374245422) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68726792429613) (lf 1108013062084804712) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 100615582834835) (lf 3391859) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107957911) (lf 112161461567564) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441748167) (lf 8265105220901695832128) (lf 119311441748167) (lf 119311441748167)) (node (lf 1990771) (lf 1107993268392067104) (lf 1990771) (lf 1990771)))) (node (node (node (lf 7158066364012550996100) (lf 1024097) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351843) (lf 1008892084880957468) (lf 1351843) (lf 1351843)) (node (lf 4362592303) (lf 918826693429919772) (lf 4362592303) (lf 4362592303)) (node (lf 6375989279) (lf 891797948303196180) (lf 6375989279) (lf 6375989279))) (node (node (lf 1253513) (lf 3227943) (lf 1253513) (lf 1253513)) (node (lf 15772000427) (lf 1135014320024813612) (lf 15772000427) (lf 15772000427)) (node (lf 15638143173) (lf 95668786544686) (lf 15638143173) (lf 15638143173)) (node (lf 1892455) (lf 130852286480432) (lf 1892455) (lf 1892455))) (node (node (lf 12013707411) (lf 3408207) (lf 12013707411) (lf 12013707411)) (node (lf 3691421747) (lf 138546787237955) (lf 3691421747) (lf 3691421747)) (node (lf 16309215443) (lf 8855446057362144362542) (lf 16309215443) (lf 16309215443)) (node (lf 139104127590605) (lf 7969732107153134878732) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7896026205551489900690) (lf 89620667891740) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9076653868811560468630) (lf 819750799894036526) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348821) (lf 8855446078252865290324) (lf 53332287348821) (lf 53332287348821)) (node (lf 7852433461) (lf 1098968476816900132) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 10000375941) (lf 3514795) (lf 10000375941) (lf 10000375941)) (node (lf 99517413499013) (lf 918841536971112478) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592289) (lf 7896071240443822080028) (lf 4362592289) (lf 4362592289)) (node (lf 123709958095064) (lf 10402267168) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 42334217805837) (lf 3211569) (lf 42334217805837) (lf 42334217805837)) (node (lf 90673421238057828838834188) (lf 98961281540148) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1053954476615417994) (lf 1008918477992099916) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040911015) (lf 107760394567748) (lf 16040911015) (lf 16040911015))) (node (node (lf 86321931657363) (lf 3408215) (lf 86321931657363) (lf 86321931657363)) (node (lf 93091568025196665124454420) (lf 1135039055815114819) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 102762974726246480931749908) (lf 9298167918430513791028) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16175194347) (lf 1098959680723746836) (lf 16175194347) (lf 16175194347))) (node (node (lf 972878684850667656) (lf 100065759223862) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 106115288604825) (lf 1135006072345428020) (lf 106115288604825) (lf 106115288604825)) (node (lf 778333) (lf 85221278351368) (lf 778333) (lf 778333)) (node (lf 7986667575) (lf 1098979471933243440) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 4764917767) (lf 3162383) (lf 4764917767) (lf 4764917767)) (node (lf 96218610196615) (lf 107214062026798) (lf 96218610196615) (lf 96218610196615)) (node (lf 680003) (lf 783718704742776862) (lf 680003) (lf 680003)) (node (lf 1876131) (lf 828752501791981604) (lf 1876131) (lf 1876131))) (node (node (lf 95118293049477) (lf 3277113) (lf 95118293049477) (lf 95118293049477)) (node (lf 61026184060971) (lf 105558351306816) (lf 61026184060971) (lf 61026184060971)) (node (lf 130306960629957) (lf 8264961094718503436332) (lf 130306960629957) (lf 130306960629957)) (node (lf 7315742795) (lf 1071965571220619334) (lf 7315742795) (lf 7315742795))) (node (node (lf 6641530511650192507012) (lf 3514795) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002857885867424645268) (lf 92369581178910) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9002984002601856041108) (lf 9298239977124063477814) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129856716849) (lf 1098960780235767830) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 85837127663781805736280084) (lf 123155503644739) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1548459) (lf 954875281389813836) (lf 1548459) (lf 1548459)) (node (lf 1728715) (lf 747682759690207244) (lf 1728715) (lf 1728715)) (node (lf 958569) (lf 1098997064119550032) (lf 958569) (lf 958569))))) (node (node (node (node (lf 1204357) (lf 139104597278908) (lf 1204357) (lf 1204357)) (node (lf 999903581552459926) (lf 864780749122306076) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953559213) (lf 756691609286066204) (lf 12953559213) (lf 12953559213)) (node (lf 16980353237) (lf 85221681266702) (lf 16980353237) (lf 16980353237))) (node (node (lf 10268778631) (lf 3522847) (lf 10268778631) (lf 10268778631)) (node (lf 128104447385737) (lf 864785690951942188) (lf 128104447385737) (lf 128104447385737)) (node (lf 47834057990151) (lf 8855301933377975222302) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852564517) (lf 1071947981182058534) (lf 7852564517) (lf 7852564517))) (node (node (lf 9597722761) (lf 3211591) (lf 9597722761) (lf 9597722761)) (node (lf 1071952929991475342) (lf 1008918479804039244) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 62127843434573) (lf 7527136368864564609070) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104396091627) (lf 1108015261108060268) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 118208171548823) (lf 3375481) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802102669463) (lf 123156577845344) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415303) (lf 9298167925027583557696) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443662515) (lf 129749620490272) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 2483101701) (lf 925761) (lf 2483101701) (lf 2483101701)) (node (lf 1351717) (lf 1134996726765027356) (lf 1351717) (lf 1351717)) (node (lf 4228243487) (lf 7084324429206577840156) (lf 4228243487) (lf 4228243487)) (node (lf 1827031) (lf 1071941933398343700) (lf 1827031) (lf 1827031))) (node (node (lf 1006739467) (lf 3391789) (lf 1006739467) (lf 1006739467)) (node (lf 1417261) (lf 878307492130979886) (lf 1417261) (lf 1417261)) (node (lf 127557845958852) (lf 954862088324022324) (lf 127557845958852) (lf 127557845958852)) (node (lf 7047274535) (lf 134148673929264) (lf 7047274535) (lf 7047274535))) (node (node (lf 7748434236364146507923) (lf 3539279) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16308936883) (lf 1080980466318344259) (lf 16308936883) (lf 16308936883)) (node (lf 48933972369477) (lf 7527136372163099492404) (lf 48933972369477) (lf 48933972369477)) (node (lf 9298240007368016167116) (lf 828739302619283468) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 84122774184073) (lf 86871619690526) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362543159) (lf 954858788715397166) (lf 4362543159) (lf 4362543159)) (node (lf 1549291054346977364) (lf 9298240000213807661152) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 134706483601589) (lf 972867685371740196) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 13221666949) (lf 3227913) (lf 13221666949) (lf 13221666949)) (node (lf 8412526040113757855906) (lf 954849988058832926) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362543137) (lf 918820091125661724) (lf 4362543137) (lf 4362543137)) (node (lf 15101313240) (lf 108856349032475) (lf 15101313240) (lf 15101313240))) (node (node (lf 9887797121271134789636) (lf 3391797) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 103915460010125) (lf 1080962874132160564) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132727140421) (lf 123156577386574) (lf 51132727140421) (lf 51132727140421)) (node (lf 1908841) (lf 1044942873944719428) (lf 1908841) (lf 1908841))) (node (node (lf 117108525670547) (lf 3539287) (lf 117108525670547) (lf 117108525670547)) (node (lf 103916265447589) (lf 774704908015599644) (lf 103916265447589) (lf 103916265447589)) (node (lf 117112149942421) (lf 7822284278442500816950) (lf 117112149942421) (lf 117112149942421)) (node (lf 16175194287) (lf 972858889278717972) (lf 16175194287) (lf 16175194287))) (node (node (lf 253979) (lf 107215269855296) (lf 253979) (lf 253979)) (node (lf 864792845495894168) (lf 954863186761908278) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1007711) (lf 891797947497889800) (lf 1007711) (lf 1007711)) (node (lf 16577781975) (lf 134148203872304) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 11208302727) (lf 3522835) (lf 11208302727) (lf 11208302727)) (node (lf 100617059360903) (lf 105564391891008) (lf 100617059360903) (lf 100617059360903)) (node (lf 1728707) (lf 1080956280149770270) (lf 1728707) (lf 1728707)) (node (lf 1892515) (lf 90170356006948) (lf 1892515) (lf 1892515))) (node (node (lf 7527046286980775231620) (lf 3440955) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 61026184060943) (lf 963875884313002048) (lf 61026184060943) (lf 61026184060943)) (node (lf 990904631520952460) (lf 8265006130714777223212) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 15906726059) (lf 118755510911056) (lf 15906726059) (lf 15906726059))) (node (node (lf 7822230220957683957892) (lf 3342691) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339772698647) (lf 819742003801014302) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106587207) (lf 8265060184905422045248) (lf 48934106587207) (lf 48934106587207)) (node (lf 62129722499121) (lf 1098968476816801824) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 121506572181645) (lf 131954482806896) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564827) (lf 1135019266484961356) (lf 1564827) (lf 1564827)) (node (lf 1810525) (lf 891797947766325260) (lf 1810525) (lf 1810525)) (node (lf 7852597305) (lf 1099008059235991632) (lf 7852597305) (lf 7852597305))))) (node (node (node (node (lf 1204359) (lf 16577847487) (lf 1204359) (lf 1204359)) (node (lf 53330676293663) (lf 918841536836894748) (lf 53330676293663) (lf 53330676293663)) (node (lf 12685058205) (lf 6715326497336932417564) (lf 12685058205) (lf 12685058205)) (node (lf 16980353181) (lf 85222083526676) (lf 16980353181) (lf 16980353181))) (node (node (lf 10268778631) (lf 3293473) (lf 10268778631) (lf 10268778631)) (node (lf 1044928033423917192) (lf 94568939372588) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14430036103) (lf 7896161313535881281566) (lf 14430036103) (lf 14430036103)) (node (lf 15638241477) (lf 107762541953072) (lf 15638241477) (lf 15638241477))) (node (node (lf 1163404) (lf 3342663) (lf 1163404) (lf 1163404)) (node (lf 62125695688749) (lf 1135019264605519939) (lf 62125695688749) (lf 62125695688749)) (node (lf 1513271053890756686) (lf 8855301942174068244526) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 139104127639725) (lf 1108016360619688046) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 100615985488019) (lf 3375485) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015642742935) (lf 864785696656195628) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116066455) (lf 8265105227498765598796) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007157) (lf 1108013059601661984) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4630618117) (lf 3187075) (lf 4630618117) (lf 4630618117)) (node (lf 10773348923200854310916) (lf 107213659291678) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1581247) (lf 7084360458003596869660) (lf 1581247) (lf 1581247)) (node (lf 6510338081) (lf 882787998591647766) (lf 6510338081) (lf 6510338081))) (node (node (lf 13624254603) (lf 3522861) (lf 13624254603) (lf 13624254603)) (node (lf 26941055082509) (lf 954858784151855150) (lf 26941055082509) (lf 26941055082509)) (node (lf 127557845958792) (lf 1008906383364194358) (lf 127557845958792) (lf 127557845958792)) (node (lf 7986798631) (lf 972878684984377400) (lf 7986798631) (lf 7986798631))) (node (node (lf 46732801122323) (lf 3260753) (lf 46732801122323) (lf 46732801122323)) (node (lf 8929043885775664726162) (lf 1135024764781297750) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48933972254741) (lf 8265006135112823734324) (lf 48933972254741) (lf 48933972254741)) (node (lf 9298226494919463764140) (lf 9003074034455920082956) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 119309428007063) (lf 94568939978796) (lf 119309428007063) (lf 119309428007063)) (node (lf 101717107974313) (lf 819754098428919860) (lf 101717107974313) (lf 101717107974313)) (node (lf 15101272279) (lf 130852286586990) (lf 15101272279) (lf 15101272279)) (node (lf 134705544077493) (lf 1098968476817162276) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 1006706695) (lf 3358987) (lf 1006706695) (lf 1006706695)) (node (lf 1368103) (lf 1008893184392585246) (lf 1368103) (lf 1368103)) (node (lf 106115624304824) (lf 1080949679992717340) (lf 106115624304824) (lf 106115624304824)) (node (lf 827459) (lf 118755510911008) (lf 827459) (lf 827459))) (node (node (lf 95118293049483) (lf 3522869) (lf 95118293049483) (lf 95118293049483)) (node (lf 1062952877763674276) (lf 864791188510081078) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 59928551661581) (lf 1080987067146436704) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257833) (lf 1107993270875504708) (lf 15638257833) (lf 15638257833))) (node (node (lf 117108525703317) (lf 3391835) (lf 117108525703317) (lf 117108525703317)) (node (lf 134702859460773) (lf 864776900563173404) (lf 134702859460773) (lf 134702859460773)) (node (lf 119311307415701) (lf 9298023804341949300790) (lf 119311307415701) (lf 119311307415701)) (node (lf 1974385) (lf 9076861015148939018260) (lf 1974385) (lf 1974385))) (node (node (lf 1302683) (lf 13087473742) (lf 1302683) (lf 1302683)) (node (lf 516147) (lf 918839887301017664) (lf 516147) (lf 516147)) (node (lf 104576584825608356753915930) (lf 1062934733338279944) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 974965) (lf 9003083065844430651448) (lf 974965) (lf 974965)))) (node (node (node (lf 13355835527) (lf 3277079) (lf 13355835527) (lf 13355835527)) (node (lf 8486322024707362447522) (lf 11275624526) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 11953940565911115702338) (lf 7084333437505344225310) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1990851) (lf 1062939682415673380) (lf 1990851) (lf 1990851))) (node (node (lf 43433863536651) (lf 3350935) (lf 43433863536651) (lf 43433863536651)) (node (lf 91276186993368266130636814) (lf 1008913531800387648) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1062970472097415308) (lf 9298077842039919706156) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1941613) (lf 134148203872283) (lf 1941613) (lf 1941613))) (node (node (lf 47830836371475) (lf 3309929) (lf 47830836371475) (lf 47830836371475)) (node (lf 65424633159703) (lf 954849992622374942) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426915254295) (lf 963875879145553984) (lf 65426915254295) (lf 65426915254295)) (node (lf 7583965233) (lf 129749620228128) (lf 7583965233) (lf 7583965233))) (node (node (lf 990895282651873420) (lf 734173611149213724) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 855787295240175770) (lf 131951596798030) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6510321693) (lf 1062934733606715404) (lf 6510321693) (lf 6510321693)) (node (lf 729145) (lf 9076861061328427384936) (lf 729145) (lf 729145)))))) (node (node (node (node (node (lf 286725) (lf 1007723) (lf 286725) (lf 286725)) (node (lf 86441664369572614550798358) (lf 774708756574732316) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4094074925) (lf 1135023664531472468) (lf 4094074925) (lf 4094074925)) (node (lf 6241755165) (lf 738675560569667598) (lf 6241755165) (lf 6241755165))) (node (node (lf 1122313) (lf 3490077) (lf 1122313) (lf 1122313)) (node (lf 92919941079177) (lf 123156577386563) (lf 92919941079177) (lf 92919941079177)) (node (lf 13758931077) (lf 7084369466302363254814) (lf 13758931077) (lf 13758931077)) (node (lf 7852597349) (lf 91267719888934) (lf 7852597349) (lf 7852597349))) (node (node (lf 9961593105864873598982) (lf 3178821) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 131403384971407) (lf 1135012667535679552) (lf 131403384971407) (lf 131403384971407)) (node (lf 61028331806735) (lf 9298167914032467279916) (lf 61028331806735) (lf 61028331806735)) (node (lf 68727060930637) (lf 1062977065811017832) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10256777031044682629126) (lf 3285391) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 93696104730989123407757334) (lf 94569275523116) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215151126) (lf 8265096213702441074752) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16175186156) (lf 1107986671322202144) (lf 16175186156) (lf 16175186156)))) (node (node (node (lf 1597579) (lf 15973728446) (lf 1597579) (lf 1597579)) (node (lf 1297089473536073756) (lf 963856087936163868) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 9298023808193998979228) (lf 8855148809891132719132) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6510338079) (lf 828743703551475732) (lf 6510338079) (lf 6510338079))) (node (node (lf 10268778629) (lf 3326245) (lf 10268778629) (lf 10268778629)) (node (lf 3154468875) (lf 1080971124496269356) (lf 3154468875) (lf 3154468875)) (node (lf 15638143175) (lf 9298239963929923944478) (lf 15638143175) (lf 15638143175)) (node (lf 16443547845) (lf 127553751547952) (lf 16443547845) (lf 16443547845))) (node (node (lf 3422724115) (lf 3490125) (lf 3422724115) (lf 3422724115)) (node (lf 1369155863667154990) (lf 131948912164931) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 14430150867) (lf 8265096203806836424750) (lf 14430150867) (lf 14430150867)) (node (lf 139104396091597) (lf 9076861008551869251592) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 118209782210711) (lf 3506557) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651925142) (lf 1008900884732313644) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061472918) (lf 1080987063388209230) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389566549) (lf 747687703466000420) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 10000343173) (lf 10000343173)) (node (lf 99517145063557) (lf 864777994370547742) (lf 99517145063557) (lf 99517145063557)) (node (lf 1564847) (lf 7527136358968959959068) (lf 1564847) (lf 1564847)) (node (lf 6510288929) (lf 1062934734277804054) (lf 6510288929) (lf 6510288929))) (node (node (lf 24740957888523) (lf 3506479) (lf 24740957888523) (lf 24740957888523)) (node (lf 90671650296583557193433100) (lf 864790095440904244) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15772262603) (lf 1135012670488936512) (lf 15772262603) (lf 15772262603)) (node (lf 15638257831) (lf 891820488761327684) (lf 15638257831) (lf 15638257831))) (node (node (lf 10182981046450943836164) (lf 3490133) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 64324987297813) (lf 1135030262339436640) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762089264516544363790356) (lf 8265096207105371308084) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 61029808201775) (lf 1098956382189256718) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 828746454143238280) (lf 98966986489908) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288703145) (lf 963869286505037876) (lf 106115288703145) (lf 106115288703145)) (node (lf 14564368537) (lf 85221278220296) (lf 14564368537) (lf 14564368537)) (node (lf 1135041811574325428) (lf 9002839861568947552294) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 2617368583) (lf 3522827) (lf 2617368583) (lf 2617368583)) (node (lf 10847144912192639614982) (lf 94569275613228) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 565315) (lf 9298167905236374257692) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 135248185573408) (lf 1925349) (lf 1925349))) (node (node (lf 11611119757) (lf 3506487) (lf 11611119757) (lf 11611119757)) (node (lf 1433647) (lf 918839882200670272) (lf 1433647) (lf 1433647)) (node (lf 130305886871749) (lf 7084360466799689891884) (lf 130305886871749) (lf 130305886871749)) (node (lf 1080992019110461608) (lf 1044943973456347206) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 117108525670533) (lf 3318163) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857885867424759956) (lf 1008892088639291420) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834406084) (lf 8265105215404137693238) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856913457) (lf 828744798566744086) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 51129505521685) (lf 117657945423939) (lf 51129505521685) (lf 51129505521685)) (node (lf 94905178124558540946620442) (lf 1080969473886650432) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827027) (lf 698139315498287116) (lf 1827027) (lf 1827027)) (node (lf 974905) (lf 9076861041537218084932) (lf 974905) (lf 974905))))) (node (node (node (node (lf 77978150488493595035746308) (lf 139104664527037) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 122606218043535) (lf 810737553593761820) (lf 122606218043535) (lf 122606218043535)) (node (lf 8389107757) (lf 1080987066072694880) (lf 8389107757) (lf 8389107757)) (node (lf 16980386013) (lf 882790748645785614) (lf 16980386013) (lf 16980386013))) (node (node (lf 145136138895364) (lf 3440927) (lf 145136138895364) (lf 145136138895364)) (node (lf 128104447402121) (lf 783720904101576748) (lf 128104447402121) (lf 128104447402121)) (node (lf 8412670172895966150788) (lf 7822284265248361283614) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693637) (lf 972868789379727398) (lf 7315693637) (lf 7315693637))) (node (node (lf 11745222791) (lf 3293509) (lf 11745222791) (lf 11745222791)) (node (lf 131404458745999) (lf 954875276826345539) (lf 131404458745999) (lf 131404458745999)) (node (lf 100949364644900102929465358) (lf 7084369475098456277038) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 59930162339885) (lf 1071986464089030764) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 118207768879251) (lf 3424627) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015777091751) (lf 11275534414) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804250415315) (lf 8855401031261475225664) (lf 135804250415315) (lf 135804250415315)) (node (lf 111830139851395719213236274) (lf 972886377069330464) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 1089541) (lf 1024065) (lf 1089541) (lf 1089541)) (node (lf 1368227) (lf 1008913529384468508) (lf 1368227) (lf 1368227)) (node (lf 4362592287) (lf 1008898685977493532) (lf 4362592287) (lf 4362592287)) (node (lf 15101321431) (lf 85222083919892) (lf 15101321431) (lf 15101321431))) (node (node (lf 1384585) (lf 3309863) (lf 1384585) (lf 1384585)) (node (lf 11745452171) (lf 819750800632234030) (lf 11745452171) (lf 11745452171)) (node (lf 14564237449) (lf 1008901985317683246) (lf 14564237449) (lf 14564237449)) (node (lf 7449944167) (lf 130850138996784) (lf 7449944167) (lf 7449944167))) (node (node (lf 14161191059) (lf 3440975) (lf 14161191059) (lf 14161191059)) (node (lf 7717969971) (lf 138551552344142) (lf 7717969971) (lf 7717969971)) (node (lf 14430134419) (lf 9298167915131978907694) (lf 14430134419) (lf 14430134419)) (node (lf 139104127590573) (lf 9002749775282748817420) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7896026202252887867526) (lf 85772108062748) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1515577) (lf 864786796167823406) (lf 1515577) (lf 1515577)) (node (lf 5973401685) (lf 9298167936022699835476) (lf 5973401685) (lf 5973401685)) (node (lf 68727329169461) (lf 828752496758816804) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 11074117765) (lf 3547567) (lf 11074117765) (lf 11074117765)) (node (lf 125906229502117) (lf 89620801503262) (lf 125906229502117) (lf 125906229502117)) (node (lf 35738221944865) (lf 8265006121918684200988) (lf 35738221944865) (lf 35738221944865)) (node (lf 123709958095064) (lf 101163324604448) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 9887652997285959254020) (lf 3244337) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 95119232770189) (lf 954862087988478004) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 1080976072030158924) (lf 1679437) (lf 1679437)) (node (lf 16577781959) (lf 972885282054144068) (lf 16577781959) (lf 16577781959))) (node (node (lf 99516071190675) (lf 3424599) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716973740197) (lf 1135039060579942512) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400518164) (lf 9298239976024551850036) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132507192090799) (lf 1107966880112705556) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 972878684850651272) (lf 105563317338147) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 864792845495992488) (lf 864791194214334518) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 761939) (lf 74775045472264) (lf 761939) (lf 761939)) (node (lf 65427854778423) (lf 127550328799280) (lf 65427854778423) (lf 65427854778423)))) (node (node (node (lf 4765048839) (lf 3244303) (lf 4765048839) (lf 4765048839)) (node (lf 127005338443943) (lf 98967321215011) (lf 127005338443943) (lf 127005338443943)) (node (lf 1614019) (lf 864783498035593246) (lf 1614019) (lf 1614019)) (node (lf 1925351) (lf 882795697320525860) (lf 1925351) (lf 1925351))) (node (node (lf 112710479093893) (lf 3309881) (lf 112710479093893) (lf 112710479093893)) (node (lf 34637904994343) (lf 107215269249088) (lf 34637904994343) (lf 34637904994343)) (node (lf 121509793800333) (lf 864785691690139692) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315742763) (lf 1098987171132375110) (lf 7315742763) (lf 7315742763))) (node (node (lf 7822122132367603810436) (lf 3162467) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1499191) (lf 774706007527227422) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 918839882334961728) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129722695729) (lf 9076861016248450646038) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 85837127663781805736280076) (lf 123158389784672) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1548443) (lf 963882480644571212) (lf 1548443) (lf 1548443)) (node (lf 1728667) (lf 85221546786828) (lf 1728667) (lf 1728667)) (node (lf 958553) (lf 1062977062656868432) (lf 958553) (lf 958553))))) (node (node (node (node (lf 1335429) (lf 139104060407996) (lf 1335429) (lf 1335429)) (node (lf 999903581552459918) (lf 864776894858919964) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953559197) (lf 6346391615862070296604) (lf 12953559197) (lf 12953559197)) (node (lf 14832803997) (lf 1044920335231418382) (lf 14832803997) (lf 14832803997))) (node (node (lf 11342520455) (lf 3211553) (lf 11342520455) (lf 11342520455)) (node (lf 128105521160329) (lf 878307491996762156) (lf 128105521160329) (lf 128105521160329)) (node (lf 12027664488512300269574) (lf 9298023791147809767454) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 6778560549) (lf 1098969578946330662) (lf 6778560549) (lf 6778560549))) (node (node (lf 9530605704) (lf 3227975) (lf 9530605704) (lf 9530605704)) (node (lf 1071961176664260750) (lf 1080976068271767619) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62128917192783) (lf 7822284274044454305838) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057873101) (lf 1108015258960576620) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 100615582834823) (lf 3449251) (lf 100615582834823) (lf 100615582834823)) (node (lf 100617327796375) (lf 131952670867568) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441649815) (lf 9298239982621621616704) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577880275) (lf 134148203872288) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 4630585349) (lf 794689) (lf 4630585349) (lf 4630585349)) (node (lf 29140078338053) (lf 1134992876326379548) (lf 29140078338053) (lf 29140078338053)) (node (lf 12953575607) (lf 8264916049926136627228) (lf 12953575607) (lf 12953575607)) (node (lf 14967038111) (lf 738675561106538518) (lf 14967038111) (lf 14967038111))) (node (node (lf 80396297311661228071944203) (lf 3440941) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 26941055131685) (lf 918829992434565166) (lf 26941055131685) (lf 26941055131685)) (node (lf 118760544960648) (lf 1008905283852566580) (lf 118760544960648) (lf 118760544960648)) (node (lf 7449927751) (lf 135250333057072) (lf 7449927751) (lf 7449927751))) (node (node (lf 1220629) (lf 3178833) (lf 1220629) (lf 1220629)) (node (lf 12282388627) (lf 1135023665269669972) (lf 12282388627) (lf 12282388627)) (node (lf 46734814781461) (lf 864790089736650804) (lf 46734814781461) (lf 46734814781461)) (node (lf 9298240007368016167084) (lf 1062926485121794060) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 101715094462613) (lf 107212988153886) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362543157) (lf 1008901984243941422) (lf 4362543157) (lf 4362543157)) (node (lf 123709622509781) (lf 90170356359204) (lf 123709622509781) (lf 123709622509781)) (node (lf 139104664461525) (lf 1044925280483409956) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 13221798021) (lf 3260681) (lf 13221798021) (lf 13221798021)) (node (lf 8412490009117514285188) (lf 963857187447791646) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362477601) (lf 8265060165114212745244) (lf 4362477601) (lf 4362477601)) (node (lf 15101296856) (lf 108862053597216) (lf 15101296856) (lf 15101296856))) (node (node (lf 10537246859) (lf 3424565) (lf 10537246859) (lf 10537246859)) (node (lf 130304812884133) (lf 1135006073083625524) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928820162629) (lf 138549740404814) (lf 59928820162629) (lf 59928820162629)) (node (lf 1621357445551800420) (lf 1062957274601717828) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 117110136283283) (lf 3178841) (lf 117110136283283) (lf 117110136283283)) (node (lf 101716973625493) (lf 783712107270357020) (lf 101716973625493) (lf 101716973625493)) (node (lf 134705007239381) (lf 7896071254737473241142) (lf 134705007239381) (lf 134705007239381)) (node (lf 16040943791) (lf 1062930883168305172) (lf 16040943791) (lf 16040943791))) (node (node (lf 221203) (lf 112160387203139) (lf 221203) (lf 221203)) (node (lf 864792845361676440) (lf 1008906382290452534) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 680011) (lf 85221278613512) (lf 680011) (lf 680011)) (node (lf 16577781943) (lf 1062968266563715120) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13355786375) (lf 3195157) (lf 13355786375) (lf 13355786375)) (node (lf 127005875364007) (lf 107215269986368) (lf 127005875364007) (lf 127005875364007)) (node (lf 1613893) (lf 1134999475678314526) (lf 1613893) (lf 1613893)) (node (lf 1990891) (lf 90168208523300) (lf 1990891) (lf 1990891))) (node (node (lf 1171471) (lf 3473723) (lf 1171471) (lf 1171471)) (node (lf 25841409253391) (lf 963875879145463872) (lf 25841409253391) (lf 25841409253391)) (node (lf 1062962225558880396) (lf 8855301941074556616748) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040943819) (lf 127553751547984) (lf 16040943819) (lf 16040943819))) (node (node (lf 7822230220957885309060) (lf 3178857) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 65424767508519) (lf 864778000074801182) (lf 65424767508519) (lf 65424767508519)) (node (lf 52232775721031) (lf 8855355995265201438784) (lf 52232775721031) (lf 52232775721031)) (node (lf 7584161873) (lf 1107975676205760544) (lf 7584161873) (lf 7584161873))) (node (node (lf 846763051944411276) (lf 138549405089916) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1466539) (lf 116558433779790) (lf 1466539) (lf 1466539)) (node (lf 6510321749) (lf 85221547048972) (lf 6510321749) (lf 6510321749)) (node (lf 7852466233) (lf 1108015258624950352) (lf 7852466233) (lf 7852466233))))) (node (node (node (node (lf 1335431) (lf 16040845503) (lf 1335431) (lf 1335431)) (node (lf 53330676293661) (lf 89620667285532) (lf 53330676293661) (lf 53330676293661)) (node (lf 16980091061) (lf 7084261378811794538524) (lf 16980091061) (lf 16980091061)) (node (lf 9298167940976408625308) (lf 738675560972320788) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 10268778629) (lf 3178789) (lf 10268778629) (lf 10268778629)) (node (lf 1044936279962468488) (lf 954857684640227372) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1035945575395639430) (lf 8265096195010743402526) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241445) (lf 107760394469424) (lf 15638241445) (lf 15638241445))) (node (node (lf 1163400) (lf 3375437) (lf 1163400) (lf 1163400)) (node (lf 62126769446959) (lf 1135019269370642508) (lf 62126769446959) (lf 62126769446959)) (node (lf 1513271053890756684) (lf 9298023799943902789678) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 130307900154029) (lf 1107960283042938888) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 118208171532435) (lf 3391869) (lf 118208171532435) (lf 118208171532435)) (node (lf 135802505322663) (lf 918828892184739884) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002144061571270) (lf 8855446073854818779212) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7852679253) (lf 1099008059235991584) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 2483200005) (lf 3195139) (lf 2483200005) (lf 2483200005)) (node (lf 10773348927598900822020) (lf 774706001822973982) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12819292335) (lf 8264952078723155656732) (lf 12819292335) (lf 12819292335)) (node (lf 53332555735073) (lf 891797948437413910) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 11476787339) (lf 3359023) (lf 11476787339) (lf 11476787339)) (node (lf 59926672416805) (lf 1008901980485435427) (lf 59926672416805) (lf 59926672416805)) (node (lf 127557845942408) (lf 918839888374759488) (lf 127557845942408) (lf 127557845942408)) (node (lf 6912794663) (lf 1044936279022436408) (lf 6912794663) (lf 6912794663))) (node (node (lf 29139004465157) (lf 3375445) (lf 29139004465157) (lf 29139004465157)) (node (lf 1482805) (lf 1135024762163740739) (lf 1482805) (lf 1482805)) (node (lf 51132995510293) (lf 8855301945472603127860) (lf 51132995510293) (lf 51132995510293)) (node (lf 9298240007367613317292) (lf 9076861010750892507148) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 101715094446217) (lf 107213927677996) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107974297) (lf 864790094702706740) (lf 101717107974297) (lf 101717107974297)) (node (lf 123709622509721) (lf 698134917183275016) (lf 123709622509721) (lf 123709622509721)) (node (lf 1135041812513980628) (lf 1107975676206120996) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 1543577607) (lf 3391755) (lf 1543577607) (lf 1543577607)) (node (lf 30239724199943) (lf 1008913529518686238) (lf 30239724199943) (lf 30239724199943)) (node (lf 106115624304824) (lf 8265096193911231774748) (lf 106115624304824) (lf 106115624304824)) (node (lf 827427) (lf 129752774836256) (lf 827427) (lf 827427))) (node (node (lf 112710479093899) (lf 3359031) (lf 112710479093899) (lf 112710479093899)) (node (lf 1062944631225090188) (lf 954863182198366262) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344827939109294114947140) (lf 1135030262674980960) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175145189) (lf 108862053679174) (lf 16175145189) (lf 16175145189))) (node (node (lf 99516071190661) (lf 3440987) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702859460757) (lf 918820096091717660) (lf 134702859460757) (lf 134702859460757)) (node (lf 134704738771093) (lf 8265060179407863906358) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129856946281) (lf 891795194289324054) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1269907) (lf 116559172534356) (lf 1269907) (lf 1269907)) (node (lf 417835) (lf 105563317452864) (lf 417835) (lf 417835)) (node (lf 1827037) (lf 1071941932593037320) (lf 1827037) (lf 1827037)) (node (lf 7986913385) (lf 7969885260326791331908) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 11208417415) (lf 3375389) (lf 11208417415) (lf 11208417415)) (node (lf 8486285992611741450374) (lf 13087604814) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11953868503918561476612) (lf 8264925058224903012382) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1990819) (lf 1071946881670430756) (lf 1990819) (lf 1990819))) (node (node (lf 43433863536647) (lf 3375425) (lf 43433863536647) (lf 43433863536647)) (node (lf 91277957943850287122169870) (lf 1080969474624847936) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535523139655) (lf 1008900880974069804) (lf 44535523139655) (lf 44535523139655)) (node (lf 68726792478765) (lf 134148673929296) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 47832446984211) (lf 3342697) (lf 47832446984211) (lf 47832446984211)) (node (lf 93694038668630720082395158) (lf 963857191877132318) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 47834326425623) (lf 1008911876090347584) (lf 47834326425623) (lf 47834326425623)) (node (lf 132507192107241) (lf 134148203610144) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 8117414155484147122316) (lf 711654507528044572) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548349) (lf 138548666662990) (lf 1548349) (lf 1548349)) (node (lf 6241820749) (lf 1071941932861472780) (lf 6241820749) (lf 6241820749)) (node (lf 7047159865) (lf 9076870070726705397868) (lf 7047159865) (lf 7047159865)))))))
set_option maxRecDepth 524288 in
private def p35805 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18c7da87fd1f5e45dc7d3822f0d8e0a34140839322d545de7da8fb322da1b0c031809110b6216447e8967123a22bc8b8879122eb1fbc7de517385e209928b8c46904561afc133849b06de15cc3ed516f85ce044a8b6cfb31f6a018c8b5cfbf22ca244c8b4c99910a202428b3c91b22aa09928b2c4690d7615e424d51638892458631c90c0a2bf418c48a515d91fa24728adc7ed1f7945662af835b02e5455e3f18fbea2ab259c4575141a1b625da004c07f1f4e02047d986bf00f23d0c0018001000e0024178914104ca080445888fd123a126c2b98579035a0e547df515385e609928a8c6770f7d14ee23386930a76120a8a7c26f096e12f434e85a79f523c8417384a3095a3ecc03185a71f763dcc228809110b2259c468876b064d169e790806308de08bc048885b11fa2474790806308d23ed48a7849b0d76169a8a7cfb50af2169e7df85a70f221fdc7de45a78eae1a022d2c5a50bce169a8a6c5bb0a4e168a8a5c7910d4e1a028a4c53d09050db6233806d0b02450c1b68188a28f00d40188f2aa28b11a424d818706db0db448c51438d76160424d43ab92ce21621d4c3a907e20eaa869c22921a5450611582f104ca040c456913f932621ba89ec015002206a289dc22b04ca44e687f808e86db261c43e436986da0fac1b451378c1618bc32750618106418289ac15d0c2e15aa899c5df0363110c41241ad836200740d647c7825605b23e1c60b0b86193a39fc7c70cd21f0a39dc73f0cce1cea898c60f0ca544be4d288b9931622e2896c7a90f5a362a45ec905117944ae15282fea2531aac12d429b87420e5414d45558aaa17ca893c7910f8144963c886a70f81448e22084450505448621f83a2a23f19fc016511d825606aa88dc43b08bd446647e897e9fa704ac0b94fd1817200b27e7c7910f891d7e7e88fd30ebe3f3a88bc43b08c143861f390e1133940d60ee90350be5085631c8214a22b1b44141465788de182c306848e8cab195c2ef865491f70f9c48288fa91c7265c47141fd83b607f2294c5290f35444e11882ab0059444603190f086ef0ddc133510f8872116a886c2e70eb5442e00f8680a2131afc883c46909314416234806f0935440e11786cd0d01440613390ff92de214287ec28b0d9a01d413f50fb811a228645090f99336214a467c993119d43de36b826521eb25bc4bb48cb9332232a875d0e521d60232879d0db126d43c6234849921df0234876c91321d7266442850e98a8a439e4d18943932e250a872c469045622a448982670f9a126a871c6c10dcd43864d588f0971f2e5428b8b8ea1bf119c24050dd913e436e4cc8912a1b317942f884f4847b08a411e50d788ce1a2424050d58f2617ca869c3430d1600fc11f50d18f762052867c12b02dd433626085f909c1432e31c8449104d40662209018a193184c24284f4a18f18d43ec8824a18b075421a81010411430e3db87b10d0143060ee8214a17f10f431888250d92106430788170de205da85ec631217710f441350b98b0e42de424888ea16b303c859c82b182142c630c881682ef205440b87910d421a020b8c171002a05da232c22d00921aa41ac829104b1118e23283e908c542be4298841801e210441f50ad8dee1332855c08108e21674367849ea153111c41450a7845e0e441468280a14b1a2c11e50a38886208a850c6cf213f1e441ca87daa13b0ce41fe509b8c2613e284cc3310749425e09581ae91db261c476509588de08b402b802ca127149c2f95091933621da4c1c9991305423e70d85f2a11b259c487508b93362282844c7910fb5421e09683fc914f014c1b08172908f211c45340c383c2030a4acc98712b1222e01181b282cf059c44550858a1a420e4258890a1030a0c36686d1105141fe3688280a0fb08bc141507b825606a283cc42103f524ae4958167935625a20aac16702aa00b20b0c15102c200b283bc2a9062d07ee30b81faa0eb184c2b4507388e2127a838c4710da6127a82bc1db20ad41be11786d3050541b620b846090d7264c435506b88321182834c8b320cf26ac4954879930e21e246ec7910f7d213e42788dca0cb107c40b506393362422830c6d30501417e4b4894b9356252a498c88112d5212e4258930916b268445a505da0b6162a4a9c96d12a52126424894ea0b7254c4b688e6a0b3238c4cb892ea09b076c82650578c36415620b81fca0a7243c4b388a4910f186c443505191ae265c441504d8c3a4132827c909133625e2826c42503f9412e3788736a093235c4cb89a2a08f21244718382a08b0aa41895043909a269a820c3c9201540fe118823307f940f615482e0a07710ac80e5039920222064d08880a06f090420d82daa06b04cc10a48d593422352819c47308ea17ca818c7910f8540be2d785210a9140b61d78382a05716bc31490298a42161a813c331204b0aa420d83fca047074c30481eca04310740ad9004a03f07f40fc841d02e540761968382a0370f140e6501983ba064c10a496f933222a2464c84f119120f641e896f0cc523164c588c4917f26ac45f5017825600b280ac1dd042d267e4d0899ea02723fc808c9ab1115224e4b68892a01f0314170500d878e402e209845aa013106c16e488783b603cc21081fc909b213444341fb83b605740fd50078cee19bc0ee8215032a064c3ed500583b607ea801c4c709e5) (ReplayFast.packedGroup 6 0x206e35f822b1e8601a42348e75121e241c4b38999115e244c1349109093645941b785090ae63efc7dd81ad103a206c10b50a780d211a42bd82030936451448b800d132621bc0814b7f9e863dcc7da8fb31cea08bc36390a705023d941c9838f0af6080c2d2821116fd169e2d3849aa343041489f8916a337185c0fc48cb919622a28b5cfaf096645aa8ccc0410a7a04942418189120e465e4cc887a8cbf197c32c837504cd1fc62ae855f0fe23ec28c4c599072a06b28c0c35b0abe1f121bbc22b06ed45de3cc83fca2db013480b51558ce619d401650eb88d20df48a186ed0b4f455448d44ef89de13a42f940919f6e02442d347f18d263ef2346d0ed01250e66031916481230e6404884a7232a3ed21cfc79507f90e6632c868d0122197c1cc8fa700c2466c42c8967115e4664132439981221b1411791a123020242141c399073e0ff2048c6591f66018c8758fb3012245b4031868d22f202341418fa722ee3ea2141cfbf00c619748bc808d10b623f448e91431eca429c3f38fae81233ecc34687f105063e9c0318fa9012245de32f865910b2259c457826505ce0bcc7dd88ef8efe462a141c22f234208bc7da8fb300c6021c14147f180c6197432c917922220234429885b10b221444cd88fd12ce266441f891d115e23bc468887b093615cc3f88fa722e21e447de869322ed1fc611791a1045e1a0c8c486e704fe1d743f882e7064e3ea28c4d1791f524624341865f0cba1e443ed836f04d60e847b29183024a3d442af87c5067e114c1dc468d9f721a3c7d884a30cb23ecc031868d21d71b1c3618fa71f7e45b48bc90ea8d1b018c7dc868f1f621a347de84ad1f6a024c42d88fd123a45947df87910cba196442d885911fa259c48e88af093645c42b9857b232e3e9a4b8c99b12e2198a8d4c22f0501469e87c808aa34b45ac7d751a38aca0d6c3e2518f872a4652002c06308d215ec24d8913123226644c3885110fa022c00281888b4f3edc2d384a71f6a463c8ca5199a3320b9c3628fa905e6462c7dd43778d7a0dda049c0910002024a8c7c4a71f6a468c7d380612336214c4cd89090ffa3ebc8c2d185231d468e362822f230246867d7828d233f0e4c140519d88ce00dc24151998efe46747dd518b8de21d6a8a7c5730af63d9484bc1b7212d1f963bf86c10eb5169e7db87e50b4d0a0e048885b11fa24748c58281229e0a0a8c5d1651f7e1b1c234869907423d942bd849b0d6e3eec3bf86f121c609ac3ad517f856a1ce28b4c0c502411fc62298fa88fcb3ecc34c87f11f5e1f947d39169005e00dc019914722f23ec47a88fb508de13c4247856522e945a635f822b00c645a413282e708d20234888885310b621444cd88fd133225c448e90e51f7e1b0c8b886770f1a198c3a28fbb22f71dfc3ad516980c645a445447e580c611a411786c7214e0a347b2828107263efc8a187e512263ed44cc885122f51fc603187fd1f6a45e4046885b10b2214447e89671332247445787f11f4e1afc8728fbf0d86462c8b847f180c61ff47da9179011a21644b388d111de214c4cd890908d21a6411786c70fe20dbc1da828305ce3ea41918327056a1d742568fb10902133c39c86f10ed63eea3f8d17f1f5245e423487f0a32f1f6c1d08f648b4f3edc7dc85a7094e3ed48cb8fa700c246047d7919b10a6266c484919909463ec423380370906120429d853d230a14cc26e8fbd1ea23efc795835b06fa01347b281b71fa546761798fa8a30b119c8c2519b811a00dc8c7519980c208ac42988591336259c48488af04ce198435e8fbf09463ec48c2c037090614ec29e91851f7a0d6c7a85197894e3ed4362822f23023ebc1468281072646563f28fbea3272204446519185620ff28c7c4a31f6143e687c8908a31b07cc0ba5187806e14ea8c2c037090614ec2998fbd0d363f3a8c0c4a722d71ff47da45a79f723edc7d9846900c645ac8bc808d10b6216447e8967123a22bc2d3836f0dda3e9c8c08faf07260e447df91431ec946060318fb722f2023442d88fd123a11a48c08f65228621644b385a711de214c4cd89091f7e3edc1b784691f521fc63f884531f7a0ee434d8791067e1f14299855b230d46060319179011a21644b388af0b4e0dbc3768fa711a246048bfc7e71f7d1dce3ae86e68ddb08ac35f82668b4f018c8bc808d10b2259c46888af10b623f448e8853133620fc23480870b4e3d948a18fbf0ee63e9c11586bf04ce126c1328fa902fe0b9c17882f3001e3d0c7dd80b3103a206c86081128b4f21644b388d110a6266c48488511332169c7d781bd0dda45fc7d386ef8d8e429a376c85912ce2344457885b11fa2474429899b107e25c42348e730d8646042cc8fa70fb606bc11586bf22121e340918663093609947d4800f0dd61bb4377862905e2143c4968121134203143f0c85f016d169e234918d1f7e1aec87287e11f4e3ef434d8fa9230a1b1c1178fa905060b9c19383230e16169c2408fb0a31b1b0c2cc87db23171e448c4c7f11f79461e2418fb0a30b11447b95183830a003c10080b301f6044c7a147738d8e08bc1408283051a0b9c7d487731f5d4606363822f214e0e847d7828305ce3ea43b9c77308a60c9a8bfc6bf08d2216c47e891d093615cc0d6917d889218e4412517b811a45e601b9177895a3ec2880c22b06ea4404048516b9f66)) (q (ReplayFast.packedGroup 6 0x1b441c990888ac3020c83845558ac215528a9c543222b119c24147638ec61b5a133c22b04cd43961158b7f05f6459a0a3c1471f51429e00286c9214d418603f822f074244527dcc0050ff63eba0a3c1471e571fe400248f1845e23c2790c57b093525fe1159152929f177442cc94f132e257a0a3c1471f6a2164002859522ad23c61c8906090b3051c8a3885890bf1ad44ab48599f7e1b3c08f868d80fa41ca24fc6890d5e1d9c36b41479f6a3c847d98063000a1acc234868d028d0856019808c828f1fc47d781471f4e3ecc42f8f21093e08547b2809300c60014359885910a2259c4cc88af21ca1bb44ab8fbf06de3d0c47883d307aa083443bc41308c108563f88faf028e3e9c7d9885f1e42001424f86d50972001403190eb1f7e08547a8915b0f221a9c8d14215800a2e4c03190eb1f7e05e411586b31cea00cc047885912ce22bc376826503020bcc5b68fbb103a08520a3c0051f661acc2348f2100c6051c346c5730d1a126a32bc6d1233d051e3f88faf1f663c8400286d50cae051c7b246578fe23ebc7d9885f1e42018c0028469093e1b54346914309723efc368839307a60f5484487db08263ef433487990f2e0dac343865690bf3c8403180050d6611a4739868d09361264314809310a6216c42c899b11fa259c41f897f115e21dc7d3822b04ca255c17982e90fe23ebc0e181bd1ea23d9401981250242003c06284c50a1e02dc49689a110bd21de00286b308d2126c2b987f11f5e06f47b285811f7e1b441c9887721121b5c3438fbc90ef1de400247f18ff6001224fc0050daa0a743f88f6500fe21dc23886d30b2e127a43bc0050daa0a843f88f65053a3c847d981478972018c00286b308d20e440de807f0d1a126c2b981af035a008c00a8123025604c41008f510066023c429885b10aa266c47e899310ee25fc44c8f73028e172c31d84570449051e0028e750a66156c242814702923ef40f181e5067e1a1c79583d10dae03d421d876f082a3ee416983fc8fe3001436a829d0fe211c404186d3228e3efc2ca849ea28f1f8c00247f19e42017c00286d505420a747d984690d661a348a1849b1f7e15cc3688393214d195e00286b308d21a3424d857308de39d40e187f100aa172c24786310cae17cc27484e7228e3ee4047876f2233216c88c86d6a2bb446442d50a7a112456a7dbc76f0dad1fc623485330aba1fc47d88037234e120a2a9c5530be5261603080889303266c4c0486d933221b2487c9931309232e465832491e306f48c4486f8046044a1bec6310ca502464d588f107cd00167db8091000a243c03e8f4300ee3c840408f6501063e9c02d8fa9094e3ed4437809306fa214c42c8fbf1336259c48488af12ae19648c2490f810201dc0418f2100b601f47a18fa71f5e3d941ba8fa910df08ac178809321fe098a002c0911f6e3ecc00280751f4e01c47a18fa905e21afc0398f651ee612cc8538fb4829710f423040098a7a01040a440059f6e02444378f2102963e9c7d986bf121e00147d480791e86016c4ab88a913322144046917900123ed24abc22b22e500160a58f651f4e21bc02d915d1f661afc2348fb50af6126c489899912ae2144790800501160df40198fbf1ea245ac7b9515da2ba3c848bc814b010a3d944878fb31f4e1afc234805b0116216c42c88fd12ce2474457915f09354576790917900b6023c42d885911fa259c48e88af22b9457e02d86ed030204345b6515d80b63d947d9846922863efc361814b1f4e1afc8af490f9f66052c7d386bf1e4221bc234805b121e06f40cb81b71f6a3d44019808b10b623f448e849b22ba45d2487cfb302963e9c35f8f2110de11a402d8f65121e3ed42bd849b122626644ab8f73039246548b5cfb50c8e16d43f785331f7a1a6c1ad8fce921f45e404581c31ea245e47b286bf08d2214c42d8859133623f44b38909123a22bc8a1849b1f7e15cc36186ed06de42247de84ad121e3ec28afc22b04ca45c47d482e705e619dc7dd86e50eb521be8b5886e8b4f15ec2d3514f8d324156378877f0e712dfe35b8509220d21be4378079023d246633b875a8b4f11a42d3486f90de3eca487c6930a86120a437cf651e423ebc02d886f10fb1afc88045a78d7e169c40d486f82963e9a40dc3750dd9052e03d811e812302447908fb70956052a2b8c22f20c115b62b685e10ae1158e1018f42842f18cc329414b9f6e02447908fb322d612c47d884b31f6a0a5c056814b042e1bbc7d386bf00de3cac01e8469231e0f4c1ea84130ac60d6c8a78fbd0936457c29d45639ee63cac73a8f5103ee07945a942179f6e02447908fb322d612c47d8814b1e5600f405180ad09663ed414b84691cea3d94036857b042e1afc24d89151232266c4c3890910ee21f429d8fbd1ee6206c7a8835b07a60f5c1b78189024605cc0b6856320a9206e01e81250a7a07940a342179f663ed47b2857b1f6e024479082971f4e08bc3638281072616945c9414b9f6645ac05684b11f6212cc7da82971cea04547d48f731e8601a45bf8fa70d7e0bc48538f651036243c1e983d5067e052c7a8812b20f606bc31b843b042d052e0348469008214f429d8fbd22ba126c48a8913122e266c4cc899310ee255c4378149029616d4006821b020545762b985791f7e1b0c844490f8d7e08ac1b7839504d23efc458915d22c9) (q (ReplayFast.packedGroup 6 0x4940c250eb80da3c827d4c3c308b50b4e16986f5017524de01e84d90a3624e449b906321b63ea2872c06911520bd48d050cd86620d8a863c6d104fd431619c8528a17f0ac434050ad85ea1d2a853c565091d429637c80bb81760aca850c3d50295302e2d88c0aa1031b0434c877f0dcd41fe26b90d6a0df14f423f504f88860ff281dc1e903d60c125bfc3ed03f90e361c681ae80cf019c5bf4f7390be1dec7b9417d82fa2102818c449204f18e480a501f8c1a13ca7dfc6f112d9055e0ab81349ceb00f473a4fb38d2644525b6cb6d1f662e527dec41720093eee21d82109f730cdc09a4fb78cb2437a7dac8950bb93ece31982129f6339c42f94faf89b2437a7d4d0df0cb2441a7d3d04f1e553dce87a8f2a89d302f427487e89ecb3cac344804112f2418c88a4f518d66441a42fc06710bd3d0e35a82649e571a2436b4e778d661dec88390f30a3939d626c90d686bf0d7c2b349a193421fc2739c0d700592dfe48486bf05e226824d5c6332029268648e828104c9266e366827e93332f945c0821916cd265e5b4821f17cd264e03791709323018489d498f83b6407a1a8c6b506a126363428fb693171adc87245a780de169a4c3c22f210125d602e885e92e701844ab465f80d6197a4b6c46f2295259e03790ea92cb11a48a1481b80de206a4b1c2292149258685f90bc928f144c86641ed83a607b2102c1d5040908260ea82089017200c405423b845208ea11fc229047d07be0e981ee83e3074c0f8447d88ce11f223fc46708fd24161d8903a84170754105420783aa081a131c22b04c5126e234849a84cb08ac132449788d2125a433c90510cd2196482886491d324144744895920a2252444c905111123d64b688f490c325b4430486392da218a499c96d128d249e4b6893291fb25b4493484591fa211242dc8fd10b5210e4b388429237259c48d489d92ce227241dc98b107524964c5892492bf265c4af48d7932e235a4aec9a112b923ce4d088f290e3268443847e193421f82490c9a1124123de4d588f6825326ac094485d9356217246fc9ab11bd226e4c3889a9277264c49d489993262262434c99b10d1003e4cc800e8f1f26443c7495f931e1e3a4aec98d0f1d198e4ba866292b725cc33145dd92ca1772489c95f0bb923e64b085dc91ef256c2ee48f592c61772479c95d0bb90f9e47c83e690eb23d41f3487391ee0f9a438c8f307cd04a6438812890cf21d4094486190e604a205bc861016d217642e80b690cb219c05b486390ca02da41dc863016d003e41d800e9087210c0074845908a003a484c6bf00de141488348b183b6466a454c06916fd16de2db91368ddb01bc376487b845e448a41fc22d22511fc603791088fd311cc85647df8c5a431209ac1df02690ace11882b284ff08bc13f44cd88e613320fbc1db03ed07e60ed81f883ff076c0ff425b845a096a12cc22d04b10956116825484af08b412b427b845e09ea247c46f091d0cf6119833c8a6311d42984253845a094a109c1dd042508460ee82108ddf01fc83f459380fe1bba29fc443218d1206041906e81f30fdc1f983a4800b00147d980f900de12047d343d587a6104c1ea44998a4e167a241c18b005900160a3800509523ed2172c1090059070614588f0800b070400287ff0fd21fcc7d78fbf1f7a167485041c1800a07047d781471eca0b940368fb30952120a172c1c10b250b7e16f83ed05c9070624c814703823ed47b2806d09523eca24cc147038212647da41c1828e14fc0e091948a7f3d947d3853f1e550c162ee83e7060a258a29fc06b0a7d164e29f91a48ac701048a4453f828e126625480f88903051c00287f11f5e07048ab430b887e409a182c96d11f109a61458075045e43f43668305061609a21c5c2b5019d0db619f817281f3001407c87f91f69070603a828b0cad03e607c80050fe23ebc8a38fbf0382456a140c8fd116107060a381c1008e157c1ad879122b205c48189181005600a4212861d0cca199c0bb42698502041e1c583fc81f300143fc8fb5020e3e9c7a880051f6609a47b2915b1f5243ac7df8125000a1acc2348147095e1e447d88689008203e41b783511f761b243ed857306d90d46115848081f3001434486b301f20d42134cf5102f209a2240c2f30ece43da134c1471f523ed400286b308d212bc7d8868904d20db624d891b12ce25f41a8c7790dad09a67d4822b000a1acc2b982690dda09941b787cd05e6429c7df4269828e3ed42578fb1000a1a243598e771ce61f8c24040f9845600143598469028e25e44bb899b133220fc43d88a91226003c0c28269093203e4173918300e23d0a083cfb9000a051c03a828b0cae3efc8b581471f72071414580750cae3efc1178f51000a3ecc3598e750fbe3ef42578fb1020e3d940928581228a0db41b7827b07a60f54209835108720ff47b983030ac5041e0a3828b00ea195c0e2822f1f660e4413d82810d9a3eec08385932151041e17381ad040204447a18b7f0a12245c89f810689071ffc7da4481808211a445588b1133623f4484891d0902120c24d84990a7e14dc31484c110b3177442c8586a0ff08bc1d0907ea2e7450436b427d845e0e4c368827ca2d71fa47da516790a2022a32bc22f0cad429e8538fba928326844a0514988ce1a248a45039a0721162795cf2b1f693c862348f20a2bf) (ReplayFast.packedGroup 6 0x68625081a11ff615c43ff82851fb5478e0e08fa120e612842978ffb0392168c322862f181d475e027822d23be46c47f584711ffe0c247fe86af03823c9c8f18f49017201f4016812b1ede017c04683ab12fa3fdc3b28f2b0dae3f9c34391d72001478e02791df1fb20704793805d1ffe0c247fe86af0ece0bd404688550756233c4be83251e561b5c15a8fe70d0e20fc1b09000a3c312847fd51df9ffe0c247fe81c11e4e00dc7f380351f863fdc3b280331eba00bc35791d720021a1c8eec6d723b725f48ecc3ab0125475e355856506c2472e24780eb04b546c67ff83091ffa1abc0e08f270922018c8d891072222245c0178035006e00cc49d8fc31fce3d743558ff70eca43f428d8687099e12f4800855f091d46ee3f98ffaa1ef159487b50fd8d5e1d9428190fca3671a5c8c243099ffe0c247f58fd923663f2c4d08ff6a36746ec7f38fff06123fac35b81c11e4e472c78a807b23aa3f0c01a91b2a3ab015c43d51bb9ffe0c247f586b703823c9c01b91b3a22246c62818ff6a2db445486f85ff0a4245ae271892511f10c268e58fff03823c9c78a807d1fee0c24000805f00c23dbc7e5809310a6128c8318fe722d63f0c43d804f00a63cfc8d98f5ca2d73fdc117807d08e23ebc8b58f3f1eba02e48b643099ffe3f640e08f2706123d74019808910a225bc1d68fcb10a6418c8e58ff700fa3c542518fe723663cfc8b58fc3009e21ea8b5c1c11e4e00cc34b918523610c260e08f27061200dc4bfc4a31fcd0c267ec8fff23963fdc03e847103823c9c046885310a22154831896f119e24ec1d68fcb045e25fc79f80b9009a0c24016812b1edd25fe4bf805300aa3f0c7d78fe692ff3c542518fe71f5e3f0c43dc28922d50c260bc8fff1fb20eb47e5822f239601f4362847101720134184907d04fe00b419b828d074e21ec08943ad8d7225fa184c04d1fb23ffc8e58ff70eda3c541738325064e0ad422591d51f4211447ed83ad061246ea1d6c1f3009a02e403e8471207e00b4096814d02a60ff418183ad07a1475605c8ff701ea133c28f8fa10c8a46c28e5d1cb1e91474e15e80d2a3a30704793802f006a00cc7e18f5d239f0a4c34f91cd86ae09628e5c1c11e4e3ffc8e580371fce47344288092a39b436c45484a31fd5472e0e08f271ffe01748e3885121b622a48e58feaa3870d148e151cb83823c9c02e8fd9238e3ffc8e588551276129c7fb8ffb0eda190c28e51cb9ffe47262838ff6a38f07040468f26a38b1a5c86f51b78d7200c48db51c38d2a08fa7d7c6971f5d470626386faa37f0cc41d351bd8d26150c8d391149147228c0a451bb9f961ae413251b98ffa3fea8dbc2fb227546d635b8503222146ce0e08f2722ea46bc7f551b1894e3fea8d7cff7094e13648378ffaa2a7454c80051ad80fe45aa8d5c6d304fd45d635b90f180c600c428190f09fa70d548ba41c1838246ac0e08fd30d6646b27e9c1c11fa646b62598ffc9fa707042578ff71fa63f9a8b9c77b0dad43f68b991069fa73f643bd85591e7e3cac4bb90db21fa441c0348fd2a35712a47f551a580760af411e519f8082448e1a1823ea21301ac1ba8266a1fb14147e9c1151e9139de2a488eb9286244a185c6a904b1070678a8ffb03823f0c02488eb00ee43f48cf8ffd22123f2c2b88e770da609fc1858fd29cef467c7fe90fd03823f0c0248ffb1cee0962884c8eb094a467c7fe91232211468e20d903ca33f12ac4755195831e04d287ec1c11f860a547fe8ffb052243f28c7c295009201d48b551898d3e095a87bd0f71ff523ae4758ff69fa7095c73bc6a921ed23ae7f588eb1fce02b4057809903823f0c0248fd91e2a12d48b58fcb00ce3d2408a8f3f09ee13645c648eb89623ff40e08fc31ff61fcc80087ff08ca3f6a0e0cfd9038223ac08a8ff71e7e00ec15e84a51fd612c47fe868b0ef6258c3598b6da11625e436b48eb9fee3d240e08ffb11d619147d048eb91d601a42528fea91d73f6425284b11fd63ff42828e76838302b47fb8ffb03823dbc3e381151e923e841018645015e2db23e3cfe7046a3f6479f82df09ee0af426c8b9e83833f9c7fd8fd900e646248c78f3f022a3d247d08ff70c8a07047ed84511fa6225c4759195044a078c100919b1eba06d43e3519b80861a5c8c2834323072444423823e8f8f1f1c83d833f06de0ee27e9c0430d2e418c8459185222a08fc7ae8533067e460c7e941c19fce3fdc8cd8fcb0382164c25a519b9fb23dcc0338ffd09563faa8cac451044d463e7ec80430d2e0af411e88a5211a437c26c8ff6a31308d47ec80450142027c79f82df057a2e1a8c2c53d2229460e0da81bb22f146061a18fdaa2f33f6c1a18f5ca2eb0b541295123894a12ac7f38ffd22463fda8b8c77b1fed45ae363869f22b746a413f82590616095a8acc6ab04b1455e20a845b07e60b828a5c6ab04ad451e84583b3047d45163f69000914721e445151438ff23fea89fc7fb1fb544de0ad841d0c364012894c7ff1ff5448e35a81151e7e15643bd8fd8a2133fdc7f38f491ee63f6287ec7ff1fb50db60219115047e14cc1b64f738d6a3dca87bc7f3200143d62508fe71fee1d9479544fd91c20e0a27bc4f70bc613f24d0c6bf00de0bcc28189a0a0df01048374fa7861a1b3483e42e582560b9488e499b861a266a2accfa71ce9154e2ac8552a1e7)))) (q (q (ReplayFast.packedGroup 6 0x41cc2a08f5d23f240045c78ffd0d0e446425085c10b723f9c7fb8037234e070479380370b2e3dbc35a830900c23c5473a90df1e7e133c8f591010b1a3f6c0fa835702e144662a08f5d23f240040e08f27061247ec4cd8fcb00c2033c7f58b8f23763ff25c7c1c11e4e128c2538fe71ff600dc8d3853a8a8314e40678feb06121b2c8fd90730ae60704793899b1f96018401985411fce2e3c7fe84a71fee3fec047853d10ae256432185b4971f07047938033061247ec4cd8fcb00c21ad434490e31ff617042de8ff7011e2e3c88c50e38066085487c91488a83033c7f580570d56128c25082591ffa3fec3f9900106b24782067c539061247ec4cd8fcb03823c9c0678ffd0d3e15047ae803321c645148e7835906aa40048f3825724263ecc7f3846f212a444c05c82e0a4270704793803300c2469a8f3c1c11e4e00cc0308057237a3f9a8e7c0cf1ffa1a7c12c804f038204828a9c04f0241451687181c11e4e15047ae8033019e3ff434f83090d8247ec4cd8fcb0d7e14e411680611e2a005412c834f06b20d5480091451ede023c429885120c6436c7d990eb1fce12b47fd51458056008c099879b0d021be41fe830f041a044a871c1c11e4e15047ae8033019e3ff434f830923f6266c7e586bf0a72018478a91e7011e264442982e7212245140118015024604c4089825904ae083419f841b21c5451618491fb13363f2c35f81c11e4e01842a08f5d00663f6c047885121b6126c2b9896f0dda0dbc8f38539035e3e840e785c91fee3f64231864908a2330a7d9c5431f6515060678ffd061214e40e08f2723f6266c7e5806100a647e48e790011fb6479c095914510a21504047514582560c248fd899b1f961afc0e08f2700c225bc86d86ed09360dbc2b981af03721fdc7fd40cf83823c9c18491fb13363f2c030913f019e3d7402991f906ae400412c86870d563f9c01b808f10a61fcc8318ffb222a070c3d68b88819f44fc18491fb13363f2c35f846903823c9c0308033011e214c42890db0fe2126c06783592289033e31481c11e4e00cc8319153061247ec4cd8fcb00c203dc3a08f131e2e096402b804f1fce3cfc34491151cea033c290800d2425438e7d083fd028a0b3c0f28f3e8a8300dc0188fe71e7e02e484a4539a3f601e403e8feb03823c9c8718ffd23ce0c244cd8fcb0d7e3dbc0308ff7242a0d5c7ae8033011e21444b78265024a1bb421881c11e4e01841ab8f5d0066023c42890db0fe21404429909106b2400419f81490a72150290ac1c123f601f4871801104b21aac25c454183823c9c35f846900c208ac8fd80f706121d047898f17067e0d5c1ac8f5d200200cc343808f10a621441d59091108225bc86d897d029209943f891730a820a9c27f82ff11921772909d06300c208ac01b86891082445486f84c50bfe143c42588f8a3cf0c248fd899b1f961afc7b781c11e4e01848f350e3861247ec4cd8fcb00fa3fac35f80791ede0704793806121c6479e8808fdaa1c7004434f8257056a47ec03c8f6f04b20cfc184899b1f9601f47f586bf03823c9c0308f131e2e474490183591eba400409290e30eba3fdc7ec808f23ce214c42888550a0213fc848896f119e05240a286ed04ca0ca42a08539080a0de41bd82e90609266e03d899aa31b01348c68175207e39ca17cc6770f890bde34580350d6a01744298851211625bc4b1823f12ea3d0c133832d080e0bdc17c9211812222cc165520f867e48360e18170923319c448c520b8066461282dd05b0b0d482689c885ea40f190c28f40898d2a0d1c0449205914208fa901c053239d48061d5808c86db1a5c1b651ff8c6e40528fec28904b147ee0e0811e81bf01342378565005a123c06f8174a31b01348c64a6f8d56015c8ad40cfa0c60704793803122a621a412a8259056a015c0678fe708ce1a2488a8143027629bc42051538d061aac35491531fcd47e602986a906c209628fbcbfd0a26303a8fac94d0b0547ce04683ab12fa47c63bc8f2aa3c33f6c3ff91e0a3df1a2c8d251ed8d56015c24751eb817a1fa28f4c6d50f15479e0e08f2723a2023442a893b0a3a19247d05129a0e6165c89451438b82450a8f2c8cf0649478e359803523bf1a2c2c851d785660ff2856c6f905653ffe1d5897d06121acc36b87ff0eba3fec3ad855f0ec719dc33387c486130c240e091db1e4d0c267ff83091ffa42b47e1868b0d5e1d8a8e4c031011943d601890f180ba0232856d0ad1ff646c41d5897d03423cfc7ff83091ffa1abc0e08f271fee43c487a8feaa15b46c4428896f1ffe070479390ad1f9601841d68fd8a15b42b48d883ab12fa3ffc1848ffd0d5e3cac36b8fe70d061a1c3ff805720023f6c1ac828504b123c614288f0a36307040498f26a15b0c247fe8fff0ece3f627a4c0310d5e1d942c8d119011916362c8858d0be5228e451823e8343070479383091ffa06847e1868b1ffe1abc7ec876723b91e1626790de8343477c0e08f2703423d2402e808d03423d247ff83091ffa1abc42883ab130625f47ec87670dae196c8e490ac8343013c8d88feb08e208b403e80b9005a475c7ff83091ffa1abc0e08f271fee3f643c2876501260eac4be8f2b1fce478c02f80611ede3f2c36981a120e5478e7ff83091ffa1d9435781c11e4e024c1d5897d1e563f9c428896f075a3f2c369907323c6) (ReplayFast.packedGroup 6 0x119c06f91fb0cbe0dd48cc90df03123d7426c812300a63f4479f412583823c9c01b8ffb0a76400406a80cf0dc647ec34b8faf047e461488a8f3f067e3d7429980b90f8a013433f8793005a18d409585a281bf0c2406a86c1019e47ec0e08f2700b6017c03080631ede3f2c7f5830d051212042518fc320e614047fb819b01721f1a06ac30903823c9c7fe84d51f86035402d805f00c2018c7b78fcb1fd623c436691291fb503567ec80d51fd63ff406f8f5d1fee0c2436591fb00fa07047938033238e214c83190730ef6049425085c10b7a3f9c34490df23d247da092cffd01aa3fac06f8f5d1fee1dec26a8fc306121b2c8fd807d03823c9c01991c7075625f442a88cf10a2465c4b7885320e615cc0678ffb097e1fcc3ff805720023f6c14283591f9620fc11586b51e86099c15a86d705ce0dbc194865d08960f440a28f6f024a061c42082010166044a0a2c18f212a02e409040df9ffa44fc06f84d51f86014c7fe80cf03823c9c14283571f963f6435a817d12ee25ec4be896f119e0eac133836f07a2112c3bc91c7006e05120bec17d075646c20becffd019e13547e182851f961ad47ec835701be014c45788d104ce0dbc1e8844b0ef23cac0a2cfe7107e0ad419440df9ffa03547f583090d9647ec03e914320e503560e08f27092203540178037006600c47f38f5d1e7e037c0a281c30979051626a8fc30d563ff406f817d06ae05148f6417d8aba43da06fc4d51f861aac7fe80cf23f607047ed87f520020d842b291ed028a0a7c03d80de828b096c079817081bf02e4355846f045a00b40a78151239503560e08ffd0d6611a426a8fc3019e47ec18491c710a6214442a896f21b6465c467849b01be05e48758ffb01aa3d0c7e5807b061a0a141538fd91fb60dbc3fa90010d5205140e38fa100a60d84228825b056a0c8a0a2d1fb02fa080487981851eba048c0a2417d9382044c5b880b302f90e2e85683fc854f01ec7d341458abe229a06ac4d51f863ff40678fa101aa3f2c142913e81ab3ff435991c710a2436c24d80df0afe25bc8838629075625f442a889910a621a423491fb01ee0c243a08f131e2e08ac376843106f206040bf800f098a0a9c7ec8145207603520a2c4c510ca218c49a85dd07ce143c31f844f0449037e7d091fb1ffa1acc0e08f2709aa3f0c8e3885121b6126c2b98f6f12de037c7e586ed06de3d0c17383b9040201e442988692122215444c83ab12fa0e2c7ed90971eba3f644378f3f028a02e40d79095037a3f9c8718ffa828b25bc7a182e91ede1acc86d849b0ae61bb41b791fb00f23f6c84b8f5d086208ac883846901ee3c4c091800f098a2194431894911ce3fdc1c1877b22e60cb47958687028a05240f385af0a421512437c1e501a90ee603c886f036503567fe86b309aa3f0c1108223063e0c6c36b8f2b01aa1a1c7f385b1099e40047fd855b23d90e2e0e080cf075e0a7a06fd1fb00f213547e191c710ae23b442a889910a621a406783091f4e0c341428fd91fb6037c7ae838b00460674089438b89aa3f0c0e08ffd0fea4004354836f23f601e42488fa108a20ee419f838b1e7e02e484a84b8871711440f282210402044c00980b30716096a06fc4d51f863ff406782851fb61fd480086a9061247ec18686cd00f208b4029836102563ffc12d86891fce11bc06f856522260b84210817490e71a2c01a885310a2422c4b78963047e3d0c20382a5044d150601a90fb23dd13560e08f2709aa3fac0318ffd1fb245c48f144d5846a033c8fd830903821b2c03e907309aa3cfc05c82a1053a3e9c1868501071e044c31b90c08a033e9c18681a7022513567fe830923f601f40e08f27006a08d40678fd923de0a8414e88a51f4e0eac1c8808d00be3dba113c6b500c23d0c1138266819f033c7ec4227865a10c40f5c2ff118a21ca067c1c11e4e0c248fd899b1f9601840678fc3006a0234429908b03d6089c79f91a523de1a5c4bf8ffc844f089c0e08f27061247ec4cd8fcb00c2033c7e18035011a0eac4be8855113207ac03e8ff71f420c3c7fe84a71ff6191422b8540861f1ad43459172844f0704793830923f6266c7e58061019e3f0c01a808d10a225bc429908b20c607ac03e84711e2a0b9c18783071e8609947ec8ffd0cb2469425384a3047a08fc79f8ffb1fce0ad419f80b92416437c88a8f5d099e14cc02680f503e6421c8c641eb844e3fac0f5830923f6266c7e586bf03823c9c0678fc3006a018407b87411e263c5c888808d10a62144831908b12de436c11e823f0dda099424d8407065a10c4152862907ce21c446082ff063a478c7fe84ad1fee3f9c27f90df222a135429088f4844f3fac0f5830923f6266c7e586bf03823c9c0678fc3006a01847898f171ff602344298851211625bc86d823d047e1bb413290eb080e0cb421882a510ea238c1d9838283d7033c7e1868b1ffa1a5c7f38ff7095a3fec18491fb13363f2c35f81c11e4e00d40309111011a140427f885112de436c376826509363c8417384310aea0704793830923f6266c7e58061019e3f0c01a808d10aa22647fd8ff70c8607ac32a8cc31f42115c7ec41eba3f63dbc03c80f71e263c5c22585411e7e3e841128227041607ac7da4541a3f602e40898fa10402089229cc6311049033e29c81c11e4e0c248fd899b1f9601840678feb0d96)) (q (ReplayFast.packedGroup 6 0x489a92bc2a50595495639384f2a4a7148447b52518eaa492a927c6110ca548c63ec9230a49b05742b440f984d603e4189524b888e209a924c15b2485491e074904ca48b183c1be5243884a4012920c0e903f148fe1968ff6a47b0f0c231523b8f5e0d2a91cc52f026948de20b81e8a46b106440b5233863a0a9438580cd059548c60cd83a6a45f235c1a4522d879a443a915c43d08bd48a631a90baa44f056c0fb52258202113e17f844f0a1d488e21c9040a443103432f87af111226a48dc42f98d420be439c507b872201fc83d521f88261e9290ec1011fed486e90982fea43301fc13d52178d4a095290ac20b2427224c46351fb875e118a824d049069147a68dc904303e1479e306837ca3c309ac18951d1865a0ecc1a451cf917e0bfa8e5c6a90d4a206282bc0e920ad471e2d98548a3770a9418e82caa3731c44302880aa363109440b51af884a07ea8cbc3c505310f7e1ef82b70691463626084e2a30314842d78586a2f31f341c1517184ea44828a4c84312b545163e987d722871c9438c8680a27f027c0905129887a447620a8460a2330f0422d51098792118a87bc42101ce07dc0a68159012a02ac8898fa69fb3183c21186310886205c41288270e3a3f624e0c423138143ce306864ea077038c81d50e38552111c18b508784820d8a81dc0d90059405e2f484f891eb23d44d348018daa2002805c34b2003213c4a44fff8406143a7fec0eb02413fee09b817903913c9e2108f269fef10cc31581810f9a082c1c18feb91c6223a7f3c755088e0c4c7edc07b062d3ed62108fb49fb31b240bb4fd1846a21ba7e5c52b0269194631886509f8722244a44fb58c220bba7d3c0e703ee0b8416d81591f4d3ea6316810104153e9e35282589f4309041b24f6f8a4e16827aec2e105ba204c071830a9e7f039c8264f2781ce07da317c62f0b7e194278bc4c10a1d3c4e0b18366999f01ec0164b8f918a23924e0c60f12ff1ca440b495f8e5603ac17048f1a106143a476c6332031229e20c87a48c7f111431f48a186d60fdc16e486f818a0b7a431c16920091f1e4a185448f4b10e423045518aa217ca374c32d01210d061a082cc8cbf101c2ff80cd0cbb050c0f8463f822226aa2afc5c50c161942280cccf09ab0f3423144d1887a41b2262c3ed04ba0c4a227c8c912690eee492888486f71aa412a4309934a249427142ef81ce07f211dc4370776402a111c1790f920e9a110c26b062107d630881fc83d310dc7d4418980c206220f3c697234907060da911c82fb1a7c0248256824b467c06fc8a101250356026817503b607d42f940cf80f2405a05bd1b101aa02dc2518feb019e47ec0e08f2710a225bc06f8035006600c48e88fc31eba3cfc7ed828901723f2c40d8f6f00f204ac84a40df81aa02dc2518feb10a225bc0be88551132436c429908b1fee12b47fd80df019e47ec7898f171fb204947ed828d05263f2c7e186bf0dda1fc4790826509360dbc31484ff1ede15cc2ba80790772425c1008f5d1f42191411282230636079c11d88f311c224120bec0df23f60c24173830d1f96051635f8264824b035405b84ad237102de7ec81c11e4e3f9c01b846701aa033c37280df06121b048fd80f71e263c5c0928feb028a01ec03c8fcb1ede08ac35f81e910a62144831908b12de436c40d86ed04ca1fc424d8fdb02fe0de417382e90afe0a4c420875b1f8613143748ff70d2e25c47d79115047e1e944af80b6828b3f9c0928feb03823c9c01b80df23f60c247898f17028a3f0c34b81851e7e02e40be8f6f03d2214c4289063211625bc86d90df222a08f411f85ff080e0adc7fb84d104423f2c35f86ed0fe2126c1bd832d0c5214841824221861a0a9c089844322c107a606f91c682fb47ec0e08f2701be3f9c01b81451f861a5c0c28f3f017204947f5830902fa14042b98fcb03131afc0c3d0ef0935061687d91a482fb05147e18fe7024a070425b80c50d2e04947f581c11e4e00dc06f80d5019e02344298851211625bc11e823f056e05f40c381af06de0614376804d1f963d741469180830b070479380370d2e037c0468853211608fc0c3823d056a418c88a853321be133c42a889923f602e407a81e3030a3e820c3c1b9037a45e20c2c5cb035618ec100822282fb03547fb81c11e4e00dc34b906321be1344845823f0b5608a423380df0daa47ec07b8f13024604ac4208f5d10ba0d0c7d98995100105167f381251fd60704793803701aa033c37280df06121b048fd822d05120a4c8e38fcb1fb6214442a86bf12de436c44c910904ca099c883849b1ede0b9c17482ef06de15cc3ad83b90cf21bdc100820d041e3e842288225044218ec0a28f3f009e02e4016818b206a3fdc25b85cb0a2e144c3098bf2828b15cc06a80cf05123f2c1498fdb12de037c35f826706e20dbc8848f6f045608b40e08f27006e119c7898f1703ca07a47ae83e700a604ac0d7802d037202cc7fd800f0aea2182092c1c11e4e00dc06a80df06121b048fd847100fa129c8e390731ff63fdc42988510ae6418c845896f232e14ec80081251f8605147b7817d1e7e13648d7847f1eba14cc029836102561cfc826817482fb035406782891f9608b40e08f27006e037c8fd804f017200b4095819f1eba044c8c282e70cb209920a2c0d5019e0a4c7ed82891f9608b40e08f27006e) (q (ReplayFast.packedGroup 6 0x32c1fd81df03a20fbc0f08ea3185a00b4116822f0cda19ec16d8e6b1d0a00ec34586b520f6459c36b897912ee25f4845896f075608f411f82c3057212bc2508dcd1d4245d487a8226a53f15742ad8e23068e3aca8b3c0cb0c9a3a9c0f081df185a00b4336867b07de0fec11682db045e3a1435a907b1d463a9c3b2822d1cd608bc7428def007636e40e884af1b9a0184046811b01ee21ca83dcea31bde17c42f28e9d09ea15643ae8738985b3a8c3268ea71bde17c40ed85e503ba11bc74e84f509b2287452687771cea242c49d84d91c9a2c5610d851e8c9b37bc2f881df0bca0784616907b005a11bc74e8ea309ea13643268ea509660482326c5ab1d4617ac2f2864d0c862c5283dd07b1d4a0fbc1fd822d05b619ec06586990be217ac1fa85e5095a13d439c91558efe209a83dcdef045a39ac01d83ef07f60b6c33d822f01961a6483d86e50e72436454884b11d423734031915522cd41ee83d8dcd253e12ac75052a394b6086457c529fa0f637346f7822d1cd600ec8aa890709623a7494dcfaf1d4545561178e8500de1afc0ef81dd12de436c875849b1c7215cc0d9836f0dd941ee6f7822d1cd600ec1178e8507de0fec16d81db010e01845338a03019a29e408d90d909464a6c750506f83be07848aa5055a102281a3b9c6990ee6420475647738a061dcc49b4cb38cde1cf2616cc2d1d4a415474e8def1966373475184d920f6388c94e906ea0f700bc0298e6b253a3eba664ce3920f63a12659d0551d3a30b475280471c4614f42f785e50ad237bc75190d909b202846644c2da0aa032c6f783fb07de30b402380531b9a0b6c65992a11d5932ce34c85f10bca1dfc37884f50e7130b682a8e9d005e032c34c8def03b6388c94f877f0de2129c2598ea11d4643646e6805900c6136439c808d049a090c4298cb3185a418c0a1847ea53f37bc756929f00923734950cea322ea129c750529fa0aa12cc02c5055819637bc1fd83ef00ae0b6c82a41ab83be0fd41fc81dd035606cc0de83a4a0ab012c6e68699090e128c7518ea122ea41547564dbf9b7e229294bc4d3061a4a5c74940cb8196028c090529d9222216c049529b8d7e44ea2c8c0630ede1a142c85299810e048294bc0610d6a44ea94ad1a721bd4a360f081dd061a044a89ec3912279423e089908e89bb137486f51f38d8e09fa4c6d1db131936fe84690de8197032c503c5eb07ea209a26dc4db05ea0bc474a44db8be217ac2f285ef1c120bcc84744d383c2077408940cb87de0fec17085f10bca032c7548def09a613e473582c51532136c75144d39bde3aa41f783fb05c2077c0f0822d212a134c0168e9d08e21374347803d1d42437c05789111b9a216c94947759d120bc470744d383be07846df40cb89a60fbc1fd82e10be2077c2f281e101960afc1608deb045a425401684fb08e219ac12b8a071bee1dd458c916f815e1b9425c513b83c2077408982e72275032e26983ef07f60b842f885e5019613ec5038a989b7f095c116866b00592a660ef81e115322a6c0164a07940e136c26b8df2940f37dc26e8eca8e07077c0f08703005a02bc5344703815e299a065c4d307de0fec1708dbf0be2077c2f281e108de42540168a9d09f22a645338a91015e299c0ed8a070cf619d433f81df03c24a3455287030a2a37dc6eb80051dbe032c94a44d387de0fec1708dbf03be07846fe84d3005a08b473e82bd14ce2a741f783fb05c217c42f2916f09f22a628b7c67b0cea19fc0ef81e1015e4a3455285151df12a4625284a305392836057829c89a70fbc1fd82e11b7e3a4c6fe874103c2077423784711dae3ba401e86bf00de134c73e82bd0d2e08f4506889e89a73a4c2388ee900de1afc2378ed7007a19ac0f081dd04ae134c78382951bba02344288a0d92de255c132916f1c31134e74984711dd201bc35f846f1dae00f46dd83fb03a2076c1fa868923e6423448d911521be39d4883849b0bfe134c290862911e624b428780f705e20c4450680cd152147ce35f897d22e63be26dfc5f103be17940f0822f005a11bc238866b09f636fc6fe8ed71dd200f494b8e7d04ae0a1c1448ddd1e0e018c35991f2a52f11bc76b82bd1536136477c529380c602326dfc5e50be211bc27d8dbf0bca17c423784fb057e2a6c9498df309ae37da949c46f25254a5603181849b7f19ac238846f1b7e0b0454d929389ba136c7654dbf9be637d46f5868f04ae0a1c1448dbf1bf600dc031876f0b231acc2c85201a40225f2868c615083e4342537c6d3010629ba12ac35904a94a4606681eea51f09ac1e2829ea51b1b9414e822d005a092c340528b8e2e1c8c34052898a2617e406681ef077649ea943c6a30d42159a942c6f70be54a0e826804d248506960cf81a500594a061b09248a4ff0abc18b527d88de11cc279527b8bf2463293cc7210e2a1a0293bc7b30f721a020d3c4410c6e069c86052758ce219943e25273897e12dc3629072a4e311040c98210a4df1434936c84b12a149ae31b8195218149a622081a30421499e2f685e90b4549362dd924ca4cb26cc10e89eaa4c709ac18a5261812e047a184c605061246e292fc10f023d490e30e9242a4af100c18d9256a4bb18742128814a4b702ac09051b18c3a46c2924c6a904b50c6630e924884e30f141388298862b0c641f98314a4b305744585227883a) (ReplayFast.packedGroup 6 0x42020e2c121009608bc0ef81e10eea0714024802d015a26ea0e2c0a9038a1dd409083fb07de0b6c38180a325851dd6090804b045e37940548ecb0d1237dc06582b90de217c42f284f5038a0fec0ef83ef03c20a1c16d8005234a422c4bc80a1005a11c43358edf0e721acc3ae8f2a81530484025822f1bca07140ef81e101521dd41478287108e11c46714847908e3b4c73d8ab789b200f415e8697151f36fc11e48478be217ac2f285ef0ef62a3c73a855912221acc42391ef1f612a3e7638e6f0d6629368f7868b16d91dd60258775057102a602582b901521dd64cd811c8517112c1eb40a98242012c1178de51be60714147828b050e37ec6f88deb0152010c34481df03b6078401684711bea1acc8b9897920c6422c88a823f21a614cc19f81751bcd0ae62f88121009617941178de509ea0ae452683ef07f60a1c16d80cb01421dd2526ca4d0242012c1178df703be076c0f080a3015a41bc01691a91362396c0ef81db03ca38bc0b6823b0fd52936090804b045e379406581df03b607840ee8a4d0d4a012412c906f005a46a4238823b151e2ae426c92bd156e37a255cc47103b607745058e51156f288c54cca5304322bba547c5f10bca13d453d4a4d8242012c15c85f10bca08bc6f284f501960fec1f782db01461dd2505cec70a063b623bac1df03c200b433586790f121ce2381cdf7057a001215cc04b02420a3c0f081dd0be217ac2f2822f1bca13d40ef81db014612cc016864f14fe29ec5028a3d05722a22005c50309b2002a15cc21b0a26396a025c70325622a641f783fb25920b6c09081c5057212943ba804a8573048461492c915324b142f885e509ea293415c47758be217ac2f285ef1bea0af47d8470387de0fec96482db185204840e280cb07ea0c4455c8a0b09b61f9454782bd156e47bc452908d009639d43ba404b80961c0a55bce1705e23a42547ce6905e2381a3f2c6f10fc9282e0e28ab907ea0fec1888a9907de4b2416d812103b632b45478a0b057a03347388ab7094a4362656c121195a37960ef81e108de012c0164cad98522a6409085f103be17940f084f5149a028c0164ab987ea0fec1888a99024207146fa8ded1bca0bc423881df03c2028c966802c953330a409081c507f6077c1fa81e11bfe4b2c1888a991bda379428282f1195a2ae4671c0a100592a661fa83fb25960c442f88dff07de4b2416d8c29024207142f292d109ea338c26c80a303be07840168a99259e2c2a968c1df03c2012c01680af14ce29f4967c2bd0a0a381a966c0af14d5338e7378e0f1d120af428282f119c54b2e6ff92c902424ac496282b98146077c0f0802d015a0ae2962c0cb07de0fec96482db0242453c25890d8a5630fec1fa92b09bff0fbc1fd92c905b630a40e280cb0be217ac1fa85e508de19ac33c84f50e721d749628df31bda37ac03786bf008626846ff914f1bf63cac4bc897720c6422c4b790db21ae258c13287f10636144c230865315f94b161f783fb25920b6c2f885e508de13d400c8c290242071438192c5057a39ba55dc50505e22aea964c1e103be08b40908049258f00b405680af13754b1626c80ad13b12936238812107de076c1fa81dd1bea3b1c26c8a1d149a395c0f282191c5a276457481bf08b530a609080cb03be076c1fa81e103ba396c614822d0d4a012401680af04b2281451e82191376410453b4c299bee04840e283fb03be0fbc0f082db000a0af461492c3015626f44df802ca587077c0f08a6714d200b2614c1db008e028471781e518514b0635f9110a57b4af46fa49398512266a005c03d0a3624dc49c800b10d2034a95fc3cb05314af62818dfea11f17c41fd85eb07ea17942f781e103ba0c4c84752bb8bd60fd48aa5053a0a6079a95cc28d21014ade030913907594ad62538e8ea0a7414c7d752b383be076c0298357038605b2958c31309a54abe01880371be54aae36392aaa55b33d461a821b18f14aae14686e6a55300d40188deaa54f014c94052a592de25cc70b529fa4ee20521ccc06321de0e6294dc55b0fda3782907cf05093e3b3a8bfc4cf22fd0e461c882a0a41b3b1c8b38e6ea3c719dc39e516780c6478a8afc0b5223f1424872507b8b2a457a616cc2d0d9a1b2474c4c2d9e3a1b4474a4b8d8de2440a3f5c1db03ba19364d889b70432275215cca0d137107160e2864d0ff23a9a0e2c64d1d4e0ae47528def0be217943f5804b0092011c74e8e6b1c463a8c27a8e7509b2244442390d31d3607140548b8c8fd7193475382b921ea30b40178ea51b9a1fac04687fb20f63a6a87ac6890d163a7402b8e6aa0f7214c8459063005e1f8c75b8cc920f63a7487a80531c463ecc759879106b21f1287ac02f03b639ac02c920f047d41ee017805700aa39ac711823f067e0d1c7e78eb29993422c831802f0a66445474e80571cd64a7c11f4cb5849a0b6a3f5c1df03ba018c030805f1d423a1471c859703660e841c88eb70fd63a6a616c2b9005e005c00c8ea51bde032c0f081dd0d061a8c35286a11d3a39ac7598c2d1b9a016465a853302c24454488885b108e470c74d808d00c2017c6644cb59cd6076c65a88a5047e470c19f920d1d3532d6846929a985b3acc7358e9d07de17941fc85ef008e388c2b7836b0a860d1c0508cb485730ae475242c383be078433e911e857319347538db91bde))))) (q (q (q (ReplayFast.packedGroup 6 0x338c0309299018a07441a88dbd1b760044017804f011a39fc17b908e9b770d44775808700ee076c0f08efb0ef6459c73f82d901ea282e27884b886a31ad4030807703b607841798767075a0d440e288ad115e196c34482b5121e0eac3a5808d005e03d42788a0b1d95338e94c808700ee3a147458e9500c61d9c8b38e690d4a228c16c804f053e096c1ac8e971d1a1a1c87e4c719196444262ace3912ca3ada614c1770bd60fd44124b0b8d7e25ca55dc1770e692a767df8f0a95333a847058ea71d5a1abc52fc509222128be35c83ad04ca0bec70542f19d223a5424f8e88816b01f408d400f9c2a39046fb8e8d012600c405a82f1001d288e74682f11c29228e02788a284fb0fec1fa827d1fb6195a50fc5650fe63a0249cc5c120e5046602681188e0701c438148a38d4a0b6412b48478ca6076c423873b8e7621ce4398219043a28ba439ca1904362bf239dc1db03ba2924500821f14bd1c0e08a804a8cc30044022804a89f30fbc2f2873b0e721a8440a437583be078433c867b0059098e364875a83430264025407780ee3be20bdd0f90429032634a83471145003e0078850812f156c3e24077812e38640d08ee90a0a05ec0648dfd00ee014423781df03c202640578a7d0059068603b84a502f7025c08f414983be07841178083005901de03b85e50be213cc04b80c91bfa047c1fd83ef03b6078402282dd01e9040e34b8043019743ec11e40979d5201dc0648dfd0be20fec0ef83ef03b617940f082dd012e04546ee80cb00fa040c07a802d09e608bc749806100ee39f401a808d09460eac783897d061d040e065807d00ee39f40648dfd022a377401a8051009a3b5c71986970126214c1d5906312fa482c78184a71e0e4a5c24f8f0e819701dc73e80c91bfa0fec1f782dd022a377401a809703be078477480cb00c602347498851045e01ec86d802d00a2013476b84b91c661a5c0928ec10b260a34723899b0cae25940d040cb819237f41fd807707de0b7408a8ddd1cfa00d42f881db0bca078403786bf227602340088851075603d44b790db12fa13cc50f830f1e0d025e0ed85e503c2006493e80f480ef03246fe81df03c208b402780cb1d2601dc84a802d1dae11c4774806f0d7e025c08a8ddd006e44ea04bc0c91bfa078402781df00ee3aa4116802d08e23ba40658e9307f60fd470c8311157501de03b8e4702f63aa203bc077019605e404b81491c31025e75480711bba032c74980771dd2259c78a809301963a4c03b8ee913423c3c36480970d7e016c42883ab12de436c4be82670936287c1b785731e0e42243bd86d70d0e3c4204bc07700b6032c754817b1c8e040c04b8ddd0e060a4c25c417b80ee3ba40658e9300f2019c70c4103819237f40278ed700ee016c06581790292386408a8ddd0e0612e434f810304b1052607b8099010901de02d80cb1d2603246fe804f0be2076c2f281e100ee01f40408ddd1c32391c0a48ed709e600dc07a82b51d520bc47b9808d1e0e214442a869f0d8a25bc4678263064a0dd43ae8ec105261b9a0a4c08100fa01dc6ee805b1c32391c0658e93019237f402784a31e0e1ad48808ec11d520bc44ba877b115a22bc46783ab064a023415a8033107e0d5c71940cb819601ec03a811e820700dc90183591c6646f478840cb819237f4027822d03be078484a802d08e2032c0818287051212e2081c1e103be08b40648dfd009e00b423881dd1dd238642828a5303b6288c335906f04b246a472f821904762bba065c0c91bfa078402781db03be4254116802d08e23ba4335906f03ba045472f84b9127247f41448f0f2352140c511823b1531032606281031c322a74330817b1bba040c70c80c502923c1c065803100c2023442890db12de214c12e822b0be2179406284f903b6077403e80791dd2391c38184690d7e1bb424d8293030205fc6388c15019221020a4c17b1bba00c4030808d10a2436c4b788532122418c12e8661020638642f885e5018a13e40ef83ef03c2077436a86b51cea099c76b909523da01f403c85331dd212f4723870309364acc2ad85c7030205fc7198f1110322e143d481488cc305ec6ee8031020636ec0e88e7d0cc23c1c3458b0b1d2601847a4808d0a8221ca585c1031c32031403d80ca8cc3040c70c80c50cc22a76749807b0095198673e86611dae05ec6ee80610062040c70c808d10a225bc86d8a1f83ba128c2568ee91e061afc3768f21093609941b78e470ae60b9c1dc466182f6377401890531d5105ee0818e19018a30a2081c1df03c2040c6ee817b0a0a3ba42388077014600b4171c0ad015e26e20bdc1031bba02640818ddd0be2179406284f903be076c0f082e31dae1364585817a85c703141fd81df07de076c0f08de5212a287c58582e3019a2a720bdcb0d18aa00b472f804703ca38ca081c08701ee031408c400f845621b44b7826504c6040c330817b001d32b635a91de985301c406544d380fa134a5b6c01102252c8e10d8c8a95d701ec0894ab983b60774527ccc3185e086463949bb9d463bec1d68e8c91973a8c2818ea090fb293c575821d1645211e0ef81e1014602b401681dd24ca27423bac08323551c0e7498e471dd221f476042b98042007c378801107de179439b929f04b5071617988cb075902a62bd818880970484065804b057202a40e28ef7051e) (ReplayFast.packedGroup 6 0x388473486970126214c83191852569037e94c80df1d4e051c76980370d623a443c28ee50ab61afc030808d1b764a94428455b81be1ac4748806125323a9c0a38ed3006e021c03b855b011a39ec42986a511460b6412d9063053e0d5c1ac8e311f663c2a3c2c0df0d623a4403092991d4e051c769803700ee076c0f08785002201f42ad8e17011a39ec429885105b2418c4b780f512ae133c7db478588e2037c94c81df03c21e1473d822d009e00b23c2d2990d62037c7488ea700c2051c7698037011a21444b783ad1e121b2c429908b20c6021c0ed82350d2e156c14e9115047e0134718918502863c0449c8b528d63037c94c8ea7028e3b4c0ee86b108e20524026804f1c6239ec34b81250f0a3afc02f8e45227a06f40498f0110a6418c905478581be4a6475381471da61ac42388149009e39ec34b804d1c6200dc03b808d0206214c15a90632116437c88a8fb3047e133c2998f0b067e1a843e286770e72020c04382270f111ac60a38df68ac71414888455b828e3b4c1a8c697006e076c0f0830f811a040c42982b503a3418c3c280f4828f01dc0ef81db03c211bc351805109e2123c07a82b505b239ec01a81471d2208bc0a4802d1dca016c03d807f011a385c722885310a2422c86d823d1152259434a8f091e1a30b454e4147806a021c030808d10a62144845896f047a196434a897304ca3c2c70b82e70ab6134c25e40dfa532021c03b81db03c2037c0e8802f006e00d40a341d181be0d4494c81d1061e158c238814900a23b2a187c05b01060c3a0e8c0df06a20744358805b061f01f4751830f1d191ac60e880df0ac73a340308ea30d6a44ec187d2091c2907461a891db0106037c04381d1044f4a3408f41d19d46127c77d40df86a24a6441e80df00220144026804f03a2089c3bd82f1251a0c3c34491db093e3cac73f8e350d62049478e8ec3253a127c7d985631e3241ec907430f9cde1a2c76c82f78d5e4772178c087023d089e06f90f52532013c73580511d3a20f40268e23010e01dc25f809310a6418c8458cc91f6608fc759833f0d421f143c887e31d6d0746049929901be013c0268051002e20f41a880c5075625f44ba822700c20742113c3ab12fa214c831847100ee3a1474482f11c421dec37886cb1f663cac74b86b10d423a643c8868083a31a2c429908b047e258c20383ab12fa21444b781d1061e32b47a18db90eca0a9417b822692eb39bc7358e690d121dec35a86d681bf20f41a88471253201dc0ef81e10292037c26784f11416287c046885310a2418c4b78de921ae39bc744822d12ea00b403e8de4943f077c0f0805b00c200b41168e6894174a6441e80df00ee13c4267835108e205240438235053a287c505808c943f01dc27884cf10a60eac831897d1bd2435c1878e889417077c0ed81e103ba016c030802d1d0a3a245018a3b0ef6435c4858e4b12762c5206fc351107a4a640ed81e101ea0ad450580df12c5282e03b81e103b603d416c8471029239ac734877b00c21ad40468851075625bc4be89751e863cac505483d86a211c494c808700ee076c0f0802f006e00d40198149107a1a8c278848f01ea128416c8e79143e387a505cde505ce134a41ece6f1c521a9445182d904b60d5c14f4351a532021c03b83510de2377441e802f006e00d40198a0b03b6078407a82d91cde387c351848f0aba12f20a3cded01ea0b640a3483d9bd636dc062807703b6078476f8063011a214c831908b1bf603d415a82d912c620f46f94dfb899e435c6f64deb9b6e37ac8458df7010e01dc2f881db0bd617942f781e10d4613c424780f5097a156c15a82d912c63ec474080630d661a1c046915d22e537de04384b89b6f01dc37880e301ca013c0268051018a36dc6f5c853012536de03b908b1b6e38a49068e6f0eba1a2c11f8739068e1a8476d4db7a116418c03b8689222a14cc41e8e2d1ce23ecc11f8eef067e1a8404987c50e720eac3c8875d12fa3bcc3588f2a907b1a2423381d100c61acc046911110a20eac86d897d093637ec40288071b6e08a441e4ddd80ee076c0f08ea100c61acc6de808d10a60eac831908b12fa37746f480f521ea1b5c3ae84f89bd3133c27890d71d39377603b82b505b2258c7354dbd83b607846ee4a9992c643748834351a5320d441178a991bd636f477586af0ece37a48ed849e9bd301dc0ef81e11d8e11bc028802d1b7e016c8ef4dbd818a01dc0e881db03c2018c3599111011a214c42883ab20c6422c86d897d093637dc6de8dfd1bf63b646f484f112c637fe15a80f49bf718a4359868922e637ec86f4dfd9b7a18a435980c503a201440278ed91cfe1a248e291731bf713048b64df780ee1d9c281849f22ce37cc028804f241937ce6f681db03c203d416c80049bdb13c47654deb845e01dc0ef81e1000200bc0018037006a00cc6f487671b7e447c6f2807b005a11bc9068e2905b24a0476d868721fa3b2a6dfc5f103b617ac2f285ef03c23ec46df8ec69bd3076c0f08ed91b7e39fa6f2c1db03c2383c6df8e0695330d4494c807703b607847508ead0d66338c54c8ddd805e3772671cea1045e01ec63881df03c200bc01b802d08de3a721a8d29900ee076c0f08ce300c21ad41a88ea11d5a262c7058dbb119644446eec037006a3a747358dbf89e20b6407a4dbb80c20044017913a86a3)) (q (ReplayFast.packedGroup 6 0xad407a84cf038a0eb445688af12760eac28d808d0a0e00dc70741c59cd23a2401a91a7238902d60e28e6902063a22007c087009602d407881ab0006012c007849b00b6007c010807701be1a640438df500620234428896f023601ec74583ad1dd61bc43bf86c10585003e02d80211dbe0524040807d001d126e86c84cf0096016c00181ab01be128c2568df51dc200c4046885512761df4903400381e2037c0ef81db093600c40198003255e4aa46f384ad240637e46f8873b02ea0d8435e473b81be000c24d80310066379c95784ad1bf24aa49018df10aca1af63fb8e00800701dc06f80f1093600cc01a8037000606ac34c86bd000a39bc70f846f095a13c473c848f0a661594740873b1bca019c28290e51cd239fc11786c70de21dfc161c2c30e691cee03181df03ba3924322809310a2215c86d895922ca16d474187f70ae615ec7368e3700f20e540d946bd80ee037c078849b006600dc031849103561a6404381df03b60fd40f0822d11460b6412d86bb052603d42788ded1c523a2475c86bf00ce44047078e3b00f23944806802d096e06e43f5449b8936281a35dc2891145126e94c807701be1a64378877f09361cd407587368937037c36080770efe1bc494c8063011a214c428885520c625bc467875b05ce051417882e700ee03c40d580df061a392c922849b056a115c191449b9c961a6437886c10732126c0ef81db07ea078407a84cf09e23a248e28e69210208b412d802d201a1cea24dc02122150e6636086f10cfa19fc35e42c38de21af2136c26d062106ae75180f1107a3a8406f8399095a3a7401b81ab0d86232c83741ab8ee6037c1cc84ad1d3a00dc41e8ea103560b0c35d8e0b00f63a1435f849b003e008403b869907de1794378877f0d0205dc3c887350e6e3acc26782b505b21a4c5478e6a8d77007c01080371d4601dc41e8ea100c6037c34c83ef0bca1414046911110a6196435b906321be3ab426786f10efe2aea161c0df073206ac2568e9d006e3a8c03b80f1107a3a8403183fb03be0fd40f082c306ea0234428896f21b6264c742822f005a1aec70588a90a0a3ab453f84970efe1d6c2b982210fb51aee41e8ea1251a3ab435b8ce28357037c1cc84ad1d3a00dc41e8ea11d6e1aec0d5849b98e23ab20d5c83d1d42018c03b83991d46037c2568e9d006e232c0d58eb70d761bc43bf91110a0a1d6c1868e0a83573adc35d81df03ba3a144b38e39035615cc2e0849b035224741b782810dd9232e75b86bb00c6023488888510a0a436c705807918a91dce06f8399095a3a7401b8ea300ee20f475080630d3217c41fd83ef0bca012c6f784f50042007c04692a109b2214c4288ead20c625bc37886c1229e437c340877305b61a4c14982891d663a6c742879106ee3ada1cccea300ee20f475080df010e3a9425b88cb009637bc00f803122ea0e647568eb70de21b044b687ef1d65232e237807701e220f4750806301be1a6404381db03c236f427880f5056a0b64735808d0732214c4288eb72116436c361823d0cb21a54790911109363acc71c88cb0ae61e44756909f25761b9c3789103053120f641e807d1c160fd423880f102920fec1888e8500c2037c362807712ae37bc8db893892af20f41fa847101e205241fd807d06223a1403080df0d8a01dc6de808f10a225bc517893991de3ab241ec47101e20524742806101be01dc0ef81db03c2012c0168dbd094608b474e8e6b061f1a5c1874147899e37fa078c011009601340a38e23009e39ac0288e9d01be01dc0788ea1127220f474d919b094e3a9249cc14701e23a84008804b00a23a740278e6b0d2e0134711802f01be3a14030808d10a6418c253920b1d49156e36280110ab6012a078c011009601340a38e23009e39ac0288e9d005e01dc06f869900c61ac474d883d01e23a1475692b11316382a41ec28d20a91ac687d86b0828f051c50347e3843e08745a8427d84362d720a3c0df028e1b1c008804b0ab601da0a3c27d028e0044025807701be1a6407880111d1600bc74a92b10d6e297c704427d828e0044025807701be1a6413e80f18de21dfc36080f10de2005c00c86bd87de1794614427d84ba00bc00892b104fa384c70a89a11c3509f6030825d011a21444b790db075a26ec4848eea828f004402580df028e129c03086c5009e0134028802f002e004400c80770d3209f435e8e1f011a040c4298851056a418c4b791c5075a133c8a78e348d7b0184027802f00ee0234429885120c625bc1d686bd2416437c73c8f05099e040c15a914e8d7b013c03b86971cfe156e00b80190d320fbc2f286f10efe30a4078c73501e21cda13ec06100ee38a47378215256e02244288ed91db625bc37886810f223b7435e89732276383a0a3c0df0022012c0278147094e0144017855b04fa1f8c049885320c61ff475c91b31cd91f8e7678e791d7a1e1634b81248d631a5c8cf427d8bde004403b85eb04f9156e06f80110096051c03b804d094e1b142f585ef0ab6389413ec28d0b264ae413e85a320e1156e008804b009e013470f80511c521a5c717802f01be01dc049885310aa418c84588cf238a08f426782b5229e0044025804d1c6a1db41fd83f50ab60c5c701827f05ea141c3728d248ab707840ee811305ce38742288326828f037c008804b009e0134028802f1d12) (q (ReplayFast.packedGroup 6 0x15c41f45ef8c72432c8be90190d921f6a2adc43b24d513e6223875904de4112276c6072521139e30390392521136e80281fd01720552269c26b224106c631881b08937039c913445d81d2496222dd0b9040d11461f983e905b90e6620e81fa870f16b48144221887e08821c2c4c10bfe17721bbc19308820e8a1bac3f707d6090416e435186260c5c05c8cce864b18240f743238c3607f2187c73321610b0e223875510450ae63168825104210a43a088f104110a062248210844f10ac18d82a508b20f9c1b882fc838b013c16c825a8373139c27685f283571a845c641a1870e0f741c2414787c60f8447c41258c521484937858481e3418c845836c81bf015485340d580861a5c88a4081868e08fa035c0790225003e10c8d74800701ac08f800300d6020403e8dd5001e376403c8dc500f6372c35f85eb0bde168402d8dcd1bae268479089671bbe24746f182810d921bb41b790890fde3782040c00f000601ac6ec812100ee17ac2f28dd71b8e193c32280811ba612dc25f847101be03540a48289051a01346e48dd12336370a06fc06b0006371c1f783f508c22ae206ac47103ba376432281df03b6078437280df005a28ac52d821901aa27aa06fcdd31bb2373409085e50bde01342ad8dc30ad2377c29e876d1b5903561168af901330f3414c408183be076c0f081dd08de014484a802d045e0712035c703001e17ac2f280990c9e19840ef81db03c2077405780ad137200b42388a05147a2a2410d80df14fd003e03584a9001d01ae03b8003001e12846e984a71bb61a24238806b029200bc090804d1b86013c6e480811bc21a84041822f1b9a375c3bd81df2076039406a8ddf0d5e127c7b289790a66422c11f833f0f8a19dc3c484f881ab000c007806b0106089a035c4a11ba6129c6ed8dcd1bae1dec6e586b51ee63cac6e0897700fa25bc06a86cb09a641cc173859704ca01ac6e240d580fa4ac2040cfb3068e460a007c0030102003c6ed812100ee12e4351805109e24a6c247408181aa003c25781a101023b947508e8b1d8e3b7c08a8f731c2502061fd81df07ea078402280af022a02641888081024a03c453e8a7f005904965118ea281e30fbc2f583f50bca14147028461108d03560ef81e1045e035403a804b008a4b1a06fce5b1cae141470240d5801e000c0908ddb1baa1acc117807703be076c0f084b91bae11bc351805109e200b424780f500b601ec2ae82b505b237046e18dc90a0a00fc54c400f80ee17ac1fa9155000612cc2568dd31baa373403b869901be372c00786f10d82035437382931b92010c078889f120e02d48bf91c481e31afc037896f221a099206ac6c100ee1bc400184b3095a374c6eb8dcd02421a640ef83ef03b60fd40f081dd1ba203c406a822d05b2013c15c802d1b8e116c2288a4910e617243f540f182421a643738299045a0b64027825b0e6e03c493b40df800612cc2568dd31bae048403b86990d764aac06f80d5140e1e44378910301e337446e683ef07ea11743be8453160503566e88dc900861a5c2f881df07de17ac1fc85ef06ca37848e188a5211a44547d9853301aa370a06fc0770d324aac25980031bc61f9c6e840b580861a5c11e408183be07845358a6d0059003e6ea8dd71bbe26846e54003800606ac07880df00ee077c1f781e103ba003c0408edf016a08bc35d8e71006a0494775876d028e3b1c1a8805b00ba017c0168e131c7e044c2c98e57221e3aec2288b030dca29da0a3c22f00ee077c0ed81e108de13c401680f500b601ec15a808d1c26215417a91e4824b0204001807701be003c05a86bb1ce21b1c11781ab01e21a64378877f024a3b1c23784f10d020e6439a4125845e021c0ef83ef07ea078423b869706a2016c02f802d1c7e164c72b845b1d76114409284b713aa06e471640b58356000c0408edf001e03c403b80df0d320fbc0ed83f503c23a2c03080b5045a08d445182d91b7e0a4c07a80371d76133c046885310a2418c4b790df075a0ddc3498eeb1de63bbc378877f0d821e443be84530d02117458140b58102000c74580610356003c078807701be1a647388035011a21444b783ad1dd61bc43bf86c106a23b1c278873508de0e643408e571dbe03c403b80df0d32021c0ed85eb03ba13c424784ad0f860b0c7704081801e06ac07880df010e077c0ed85eb0bca07840ee84710292128c040802d045a02d41ba81471d963944253830f1d9d051e238814903c2077c016822d028e076c2f585e503ba00dc046885310aa418c467913b09a6129c32c82e70c9e437c26780f5056a040c1918325000a3924225851510f9051e0a38e8886eb08b404381db0bd617940ee80611d1a392c2538e8f061f193c161c645038b27ac5428a2b14b60a6410c83cd15f102d623880f1029202d4030805d1c1102d61fa847101e205241fd8311035607840ef8081005a08b41ba800f01be01dc25186c522f602d20a3c1db03c239a40e281470205020600780df00ee128c23880f1029206ac1fd81db07ea078402d808100fa0c4416184db016a228c16c829301ea133c1878037011a214c428906312de260c86f89bb0cb209947048e950cb61df4283874a861f38ec7448ed91d721ae488042c38d8a23ba05ac2c3016a3b2c4dd803722710b0e0ed81e11cfe3b6401a830e816b076c0f0876d016a) (ReplayFast.packedGroup 6 0x3be30d815901dd0c1e0c683069e331e9c6a34f158dea297a788c32d1ded3c3e200834a81df03bc0fc4f0d9a160ec46884f0b92961612784c2a5080e21c2783c417222d3c16205880a9d973b2c5e44f0388460ff2780c1431e993bee35387c49c331b8470c4ef9905e353277bc4091d3a3aa2779c71d0e5e288a718c44903ba40fc40b871d1c613bbe3d68dae8dd310c43744eeb8fb2453270aceeb1c2a34f2775c3b7076635621d2c33907493ba619683489dcb09ac21f90449dc31ea4710430f88460c3a76fc79d10153b761d88d6a9db7090c05282a09d3b050c74e4ed9866e0e9a76bc72710213b4e0bc87c912093b3e15d809093231afc4c84875a45e21d2765c3b717c93b1e5f28ec3906a303a414c44310511eae21b91188f431e843d586629d83050c3d6834a9d7f1b9424285c7097d3ae63ce8eb89c2b0ed46994dd7876e1162276d1bb1bae13b2269c22107ee134a183c33709a502fe18380be84c7432c8be900704c504e609c813f10890dde93881931c2a0dda75ec33707f93aee34f82589d7308d41a44eb78d3e0b7a741ce830bda4322759c14324753ab63e4914c9d531024301814303d925ce21989729d4f05e48a68d869d4b015c8ac4ea3830218ac1c18feb040d3a8646b888e9d3b41441a54e218c12104471083249d370b8416e830b809e0c2a74cc04f009a0d8a74bd1930fcd3a5620f8df88593100c1644a2f8eae28ba749c40305953a463e6918086cb107c1b288189bf7091c6fd4e8f883e1eec30a881884af095c02483629b9b37345f24e8d88561162745c6770cde1f6a744c4850add3a162dc85271d07121483a4e818da21f6a73fc231045e0c4a12bc3631cd6095a73ec26f062939ee29385b90c2612142b341a3834606740164a6b9bfa29aa73cc613212539c64178c109cdf10f443b40bf817e42b2736c61d03b646c471886f1219539ae1b186a906cd29ae5358d949cd3103c165912f101526ae19889aa9c8f0a947234dbb826e490a1b2c3650d4a36ea72fc6e5053d396e130825f2291395e31490671296175e28785d70b0d39464178c669c97135c3b94e478e86338a722c7cd0a4216bc0c085869c830cc44334e3fa15e023a710c8891c41385670a83a69c771a843c0c69b0f01380e3a68e029c7318e48194e378f9a116e290862b08b538d60388075062138ce0cb917086a70fdc1a982dc9c6345f486586390d9237fa717c019005605ba716c41b0f721cbc4094e298822408a712c6352495388e19883a29c4326a44054e1fa18201e480a4e1d85e63e8a70dc7bf06c9386636d86809c2f0fdc16d4e158da201ec13f4e1391be21fa707c741104d382e03a90c69c1301d48d44e01888e38020b4c61702d1381e4178d2e930f18e4224898690531f644144e05880a100c61b4e038e2e4702700c7590eae34922eac72b05bd081610285d5041137f64178dfc9bff40cc0bb4a5b8f76296a6fec8351b6937ee0af83629bf31c9c8584df780a215a26fac1bd218137ce0cc849d0b4937c61198db69bdf410c1924ded8bbe405a102c1d5202222fc1028090890706442414deb8f9245f21bcc2a506f137a60c58fca9bcf05e48a64de58b76149c89a4de383be0ccc8124de18b8207326efc24d02be0da26eec5990b95376e11a83629bb3495c6ebc8b91109375603f827e9ba718e480c4dd18c3e17ca0b2c7bf06cd054e0a9816500592576372895c9b9b0ed45eb4dcb890a13da4c3c98700f6409a6e4c8ff1b8f40443ef8da69b8b03141924cc987ee0fb41fd8cc89b8730240c08b808493092405882a09b83053c0164dbfa18240d40d74dbd866a1e6a6ddc36506ce014c12b4b4196822d143404db98c0a182462b4db7866600b2692c41b204a40fc19a868099c71f7c21a921a86f3473c43f420585fa0de41024a238fae288a667c31318aa0c5a664d03f217e0ff2656c42f0856322255dc42d157531c603d865698ab01ec8d44c2d8eaa432a614c6e50f152c56120829c957710ac6884ab9866a0ff254ec6690cca1f6a54cc3fd207e0ab43404a8f849e0b7a53fc051091d29f601181ae94db1e5c3404a6b9056364a52fc0bf0565296e24285c70ad90d3e1a783fc947b1d0431c8449105105a60b481fe945f1d643404a238fa61a0226dc61709b5287e4178d3c94171d5c8e049bb8e82432a4d5c44107f9264e15686fa931705e48bc4975890a400a399c41d0e6525ce0c0862b040d25c615782208f471e8c4b8496791fa22ea4b2c23505412576058895784820a8249cc2a905b91d3e3a787530d01247624d90f6811300fc04445ef8ab617ba465c40d251122b62fb91c687bf101c1ef489f8d6645ca43ec28923590e1e311838681031a540404867888648c2138c09b04e12196293924c90c7043c93048618a2649ea42ec41b1f41211e01d8fae907f01048c2438d82620e320ebc1d710cd20f60eb88608253075c094478f900a1e3a41dc80512b907660ec885c8fef076443247eb83b220ea3f0c1d90fc11f9e20684ec864b10441924773808647120a2c06f0289095635482548e97106491541c180823eca039c07303811cee20791b885df108417747338c2e218a328c60f0ca11c0e0278fd28d7b10ec4d546b98a121d8435b82f50dd61d2a330c41703f5071635281c481bf1a9c06f414988e2052232dc057229505f614a817c8c8b)))) (q (q (ReplayFast.packedGroup 6 0x4843c58f21052e0f4a53bd16f14ed059e0b387de98431c9c8d84b2f88e211d42d583550c6a1682529c6250c4e294a0b3c1670c952a2659791e5184248f4544919ea3fb110c31c90c122fa0e542314c2198422cba8f2cb2f184244348bf919f905a27ea8bfc0210cfa009c8bf80ad023e17042f78faf0586044a610ca89105a2c22532c82d14c92cbe8cf843d165e30844ec4b2fa33e10f4289906b105a2cba610d06d0032009c056911d1841467e8cf8ae893bb031481c49c58c4e27644e289dd11e31f7c26081010a2623c250ec5fd0bf228724f4c5b113d1478e8b7917f07a5471680c91c522f9477e301902f8f5a40ba58cc4230e52204a4bfc42312fd2a2630c8b1893df27bc8b78a88a3bb3aa47e18548a3570a94671c10119c52bf679f8afca31b03145a2c51523192bf6923873893df2d1457e8463235627ba8edc66b0cfa1f043e286150e5248d28ecc1112061473e3aa8316a39b044c7a451c78e5246c20ffc42503fd4716339867d23871f6c8e0c44924d546f605681c6a37302b425c51b78c3649028d9c6150add46b619683b30f9a3a8a8d5c3cd151146a620c814a90bb02b40e7437586ea21728d2c8331605467e2898aeea2ff11c4237917e963311cc23792549363275410c89b0852b0a5412c4aa7954e19cc335847108de2c62594c1db0c221a4258ccb29096d2a9e238846f09692a6e54d8b190e222a9a54dc7070e122a6a519ca33147320ac51c5199887647fa8cac2bd1c413cee4db89ee95a30af479d45438c6a17ca1a3c543068e2b428c2c4452029460e306927ca10f0cc420d9086a2ff02b425b516f88e211bc8b7517b889221da594c0af0dcd2c368bd8b0d0a322ca28bdc5130a2e2c62348c6312065032e34880caa2f3086c5b44107871e041a7afc6650cde1ce2789c05f223d1eee34586d68afb105c3d2457b8f763c4a26ec68f09b915e62bc8f5f0afa3e422bcc57b0af23d8a8a8c69122a1293e4508a4ea2e71a2c44f5171808644520a4c057029229ba8aec6b50ef645728b6c0690a0a3d4226ec03d09b9417e82f864a9303014c8e647a3806e41fa389c9810f461c4a876d0ed092d45961b081c4a2bb1b5c8ae8984a2b34764457499984fa26628aac4191029454615f823c9e5b0afc796514d82de41040ba514b882e07da89ec6c10d9a0a7289dc4d70d1e441c00090de8233011c08c51358e561e1a723c1011c8d44be319843b2181448601b868f2229032e15f80ca86170d64185511f806a0232882c6bf2209446631f875aa22f2fcc5d480cd16d1159e3098566a22324c4325510f8832204a789c331077e3c4a886c4191bf1442e2238822a2031c6c8e050fb8e5a1edc40c50f780f647ca722c62b1c89296e0b18a5aa1eb00d4949452b880a14aa7b2c4331ec90c1e1e28306a1cb105c88d4de982a237a2505c2b1141536e62fd8db8810300fc04050dd882a445a86cc69b25550fee1fd80030dfa0fbc1704e7f806a0012113c8c7044d0d4673f83509f4f10847d342e580f20b9286bc4672331139e20684e6936f26dc10d89b0a07310340f748738c7621ca295c40d0a5527f64fe9038a1a7006c00880f494031f9c675452f829e14ba439c8731492087c5004a7f89e229fa85fc40d03d942e620f8818a12308b484850af8c3a2062856c5c70979429e8f684b88a57104467c4169883a05a20abc52b02ad26ae0ee89aa9d1f1ca4747509580a215b20a9c1532009377e20d824d1bbe0d4c1b15093880a07ba848c23105b9423e2fc85f71ae132ce37e80028a5f14bc659508d8db641f283dc6a122a21cf264ec5b10b6632721a9c41b06a541d620f9277103141c630c84f2a0df19a48f150558c3613ca813c22d204d3a6674c80f4a0a731e43f38c1ea09f039401643338662110c1d141578666055a821c66d0cf61cf2659c333232931663328cb2982b17ec2fe85f918b1155e1f885288aa3155c2a84a9988362a62450c8a1043a087c60a5039948a086c50a49fd843a087c4fe5035815e047a450c8a118dd40a66ae89731b2137060268dc0a04f08bc14c4c2181ea0482591cc211646311a610c21d043e3082450c21b18551f8e20d88a084fb1f8c13e87e316ed29fe3518a7e98d731ac637502388861f4c1d2501782ce081a1aac5b10b6630021a7c355069d401e198904ea00716c42d98d849fd701e403d8e229fb703347e9c7a71c413efe2fd85f91af136de81f8db707f9386e11682331c353ede12092be864703a41914e1b8cfe19b470d4fab8f4e1c447344f319e620b147d54fb388560e026cdc5fb0bf217dc6cd4c6d8b662f82635cc6d063631aa0b2ce6b02c93ec6311858294fb006c53e43098e22103c1844faf8cfa19cc3ed4fa1a32625ca7b2c62b0302082a7a4c0ab023d13b6066870b09d93d0e30a90c310293bde3d68ef69e33105c88c4dc39b862f5a57ec83515f93bbe78c8eef1a993c663d48f1890cb185c43246b1806e1ac2795c6a504b504c609883fc8717008c19b838a9dbb3b746a64e6d8892076c212903f1cd90e6e076815903ed04c61cd81309e4306ec8604a6d8c6a209a2e8d03314da17ca19ecfcf104904c6098833c848f0f2c12380a505310cf63cc833c86870cb420481d3054a10c417f81eb1182230c2e88881116a238c0f882c706860e0a751c4331d45197620486030cb93c760e981d51849) (ReplayFast.packedGroup 6 0x1a0235ed12f15fa1af2326c2a920ee0c4481e864d05b52d3e922882f1ad92cbe318843d10492ca631a88209647107c40a4b1fa0221f7a586c6310c1e209455a88269613180c0a191dc85af250c44742d18c8a196c1ac829e830f0b4416b83fc814f00d40c3409d814e02740164b03806e018494a4afd8172013400c4aefa02a2ba61f481fc956b1b2440b86f102ed06ae0d586f10f621cf229ec6970a7a45c2556c85f21fe43c2553c6f10d961a0254dc4f70c8a001254cc5210c461612306c60d0ca52a5e0c681970ce52a3631390170c950d7602782d506ba4922544d0070fb529ee0288a7f091e1a9c40c40cf8de602f426640198032033a0a9c01902a529de00c8a9894d3006483a4a65803237c2529c0191b6d292600c8f42947300646e04a3380323bca0d1c0190345120e00c8482945f00645174a238032380250ec0191a49286600c8cc8940b006451149fb8032451226dc01909b50d4600c835093eb00645c641ab803206aa4f7c01922851d3e00c874e834b00640d24161803205824f4c01924f1278e00c928a93b3006493b4155803205524eac0192075271600c8fd8923b006448e42e580320b924dfc019222526de00c9102936300648614961803225820bbc01902ed1a0600c8680805b006401642678d6a018401a89b104ce023c345914710a526c6030803522710a56029887a8093012414a417b82f6482a13dd0c7074e09ea078c12b036a011c07848738032409c70c477d908e43e48e4477180c2447a27dc4fb174d1cde78489008d23104406691e88cfb0fdc1f683628cf315449568c37043231ea339c01901b6413a0b6c01901c239ca08cc019023200b406b816c8cd729fc77d88188c9b00643528b8c8aa700648118a2e801f2c8c64c800f18ad15462a8821b043a30d22a8cc17043e31e227dcb6f04362d5227ac0ab07960a7a23ac2290d2e010c8a44473822249c20d4c943124503ce3188820803303cc00c89ef0352271200cc0190caa16f431888271042110c7d744718c7242ea237c0e705b50e361c683fc83cb10f441140f388de079407989ef087a2812237c0f313d1079607981a913dd03ce00c90bc805710dc83540278e7a1e1a00cc1e513de2ca400c40218b92195200cc1e513de00648c1860d0dfa03ca00cc02122520062010c46f143207944f7802b0042009c3aa8ab515de11c42398a4902261f7c4468881143a27045848dc5023911ce318847288e307944f7863108e22924239d1c513a911c632a85c9136111be00c802b03ca11bc4f74019805607944f786550cf219ac0108019004e03d40258a6902421cf4259878a88df2704417916f151907960d4802a80ef04448c2402b80ee27bc0158b0d00ee27bc33c86730cd611cc23781e524fa13d4075873709f627120f2c61914ed01de03b802b154e11c492281e50ee21df47be44718b9227d203bcaa70cf219cc03b9119248a079459485530d22182c2e489f514722ca43269183248a19ac00c867d004e27ec4ec89e30e0e44a43d380f5137e03343df8f3c83cb19e433586fd0e6a1834079c0030d2101de0158aa70cf219ac03b80f308e22bf40f2447183ba18e422490c108ea294a0f2c9ef235221ca079c9ef08e611bc8388b0c80ef27bc33c866b03ca01dc39b80f30e690796339866b08e211bc53289b71e76135437391b880ef00ac239846f20aa2c32015caa7005628cc03b8a6516521724326407783ca154400c847308de009c53d8b29151201dc80f80f49513183c53483ef102d29ee0158a64946700ac33c86732232299250eca19152e1f9c57441e58aa219e4335873700564914532402b887a41ac5978a7b143a10f42a886790cd600ac00c8027229a2ab439b8a890c1a03d454d8f371eae01dc0f28a32951319e43188a88955b19e433984fb914e1d6a03bc6790cd61cdc31880770c1a2a6c7ca40778cf219ac39b847308de40cc27d807715372a6c5a78aad0e162c7a53dca7b16062a9c23a8615196648d2581cb030c162cbe53b89ee960729ec33c8a898ce640cc3ad83ef0f4929ee31889ef0cf219cc3ad85df0aa219ac53d927d114e1cda53dc6790cd61ce491a8a77906620b45a74a53a2fa18e48e28ddc8aa3294c4f788330aa1294e2a89129248a294a534c60f0d2129964e289ee94a720ac41a8b088aa315444f786790ce61d6c2238a048aa717941be4551a48a2d3c894882f160511d6239846f08ea154c2a891b289db103427640f388e611bc30d80f309e9287620b86790ce61e943ad49b78cf219cc4db4a05906e20b4581906b169d27a641989ee938b20dc8d249b7a3b21d6a1a3d1111d51096622391ce835320dc53b846314ee10f48358a77140a271421e863b0352172c8b7853f07aa11820d4c9c50cd619f43df8a77087a41b45028e2f151209640d4917b23c50966335801908de08ec29f83c104b227a40028fe51eaa0d1c7f641a994ee10f48368a05136e2714544802b004206a45978f92938b29dc4e28a05a47a45fa4e2ca77087a41b471c89b714a62a24335802b003219f42378475138a29940b6856f0ad2476c3e085ab221a2874325896b110245bc5348a050fce29ea532ce6f14ed271653b843d20da38e42ef86150c2642ec9288741136e27145324e39887a41b433c866b0032009c0ee917b1c7218e486e91fd08c641ac30980f50e7a)) (q (ReplayFast.packedGroup 6 0x4bc53f8f631f1a017c2338697011a040c8da8853056e3e448318841233a1dcc26187f71ce617fc25385a31f36188429a85dc8dd71dc487f83ac85ef1d9c17b447d8fea3e1a003c4d70dd61d94357868908ce140c3a4913b20fe1dcc23e8915000e01047bb87131e9e47e47d247498a061bac48389830e911ffe3ff8f9a99c71fe47cd477d8ffe3e1a358c77d0d623ca457e8f4e999312b42598f8d1e3e135c347803700c64a52659c60509821772622c425215d2d3e34d869910212ba610982110bbe2ba25a5c55d14fd2d1e00a8011035d077e0ef89d507f52d0675284f68c9b10fc154831104ea108c32689d503be3af2326c423087e0aa41fd909d0c992b8e31a8ae2967b126c7d342bf857e000a54cc5ad1531283e2198a0e8d23181c3484b378286477a595c31d1c8d2c6e03091c895c7066c77541858dc606121d6c061075915ee20f857a95af186487d4acf8d36449a50cc3f3143113ae5a78c44819f13ac06740498d3e0122561c22b1cb5240e70f8dbe844f240c113438b83be0e2a557c15f1bbd054e20e81528493104475941858796092201dc03b03092aa621b8f18954b108c7184a8b879637ea542c635215236dc5c64a838c6a2e344124a818c6a29ce20c843d1477332485d46bda2c21af481849f794e2108c4fb45d581d617524efc44707f911be210846e935b26b44ef882b160926b64ef8afe8c9f18cc2e4864e8b8b27442e289ac940729d450182191475290652089d094e319ec5388aff087a19ec538906b15fd29c6419867b248a46a457c467b8cf619d4336867f106a20dc9228b4094c31bf48d84a3587620cb478749f78e5242424c5c22f0462262a4e5c35b07a1025e20f8096938f2b6c2188ab09373101430381ec9317111c4e5423394ce08ca2dfc5bf0ca908ce41782328b8b08644d94233946a19d433f8233043227dc53088ed052f1f6c8be4233967a28d4119829713ee171459b85af131517162e28a7293172b5c2db8b3706431484584429784662b5c51a8321052e27da190ca35167a08cc56b89b914c20c841f4887f11be27dc56b83b711da2b8c8b0842b065a262a4dcc32107d208bc118842f0c5627dc14b887f2022082407b89b90622040456142979d520a5c59b432196360edc4e38a61085e46b45718443207e29c4554832109cd29c6659909084672cf451a82330836271c530842f0c56479c540887f202225cc10389f715c605e45384a819636181c2028231045a07bc06282da94f31d0c2274363877a38e2119caa9146a27dc19089df1f2a2b0c21682a506c6277c7ca8ac30c620ebc1da823315c60fa44768827137229843a08ce286c7139c8f38b1a86430c8418d8b4b1f2a2b0a119c233045a0d8a539c63121e528d64178a3494e308bc119822d077e388c1f4836386c6058c70d4a678b7a1952520c9ad043e27aa4f2c42b085a27942228aae94570c6c22c49c783ba271a507c1811be127c630c8ed693cb10bc2158a40888b08bc11884451bdd277e4178fd8938f112481f49bd906e20bc5a349b9905e2caa384c459106e2aea0ffc61d03fd0b8e0579026852f171432a409984363aa2025c43d002e08c400f8233004a026420c8fe507fa000c02586fd216203d204cc2e30132118c4de89c70e120a5c4dc47098dfa1e2c38449c7815a026215fce49057e39324dec46301320b8c37e89bd14ce0a5c3c549bd93e22a9204cc2e308c2105c20980991516299c3888a79105a479c54240998cda19fc04c87c11f5e26f400b822d004a277c7d682c113ee3cbc41689c701e9277e00b8025058a0afc79980f513ee20b44e3d1e713d516de7aa87a9159d0b8e001903f05c6283c20b841307fe271c04c8a710132280c7c985b693971d5418945b788c60f0c04c83af151629cc304832d101626744d188df11ae3acc54089cb1476086c7008a850b6e2a0a4e5c67f0bdd271e20b89ad082628ac0148463075e0ffc00f89b90782271c4fb8faf13961824405832d133a268c46f88d71d66277c2db81af13ca44bc70089b29bdf04441884a2b93d620b44fb4a0f882e104c336867f045a283c0578a0314e22a2c53387c10f523dfc8ca8f74941f105c20983ff0cda19fc81980990f82283c8b48dee941f283c51a87a9105a3e7c51591e7208537be4fb8def0c123ebc4055033882e104c1ff8a0314e22a2c3049033111226a43d48f04a0672a2c304916903dd0266117822d013127f64fe92a31455407e0559026a03b10ac2168aaea02f075431684c122d53f960ed8425207d3f6641a8b4a9f5f271c3d489f69f2b18c49284f938f522a2a7beca8b105e29d27abc837150927c64158aa88e1327c438489f69eab2b5c3d68b36959f1e9c5674f43906e20b45824f3b8e2a3cec41385df0bd2205c1f686fa9e770fa41f988170bc61bea79bca0521453c863ea8b289e230ec47884efb8a2a3c5a779c0a504860a62739c6c50d1938e613590989c6f18ec71b91f717e538de28b851917d538be18b89f50621386621d906a9c0306041d987cd086640726f8c5af1c6d377619883bf06cd3716401860111e53706319860c963f2c7c43f4db7856244026b6c445022208425a7cb4f1ad21344692c8371ab52d3e2688b4f1ab5237634d88dc99932ad441246bd821200620fac4170c2207d435e9004986b1eb42a44c17905a35b25c6c7d50fa2) (q (ReplayFast.packedGroup 6 0x42c7cc8f9101663d04034803080bb01d48f982e70d8e382421f8e65231e3ddc023822f00023e347b183a7066e00b405984ab1f323e4403680311e8202e47c08035956e3ca2018c5052342125a000c0011f3a00c42588f1e800300d47c88f9900023ddc02e891b12fa45cc7c0405d80023ddc0188f1f1f3200d47c886b322da3d0408a8f8104523ca2000c0311e3e000402e8fa50aca037c953836123f2221c058817080bb00c478f84af00ad00d601884a51e3d00c602e8f9d0b46000402e8f9d006a3ddc9018f871cca01540338f6310fa3de4030822b025612b47cd822d026e398c733846900de3d0403c8afd00323ca405980c10062024c71f89910312214c42885730aea21a44b786ed06de0dcc1b881b3107a083c2aa91ed099e0344069840d054a0f9a037c0351eee01747ce8e65000201540338f6310fa3de47c091591615019e000805d1f3a12b47cd80351eee480c7c3808702f207340338f910b4a15e42d38f7905122e4a033c05d09463e7201ac05d1f3a168c02e8f9d095a3e6c0318491006a14d47bc80671ec615e4047885310a2422c86d90eb092e1adc7d1806f1e8214147cc406f861a3e043f29151016d019e29a8f79045e00040318067099e00d402a812b00fe00b487a80b310a6214442a8869211621b449d8f9900de3d042828563020a146c32c8f81063a08f2037c22f15fa3e048e98f2880cf00e4000805d1f3a12b47cd805509463e4406f8fa500ce3e1c34e8f99091e14cc14685931ec616942bc80631e26332c428885721b6256424b85130b69019e34a803521ea0d14902405d80ce3de47cc806f00ba3e447c0877b22cd019e0548067010e00040658f7706ae3ff432240cb9f32024c1d5897d0d6a1ddc3dd40a98002037c7d287f31f3615748f680898a6a3dda040c7711eed01be0378f7680cf0004040805d00cd020636a80871f0e3de414f82671eee47e415b406780de3e447c380671f461acc36a80871eee0a8401a899b1e82158c7cc406f9f0201747c880011cca1aac0378f8700ce3e8c0408f290062164405b89f50fea3e9406f92a70f2a1e4c0dc881f030d02067c887ff0d6600045a5898d016d019e03387fe80df0a144c0406780c600042ae8f9921fa45d43428f2914fe02da02ec4a119c5015e3f98f9a807314d47bc400180023e02019c7f91f39000600084af01123e740008f9b00723ddc02b84650065015e0918f9c80671fcc7d240019e3e00047bc80891f3a3d3c01980391eee3e648ae86870d0a3e9405b82d105b20482000c0391eee00047a080891f3a015c7d1899b050a1fec7c3405781123e747a7803300723ddc7328f99236a083201cc0011e8202247ce8f4f007e019c3458f7900723c7c03780b70d46015c4bc908b23de258c0408f29056a3e942788a7f03560bdc7d140579f3a01740338f791f3a08d402b86d300f608bc4cd82a70de20a841c78a8320e501be78f80671ef23e7401f82350ede4544452908b075625e43dd8f130d5e3d8c7d1899b07220a9a01ccf9d0072422c4bc84a500bb3e448b98f98807347bc261400181123e740008f770d1600e478f84a51f223e648b69141113d00e60008f7700ce3de40448f9d1e9e00fc02e90f10a8200e442983ab1e5202dc845897d0d4613c453f896301020ad47d281ab00af3e8c35787670f7500e60008f771e9e00fc0379150800302247ce8f4f0196000401c80331e523c7c05486ab00ae399414380750292228c8ad8f91016e1b347d185090d72262448d8f5081971aac02b80891f3a39940658f1f09d20a1c03a814922b63e4436680691f4614247a8915f122e3ca448788a30d7202da274c0cb1e3e02247ce80a99ef2217c457891b094a02a47c840cb81123e747328aad1ef2032c106cf9114de128414281238efa3e6a065d0f110a2436c054d16d1f3102262d18f9901123d040348f4f0a0a124473284b1095a3c7c7cd803325823de4045885310a2422c86d9107092e19642bc807f0b2647547c391231eed02267a7808900f201c403e807b1ec63c7c7c88f79006602a42ee40898bba128c7c88f8101123ddc2588f1f1cca47547bc8f4f006601842d58e631cce02a40c48f630ae615dc2ba808f10a225bc1d68fa31f320184047885121b61fc44b786ed06de051417383b9041e083417484690456015c07b84ff01960a4c0e781af0246048471f80c509d21fac48185f511f1032e8c48ebb0836048408482cf14a502267cc8f4f0a6a3de47c086c7045e00fc34e84b109463c7c0908f9100c646d406580891f4602dc7d286f10efe29fc27889b10e691afe84591508bbb12b47cd453580ce3e0215bc7f51f49019e15b8f1f00ce3e4429a84a51f1914d67cc85351e820adc78f8ab7098514d615b8f1f00ce3e447cc8f7309563e7215bc5351f3a0adc7c6869700c23e643758b0302063e8c26784d7056a453c05b4535856e3e3434b8534856f00d42ee8f9d0d160ada2eec0670b47128c7c8406f914a0eac878406780de019c78f406f9f3200d42d186bf00de26847d187710d82214c428908b12de454413280b705ce23ba2d1cf9d0d16019c78f8535806a0ade8ae8f9880cf3e6435f80671e820adc7ce822909850ade0338f41056e130e08a8f28856f2adc2588f8c84531dec526412f806a08a47a080b9018a398c733822f00f600b40aa8afd0246) (ReplayFast.packedGroup 6 0x3df401dd129009500e620e8322806f03346ec87e6806b280c05585c48067110c81f40318836401a00ccf43137a2be2006c2451271002e32d80530ad900261268a64800f0e741cb83fc80033e040068f79000e3c7c0008f8d006e002c4be83ab21e23d0403d8009097212fc3698034801700247ce8779007202dc0058f9b001a3de40048f9d00023e3424f8fa30d9a1a2436b86b31f22020c0048f9d00023e347cc80071e3e00dc019808d10a6418c73a8f291cca41cc067858d0ff61fb47c38fa50062203400c8f768073002c7cd800d1ef200247ce80011f1a127c7d186cd000e3c7c01b86890ede1b5c3598f9101063e643d1891110b600d6046803380be41cc2cb8f62801b001c78f806100023e3401b920100123e7435a800123e23e32003cf991f02001c7bc80091f3a1ad40008f8d0ef615647b9800c800f00247ce80070d663e442548f9b0017002401940079f0200247ce877900023e340048f9d0d121b5c4bb90db1f321564794800709523e448b6800a800f00047c680091f3a001c34486d71f321564794897920c625ec467908b1f023e6c25a87f3107e3e947a7803b1eee08fc078833f015a01141b6812d015e15c43ba843f05ce0e9c1458326800f00247ce80011f1a00f402080431e523d3c7bb828723f2228c7d280b708fa11947d280091f3a399438182691f46001c7c884a900ad001e7cc80091f3a00040038f8c80630d640e24019a0c6422c3b980d5016a133c29982b520f50036794800b822a3d02004c00b1ef2022400c8f1f00c6006478f84ab1f22012419f817d056a002c7bc80011f1a3e64018920308ca3d3c7d280410382241c485890d21b621ac43c89091e82045479484d901a6003400440318ffa3e1a00cc0191f0e00047c6800b1ef200d40268f4f00ba3ddc149803100c205ec347803880bb018434b817a809b00647c3800b1ef2480c0444039a10202da018cfa300323e1c0058f7900c200c47bb92031e9e0854428896f007100d600c8f871f36002c7bc84a71f2200d40188f7705263e041d68fa3210202dc6648f98806b002c7bc88af0756020445783ab1156418c0058f7900323e1c0008f8d24060a4c7a781c11f4a0c2c58d8f288033002c7bc806100023e3401b913900163de403080011f1a00dc8d380311eee002c7bc806100023e3401b80191f22129c7cd91871f323e9401d86590d1e099401a80b6807700047c690df107e135c26c8f4f016e4594794401980163de403080011f1a00dc877800b1ef21bb41b8814505ce206c0188f77220a1fc400c80b70fca3e8c01cc3ad1f01006603080011f1a00dc115868f2242437c00c8853130900d6173800b1ef21f9470e8f80803313043148f63045a00047c684671cc6399c29084790bfe244c4248587107e3d3c01a8053108202cc07e80191e8100d629281d7070900c601c800b80023e34005828f1e3e00dc1468f871f020a247bb803510a62154831908b119e1dcc8a880b5099e02dc15a914f1f461dac229800b1f020a247bb80011f1a079c79480311e9e0a3c78f8f99009a0bd4193403580623d3c0008f8d00160a3c78f80371f020a247bb822f21e23c4c7a08f6315fa00d47cc403180023e34005828f1e3e0a347c382890f0a3dda005c00b1e3e00047c680311e9e39947cc803b1f0e1e147bb805d00f6454c43d405d8016047a01dc00b1e3e164c7b1805f00023e340188f4f0082022c429906303823e9486c803b1e520c2c7bb8e4b0a7a02dc7cd9081094e3e8c8da8f90807700047c684d9108e137423f8f77016e14cc1ac82550e521cfa005c03b023a00ec7948e65231e3ddc4cd8f811f463e6415e80011f1a1db40058064807704547a0803b00ba01962558f9080bb3d8c03280011f1a39948c78f770d2e1b1c704836f00623d3c248805d00c712cc7cd405d8af2435a01dce65231e3ddc0188f4f0b263e1c0008f8d0966466c7cd40318d8e08bc0008e65006215cc01d8f1f096601d4704804709563e6c8f9843f0af204ac0da8073072e00b41729015055e179c2ef85e907fa030c0f9811906be433a01dcf9900023e3401b803b1ec6017c02e8f7723f23e94349808b10a6418c86f84d709b202dc35d8f2880bb00c47cc803b1ec6017c0008f8d006e15cc02e8f4113363e8c8da85611f2101760008f8d0d2e00dc046810310a6214442a82b520c6436c49d8e4b21be02dc267914f1f461da428388a90a3a3e4432184a71f3501360008f8d006e1a5c11e82b521be133c72580b7229e3e8c0268f4101723e0409780f4807700c42b986c700fe00ec8398f908077399403f82951eee164c7c380011f1a3e6411780630d62019c7a04031806243dc8f9877500ea01747c840319f3200047c6803124063ddc34b80430b263d8c01d8f1f096606fc7cd84ab1f2201b40378f410a0a125c48a9063222a14ec2998fa506b60f5c2be817080df00047c6899b022a3e047d18f290eda140c49b403b80023e3401892031eee1a5c02185931ec61b1c732805f00ce3d0462a83031f02041c01d808d02063ca442982b5017201340f981d080d303dc08f406781ee0bc2018cf8700623e4425387fd1f3500c60188f1f00c63994033807b13360a547d18f770d6e029a033c03100bb3d0478f806300023e3401b8f990a0a43b40464031845e01d402391f305ce017409584ab005a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x137c07489d6857f06944f685170a2627cc6fc89d6857b11a4235850b1256192a15bc1a513da20c426889d282fb0a842208617042240540ce85e901a605f414442a1821a49a214bc71109c90a5641b8a16851f18540a9428ba21a20cc518428980ca22c2143cafb114e2b0206fc5e902f90156212861d14f607fc02a80df091e1a8c622401f8876007c7de4285905e2bea134c17922c5099e41b8b0684cb06947368a5c8353119c236846b035109563a087c9047f11b4234846b0c52142c9368582842b11b42348214835317fc27081a90a8d06e6233846d037108f63ee854483af10d40eb4233898e0122118cb0f0cc2275a0d7c46d08d206ba117d26d0a2108b6039802d091a15a2115c18112e642dc2c242298f92160a10ac18923e9083e10c8a0e841b458c4818a7d0fd107d6833893e83e723ac2a341d78202075a0f3c44701e1069692281a50caa172441789f883bf1eb458441c186620efc43341af831225342c241a58382077c0f386091006069431981af0f8644bc0bc81d308da11a45908b2f0caa299c3e485ab1662162431481f2838307042d586548383079c3d381df0c0606940d7846708da151453381c083cf07d40d741c19286268c49f894b225e05e4319846d08d2183486e81c11bd616220e0cb110e762a820d2c1df03a606940f38a630c621f0c32a8a6714aa16ac52b81c10c5229420f3c04d035d077e0d781a503be079c0268a6283cf035470c8a3683bf06bc233846d03be0354319860d0caa437450d81e70b56282430287110f4e103c874880a83bf06bc0d284d113fd06be0d28a4703be06945238633035e44c458341af834a291c31987c315e6180c0e98aed0caa16ac2de81af0c522bda0fac04d0caa17244fc41f3831225320f3c0d50c661f0c51241df8052285a0ebc46908d618b4842820883a3274c57991af142d069632a85ab0b7a170c2e481a4838318040d741b98f4e18042a241b5888603c20d7c46708da11ac40187a703571f1c48941a588da11a44f389e10c5606944a685831c8a1f240d889cc834b0754236846b1b8a27e40d285ff0c06275c92389ae834b11ac2368dc513f2183c4a084670a8a1e743d68b231391068e2a585cf0a9d0626235846d11e503e621f80f8830f0ed41d98bbe82fb034c5bf80c282f7053406941778c2a05220aac43d083218640aa4175888e41120b6c1bd072a0f4a00bc0170c99058600b81de82ab005c51d4153802e29ca0a4c0171501051600b8a82827f005c542412f802e1af2095c01715f9048e00b8f36813b005c04e4119802e2a5a083c017154d041600b8b8c8207005c55a40f1802e2c3206ac01703e9034e00b816c81a3005c33940cb802e154a05bc01702a502d600b8a688167005c2e840a9802e2922053c0171471025e00b8a328127005c0d1408f802e120a046c017145d022e00b8a048113005c4fd4087802e37fa041c01709b5020600b89ee80ff005c3a74075802e0692039c01702c101be00b89e880db005c4f14067802e2762032c01702a9018e00b89d480c3005c4e2405f802e25b202bc0171361013600b89608097005c0bb4049802e1a02016c017005900f61cf881480770fac407879a804b07dc0fc83e9003f177c86040198dca283200bc01f002e009400c40298c66493a012c043002d007e00b801f08923f9200cc0290031007e01e80af002e007c012811f0076262c089403b805200ea021c61106f900ee53889ac806b02ac14e4029846208b4237804a802f00ec01a803d0052005c41b89ea806b00a44e8401793a2005c012823313ee00cc07a8a710c1e19b433f91310caa1c9c6fc85e91022025c2794033815e0482014c03d006a00a4119822f045a02ac14e86e50cf500a601a803d009200d4019803d0c6228543368017005219fc80f855f07962bc43df85b702ea3c045634035807a08bc116801901560a743728a70806700f4021803313ee012c01a901f078a01244fe91c10cea19fc14b404993ee012c80f83c515b60f2c563832d01560ebc307811f0c5e03dc57a8ff70c9e291201ac9f70096290402085c48067010c01e822f045a00cc01d8a4513fa00d42e2804d05320f2c56d83af158e047c19680f71fee16fc57a403380664374025403380862854019803d003e00a400c804900ae458c8be81af0b321952024c63b160a200c20881d3088a2ac4100803d0cda19fc80f80ab11da0f2c11283af15b62b1c3e08897113a226419687a92116234442a8121018a012402f8091054a20ac194405f8c12104443f88d3133a07c41a48f05027e4542024c22f045a3c8c7d687711f89010e024804280bb03dc7fb4049889600f402f8048809b00f4117822d00b901262258049248a27f2024c44b0cea19fc2248639008229048e188248067012401e8033009a012c02fc22f045a015c02ec035232e171202bd16322fa0e541714033806601364f2804b009a2b6c21991d91489013680e89c68067012c116804d15260afc019805713162ac421a8a450c7240644e8405780960b8c1de8a71084d0136217804d05c60f144d9404d885a18e480c91d913850126026804900ae2b6c4fb89ad0032262c5588435148a23b44e8405793ee2c142188ab1131620ac57f404d88524472024c9f7008708cc4de40418c6644c201ec03d008229d44fb804a808300f49228f56807b) (ReplayFast.packedGroup 6 0x2b4c72089ec83a307f40aa81f5106e0744133828b8c2e052413282e283a320dc0aa81f503a2099e2688b0683a307f441b81550c3a052457985f703a109968d8925d0e2a015c118c7511e4107460fe8155248604dc826842508ce11b423589d303a247040fd814d0a8e291c49f81d50c4e23dc92380d300aa06641818e3c83fb007c0fe883715ed07f6268815483eb20b40d281b989a20a120d7cb2708d211ac0d5c6250a1505560d28a2d052a06945168a210c4a007c513846708da11a42358635217606ac21e8741104a20b441987d50fa228dc518806f083205541478813143628943ce85130a8a07d428541ab834a28b42fa85fb02a628da00fc1a5003e28b40d5864903fa27fc8be90cb0f921d0411f8a208357007c15b81ab142e07f44ff8dd3142610ec8208469035e28dc20c911b079a1f34000916302da42ac7c741af803e07f44ff81b9034a28b431184691006458c8be8179215639540d741fd803e06ac50b843d034a28b431182b708da11a48208a11247a284c0c0858512aa23a470041b9803e069451685fb146e17e450d81ab0516285a0d5c01f034a20dc5164159834a119c236813702ba151c599401f83fa0adc0d2801f0cc246bc83c81fb24b20fac1f480e101ae04940ac81ab163a17e45a441ab834a17ec3028b1282b303140d2846708da11ac0ac8b4916262974551880303aa18ac38888f7123e13920acc0c508da11ac311815903aa099c401883111ee247c17841a9831a065c06941598462298a092cde9061a023c108401f856e07f40d4801f004a09940928e6d14a90496921904d026e0314233846d0a8e25144928e6d1496251c5284025834a0d6459985ff1625007e0d2801f0bea17342e98d9b204206ac5a4401f803e05640a68125004a298a092c01f029a056409b846708da11ac0dc8547128a2524492884f05ca0314073812514960a5c51f412581ce035c06281a5061a023c7dd823105e2049458942e582b605340ac8137034a20b452e8ad3064e0b5c3d78ae1036e28d48728afa85af0c3457441b994aa00961869030803f06940128b331672295400f914b10622bca00fc0e101ae007c1184025834a00945a48b1314ba06e407080d7024a007c57d41b9834a119c236922703ee2b4c21087af15461514873873a824b0694233846b018a038406b80e7011e2a8c6b68711158213944b39256804b06e416b8a63163a009407080d7057d0096234846b03f207dc01285df07d205e480a80f7165a144c09242d78c4611b42348231244e0b5c4a6858502f2009417a42d788ce11b44a085450f5e20c4564423181c2035c15f82f48373119c235914b018a038406b80e7003e298c51f8a4b0e22139449189430371007e047801e83530adc0fe846708da11a40ea862b05ca0c2c1ac82f705ae08c41ab8b1d0352452c06283450b0a2534490894716590d160c0923715c906a6233846d08d604dc0ad854703e62b644a2894907b60f8c492884f068a1eb40d484df058a0d321abc30b06b2119c236904d2486015409b817b0a8e0d6c49f423185ee07f415b830b06b20b94233846b167208c4826924300aa03140bd835b123e0d5a1adc62b03aa11b4234846b129623dc181858485af0b9416b8b391e7e2a7a16bc30b06b20b9431581d508ce11b423482d7209a490c02a813702f6151c0f983031e1624fa16bc46708da2aac48e80e7246e045c8a58ae501ee04dc7b282d70a8d0bde0fe82b706160bdc1acc5f70bf22c3a17bc2b703fa0c2c172862b05ee247c49f896906b22c74583821d068a192a1acc46708da11ac8269243018a04dc2a38b0f06af298427242f786160b9431581d508ce11b4234846b129623dc2c282f706ae2b9c58e821d00aa394a17bc46708d2413417b435788ce11a41ab924305ef0bdc5834357818a04dc0bd830300aa0d140d48b38868b144c596430388ce11a4181430b85ca18ac0ea81a508ce11b4234846b16922ccc589904d248601542ff817b026e151c49f894b11ee1614181ce531d92080c03e8e1085cb18ac0ea81a508ce11b4235880305ca4084913849b0bea031447b891f22120bc44188aa3052e2c4a178c46708d62a5414b8ae685cb2024401862b03aa11b423581ab1b360bc447b81af127e06040dc841703d22b7a0d5c1a5166606ac56941fd856e069430d845d20ae03a481081fd209a46dc07783e9029a037c1818a5d16920b945998ad303aa06aa181c30305ea0c2a06fc1fd07d20c341088aef0322037c047430d821a0c32193d27105420c36084802c861704bc53143038c4604dc233846903aa0bc459c8b0703e60bde10e8e531cb2128472e42f183aa20c417842f59062291a115c46d08d208aa11ec46708da11ac10a88f7127e08f2178caf303562b22172c1a50c522c920d5c80308ce11b423586010f5e06aa171c83710662c02168ce530c923b320f9c46708da11ac2fb81f2857f023c8b142b7935e06944f682b70bf2275c2fd89f9034a27b4610883313e50ade0d289ed056e20b44fc42b7834a27b4234846d056e1f247d8895511d225344a084671cda46c492e89b50f3a1e442a289e121a227244198e0113e627343eb806e856f0adc4fc81a513da188c23684691cda26d415f843d0886274c4e6821d04550afe8d886fd084a1874233846908d6208c3a089db057e142c496892103fa)) (q (ReplayFast.packedGroup 6 0x11b40ef4215834a054c599801f032a2cec2d789ed045e101430180a51692074c233846d08d22c9431482f710fe24fc75481ed0a8a2b4c09b879d083e377457087cd22c6000410a90ab1cb108be0d281951676007c172821902f2297431c8449202a03dc592862908da11a4235917d21961f243a0822f0b15054e0d2828714ba054c5708639034a40644f64153834a02945a4861502a61e748aa8afb032a2cec23684690f9a0bd41728179164a18a42c5895511d243444828ad285eb06940528b490c2a054c3ce828714ba112431c81a5014a2d248aa8afb003e20d45528811104e2d0c55186fd0e4e1d54589803715810a1e0d280a5169218540a9879d22aa2bec0ca8b3b003e18ac10c828715c21fbc1154287834a2c940d280a5169218540a9879d22aa2bec4f682f5050e0c0c5a14287834a02945a4861502a61e748aa883515f5099e30a881510220fac396871b0116048c294808c82a706940528b490c2a065459d8b250c52099c57d841902a618e48688a5d15a60a1c57081e913d90a1e23684690f9a060482e8e0084cf06940528b490c2a065459d801f05ea099c57087cd106a2d0c868897f15a62a8c196828714ba077431c8c2d22fa432c5608e8b0d922a7418d8057016627c440880cf16260334799426984d2162a133c1a5014a2d2417a8b250c2a27b41338303834a065459d862908d211ac181901120ce0c9c52e819321960a043a080f70a210c9e0d280a51692007c10c87df15820c2e16187550fae1f4c0378786860723fc43f801f080a06940528b491ba6297410c842f08b225fc551831b0fce2b045898a8724a21d54931810f060e1c9c0688dec85ef18a4236846908d6419c4a5858502f20a042c180f70f9228f428842f5834a0edc1da8ad315c215ec4f6428784323a8a142c52d1b7906e610c87de832b065431a81a5014a2d2400f8825165245f41f4843d088e297457d8ac104320a1c0dc86f10e9a42c45a18b25050a2c4a143c1a522fa29740528b49102a18645898813003e08640d280a516921bf401b8aa316322d0c59282858a2a075a0dcc1a5050a2ccc00f81950c6a209421e8afb22fa297410c853f15c22ca40528b490f3a3c4456981b900cd0a160d281950c6a209421e8afb07ea0fa459480a51692149c30a9285015206e63a88266832b18d40d280a516921f643ea8ae1050a166c2cc819515a602f45998615010e040c1f7928500ae04149438810810f209c50383e9010e17cc3798816832b06940528b49083e0a142ce85990faa0bd414381a50c6a02945a481b9126a0a140d280a5169211a423587410de21d348588b43164a2c4c28a850b13da18b40ca42f5834a02945a4841f050a05e43ec8ae10f9223a417a82f7103a040c3ab86f90bca2b041fe843106560e0c1da8a8715f613544f642f7834a18d40528b49037342ec79d81b8832b065452e42f5834a02945a4841f050a16742cc87d5050f0414033881308ce11a435186991fc63f7c3f98fe0850b06943ec8ae10fa21f540528b49003e119c23582851666180c17a82f7020a02f4569841f1c5a019c0818aa31026186420686fd0e422c4c5a180cd09ca24a444488bd03de46ec1728286817b007c3018409065a1eb41d98143201602f217bc01f034a2ccc3018ae1014a2d2433386f105ee2b4c3e2832d0766443c77b82e515f50bde0d2874d0eae2b045928b430df21bc440e80a51692007c233846b083e040c40990b10bca2c4c1fe851506a62a8c20680cd0e1613844b391ba85eb06941428b330c6a42ec57d82e5034a18d40528b4921762bec3ec8ae10fa21f5400f8835104e2d0c1f4806f1e76204c082879d0f723c4456942e5803e069410c916314b90a163e887d5034a02945a48615050a01bc4088057052f1d3479d4285834a02945a48635051e06e61338afa814b06940528284817b007c233846d02861532052c1a513da069426a8a86803f02f40d2801f052e2ccc2d78b3b0c6a27b451685ab03722d2482692430632053405682b70332127405285a10f2e16920dcc0bd034a06e45164297834a02f451682970cc22bec172882f16910b960d280bd145a46bc14bc1a5017a27b2052c1a5017a2ccc56987ad003e28b4212861d0b56119c234866b09763f8c14b87c481370294183809b005905de8418510817b02f400f882d0b6616c441b8a37144a289c0bb8a16851706044b990b70b1502f600f882d017a0a2c17281d102aa47040fe861d0292007c05e82f5209a490c10e89d3093a05ea17ad04d236229fc23386431f150bc608281451652111c365875a85cb1094191846708d201543238f88856f034c82642978d361a64622428b8b662ce205ec01f105a0a2c05e91af052b16c459f40bd851616ac4328489052a06640c7802d0a4e185c0ed86350be602f492c429590ca057431a8f6f094a0722145c9f90b620a2c4f3412f889204ba0fec5b314a907d62d98af283a316c40e84125815a0482077c1fb24b20fac1f480e101ae049206fd1b701d2186c077814d01bd07462d98b3082b3056c297922701a6066404a81c882ab16cc4f040258a262bb200fc155003e06940fa81d116922cec0d2861d02922bec0fe904d248627b409b80e9235e4084599802515a605643d68949109e28d47878ae106562a1c1e2886684cf20d45a141fd834a0ebc1da83b715c2) (q (ReplayFast.packedGroup 6 0xab47014429820a2ca21b6c36d151d105e23b84f687eb186405a43db8c4a1304289850c87af023409f43ad8bf617f462943ab8bfa17dc625436188461784296881506c2205a1d2c59922c50e7e24484ba873b0f2c4ae439b8552277a1cbc3d1030e3e0a1cac76318890dce511835081831bdc06084cc830f0dcc0c38bce872316cc68b438f9a1e0ecc6844373830e0dca1bdc24120110dce1db8bbc86e344b46a087a71a710dbe3728b1486db1cc438f80488333094416f418f8916159a0b9c01302e607fa076c199031d037606e80ec86c31cbc3e2435f8b662fda1adc3371e050d662e08df2831f063c0164357905a20cc6534355893a12da1a9c82d17d10d364198b68868b022c161412d804604b48eb432786aa302217cd25d05f246c2181c26b078a0e92111c07f0f0d03b6076802c83eb04ec11181f50f3e148c3e5883a85ef1d0c89542f58f2e04cc29842e58e5e1c7402442bd85a220e415e42d19066363a15ec8371b1d0a563a18efa851710fc8f04287865a0ecc77b428385061e647404269881207ba04dc6e101364a3a12ac48709ed07f6210839a83e707cc0fe42538c4a35f211ec1350059007e00f8474845f007c3d04139803e04e2115c01f1585088e00f884483fb007c4ad41f5803e198a0f9c01f1085075e68c81d18fbe35f20e1c72b1b9506be55c8a88835717f463141a5905a34aa0cac44903ba106423885ef017e45dc8be41778c5a05da0c4c711006d05de3a181010fbe420c77d400b84a60dec00541558d9e0652083cb291e42021a05ec103020e167a012c6350049029631a85270c2a204440b87b7004b0fa41f78145250a209a00fc0252352009405282e502ee09a459c85b3003e19dc3a681ab2176079432486351d160a1c11d8ad8803f09a4052801f017a062410d81a4817b09a40aa8025087a051459f81af014a05dc59c85b305ca0a2c23384690e821d443aa8049158a02f4531917d032a1e447648ee31de212b43f68ee6817b029400f821b017906be052826902ee2ce42d9828b0c4a007c2fe81d3047905de052882d004a0b940bb874d217618d42ef86770516029414a81ab0a2608bc38b89748313432c1348a6282ef009421e828b02aa029400f814502ee086c323864904d22cfc531917d04aa432a0bbc0a5105a0b9414580a502ee144c1178155004a10f40a2862508ce2cfc24281a50e821d5456280bd14c60b440c440bd814a1894234846b017906960aa8025087a051459f80a502ee190c14586252196048c531822b15c905de0aa8025087a0514052828b0c4a007c2fe81d308da11ac0bb82bd0c961d044b481e511ee1f2440181a5167d05de0528155004a10f40a2882d0529055601280a50cd2199433381770c8e190c4168155035e0b9414a89f9051618d42f7925114c6075c56241af883202a20aac0a502ee16cc41986430c8e00940e88155166a156c31a925103fa2c840eb8abc82ef19a411181af02ee06ae052828b0c4a007c2fe846d08d220b40d58a630436075c3258ac512d20b0c928894b0f9218d47d88b3e8357029441680250bde27e20bbc1af0446199c3328669004a007c05285fd08321c840bb80a9246a1e74033869b0d4e177c0d590bb16421d0431282bd043627842f78a5483570294012801f0bfa119c236846908d6151449f9067038642ec56687410355070e00f80a50bfa11b423385451292213c0e98409050e050c31e81f307c63b543fd834a835f0b940128223003e02942fe846708d620cc0fa81c322aa443c2ef86fd2176137c3a0891f20ce06ba0e1c66705ca19940128419015202944198b35003e074c23380670d4e2b5414381430c7a07cc715874b13e6070c76842e5814a20b44198b4c84470b9411180a510662c9a172c223004a0a2c390817705c71a6c3c5428b965a09a641680a48447029432485170a2607d4111822f047f1c8c36f878a845f02944168b1c8447199c3328025003e11b420c910d02ee02a43ce8067161e2c2456541f5804a029458b882d169a106430c872d102d05de390910e804b029400f82e3004a088c4168b0715da18940fa88272196208c79d8635148e1f2457b821b0b6206940bb851315ba2b9c0458e3b13e107d61118025014a0b8c576882d160e007c3a087510e9a07d430a80a900ae08544bf83eb13e21bf4390806f152a2b9c0a285290a26232c57b87c90c8e08fa0fac0a505c6088c3a68741004a2bb4312882d160e007c234846b15e607d4134821b0c9208bc523850b028a18e4860892f15ee05e44248a9884d30294312801f0bfa0a1c15e8ac90a26107c6fc8ae6845f088c052801f0436291c4e9917d0c72470480c8a9c844720dc05242158c2a015c4084025814a20dc1f480a505c620b45838449088e291c55980a51bf22b9c012801f014a086c0eb8aec834b007c05285fd08da11a482f8fb08313007c0e980a50bfa06244a6917d0f9211b42348268832b41cc855807d050105de052862308da11a414541538bd2432205ec7df020205da052c1a5014a2d240a98b33032a2bec20c843d08be27b41e483c315a602f45704195803e06940a98b330c06065459d80a51692119c2368405045e085452e842f0b5e283c4f68ae108860a1c569841f06620efc111887f127e07b42a281370f3a3772111c62b08da11a4808894b040e088c2c14287803e) (ReplayFast.packedGroup 6 0x1f9c0668885124a2d145ff462f8c4a20bc4158be68c4b304c41a8be8868b283c6b84173a3621c848e3861d052e10940ed84430b9e0d140b9420d8c721124106461b906e3542308c8371915177641b8d728ba720dc24b4281850245f22e8c64b1cae25a22e7c2970a3207ce33281f2892b0a5c865917d0ea2124e3e9808b00de07d20f9c75102450676249849503e502de79f819d016d173645f912a8b8b404c2dbc403085a28aa2dac87f12960e1a1c6d0dd0719169e419882d18d10ace86587510e9a45f43948b19072a08543c882e30f890a063ed90cb0e9a30b48be844903ba1e443cc8b1907fa0acc52f828087172a342898a0f1af505ce0918751071602a4037909d214a05cc15945a5886620b468940279d162a7401345a38a26059a144c82d1b2105f62ef8721169e1e0a041c7a508c60fb41c9831280cb0a840be810901060a2403283eb01c2034c0498fca825b04b432545718a262a321dec3bd1c450d1614b83450e42205a2b3c2dd1d722062140ca7d050111c623b856e871b18e42248e1f22c640c40ee841908e21d2c05f838c872b2c6414b917d21961b240334211888e378c154841b04b23f9c085816100c632d452941f98d9206ba0cec1110882405410885df054205f40ce80d3131e045c02381f8825b144c6be40b7a09a035c92184250c3a076c22082a101a6019405b812d0e2a0e52029c83700a500be01785670ae1168641b8c508b2f20dc6c0435f906e33da03bc615250e0292017c35f0c6e01dc0174585906e2dda1afc35f005e117c2c2435f86be08742b385970b3b20cc5f34597805e229c26e435f8ace0d7c2c9c833106e2f9a1afce37005e111c31a86270bf2137429f8e2520da11640a4828f0e8217842c9887f11024044833896b0c9616ac1af84c10a1612442d08179040e10cc4198bd88b2720cc2c8cba90fce2da22c6c7531cf9151e3a985468b17042c087802c8b1320dc64a4459888e18d49258757028a20943e887590552108c1b982e5001a3d721b9c423088e0aa46f183730bca000c1fd86fd01c6402440c8351049e1ecc0464373888e0aa422c91a32012038c127837284471ecc111456788be00ba184c5130c95011608e811f008a03d2017c02f09a20c2401785670b12069c0cf85708b132de410d8b5e861300bc8d4802f0612069c0cf84dc861300bc8d483088b0b20cc5c14309805e159c268830889f70a9418e8e68861318ec894814b09f6104c2c28b8516a22dec5b980cd0982144c3d483088b0b086c2bcc82d16d515de18e82a5086a13043a192248aeb2d445c28b7324422df22b3c5750976159c2bad1a9005d15c64198bf28ad320cc5d445678ace130a1a0c40f0e22200c3f380cd10fe2214710809111720d022b3c4dd005e159c29f819f0ab320b45c243d58a2644420cfc6352176131c21e8987218246642308463033e0f542ac830c8acf00bc31a90bb0e82158c2b2c82d17fd158e31388f08abf20b45d5455d905a32aa2acc0a104961b8414e45558e4a2a3a2a9c7070e162eaa128c06305ca0b8416f82ad137e0944024454f82d600b22a5c33905c912a6254859e8a8f1b643c440dd937e037223ec83708f90d8629383608a83200c65944e98a2613a2181c43f060514f62338a6a88ff100423f453b855208821b1c43f06c514de1e3873e844f100c11340c9807e032229ac297083e146403385e110261c8403781051b7900be41b802e8a33107c0338814805f14d401745178a2e35dc2898d808a2f145c28c8d6e8a6b2f742898bde805f20dc5d78837005d0ae624186710151033e4168d5c805f00bc067835317ba0ae45bb453382ee2f7a15cc6350c4e17e44198be7052e2f7c3ef81010982404415c89690faa1f44325806f042a31b20b4c0e702d111ee23d847903e514c63128627191914b62fc85f717d914ae8688d3e8a3b2804620402f906e00ba28dc82d19f113864168d8a84b70ab40a241ff906634720fac41f0f72204a017c353175e069c0178bce80eb01d486040cf906e14fc0674199905a314a067cbaf179e0d4c31a8bdf0c4a2f74017827d16ee076c30e904d2362497408080c50dfa1a8406790d510c2120c48f8be720ce0a52017c63517be2f744e781dd1cda432c8be903122c62d743a086c90182166c3e880f7021217cc03a8615005e2f844198be700de120c34181f5173a038c0cc41f58c4a13042878935119224b44908881109610c42fc82a5081a03343f0830103e21384430826104be14dc380814703e9014e4198d76809f096c029804f03fd142629581ee898f1d3426344f38e5630a2278c1bf247113a63128f1689bf1b8402444dd906620b460944db905a31da263c43d0289130e4168bf485b30b6425244bb905a2eea25ac833105a33820b7c8dd02de1f8a259c6991d6d12c631a8828895f0a9c14f44ad8cfa40da255c2ad00ad12a683085a0894f0b842508734894b0a7489e907c80e301ec038829e89471d7c2518fef0ece3fca251c7610ede3fc2250c2e10d4a0b6a06ec02d01ba030a24fc5bb1edd125e4168d78890f20b464b4483852e04140248751165111fe205840918a511f64168d8288eb20b468f446d905a3502235d0491e0911a626081010571119e41b8833105a365a232c5b31b11117e31a925088b318d438e872f14460414854445396320a5c1188066888b)))) (q (q (ReplayFast.packedGroup 6 0x6bc70c83c7970206bc1e3912917e206bc0da8ba7081e200c0ea8e6f17921ea429b873b134626a446b857717ae10cc1d9832d07be23ea2bbc46307822e5229bc40f100607543d4873b133a26a446f853717ae10cc1968e0111f63024152845f176d14de3d48537054a2edc041c4370eaa020c16145378e22181473480cd172a2aa45b343c7835e46a460841af835e30444178be4835f06d401b81af1e7e0acc4cc43418d861e0a03ac63700e906be5f2803708ae11340da8bf1068207745d391d9052e39b481890cb22fa11245db8b6701ee297c3a08751019a44ac4608881116a495c37e82151806197c5e4841f0a6a06ba1a0cbe5006e115c22a844d174e06d44cc904d248603148d887150e421bf492e8b8117ca05cc5fd8bd713960d045db845f1b8606b47b34341a4ae04044599011117e3d948958c0904431d0421441b59d8e303c8d490b280c314543168576806f06d489481b500c200dc7ca822100862d7c026837d02962fd4305841317da2f040b8873f0f4e3c02110c22108c642840218463078e01340a5837d07fe182c29b81710c1e163c1a08b9b178a03343888fd28683074c3d48f4d02862e8c5da8bd5054a10c41a0460f96aa2d5c5ac8b5b16d61ea41528431065a200c7308591a1c21cea2c7c04d06fa2f345ed860b050e301a16cc43720da41ac8fe837d16de182c2ba42218476118c1e0843720d641b45cc8b5306fa182c5c38b8924422e420dac061006e3e540308037036a270416c822117e913b64178bf485b3018401b81b505b23ed45ae81d313822fa4302880309da2ddc1be917d0caa458c3058bdf0f9216ac0bc859917c213045f186290a67148442c44ed975e13b45c544b38c62110c0d8882701121f4c3eb874d0f1612cc02444ed93822fa47da8b5d082218145ef87df111a267c3188c290f861bf45f087a71015125622181b1104e02243e987d70e9a137c3c54453905e2eea16cc061006e0b640da43bb91fe240480888810fbe3aa45fb42d985b227044178b9886df464c0dc42d9905e270431882d913823ed45b58bbb0776080431889c117762ffc3ef888d110227047da8b6b015e1f0c08d8c071d522f3481b836f05562baa16ccb85089245f48658e1f185200cc05786e501120b621ddc0c501e221fc80887df17fd06d603080371f2a06d216dc8ff076a16da0f3c3b709cd06d603081b50086079c8be90cb06fa458c81886550f9216643a0860b02f203dc2d582db17ba2e7c5d88beb17de2fb42168379863618a4290912b0b0e0c464a988c685b70b6c4178b9c85b71c444178b5d1fb62f820f3c1e7044320bc5ee41e78086079c4178bae83cf20bc5ce81e716ed06d603081b500822fa45d58bbb17ea10b418d80410086432c8188b6b0e8203dc1bc87e6836b01840da924517e9079e5ae87e710fe40443ef8bde836b010c9228be917562eec5c28b6b0fce21fc80881b917fd0186030912900c22fc401b8ba7036a079c5e4823b17ae08846168b80844315f45b387e710fe40444b9845f1811079e03081b517e2079c5d38c110e2215f45b380cd1dc1079e03088a7036b01840da8b8103ce45ec5e441e7974e01845f881e718221ea439d89a7109a1f9c2688b6683cf06d45c08e1900c106d65db806117e206d460881e71792104c91583c71729079e5d3840f100610d40ea82a50f520d0439d8b67133a02441968bd715522e520dad1a900c1021e21683b1065a1cdc2db406197e200dc5f28e7100c230b40308b81010e2f5c05bc45f036a3022043c30b00c32f947388087174e0acc030408797ca39c45db8be50636018421680871b9a139c7368b66810f0c6c21680b716ce139c1db8495179101865f28bb7170201845d38e7117022f948e3808712fe2c645b38bd70c2a1e746018f11141e2f242298c08810f2e040ea853f12fe2fec60486150c5a1f7c60185cb112a14842d78e5d070901865f28e71176e2f9418d840300c2373438488ff20221f7c5fd406182e62d9c5fd8b1f0fcd00de3178061006e2fc4607808717f639b45b380f321ba2e9a0dad1ad141e2f248688c0281e7181c38580cd0fce0eec5a24087806e2e04317806108322fc46078bfb02ee1e945db40619d8e00de317804d0c5e018416d8be717522fcc30781e717720c6c216808716d200dc27386fd076e205c20f8bca810f18c43078425236249740da8f5f0d421ce437880f30b1e021a0f3cbf303ce111c1f6841f084a2ff429c8bcb0b221f241db887f2022237c110863f17050886217862d04122e5c07b822106222f6412e832d1f650b6e16d883517ba2ebc5ce84ed16ba39b4299458f9d16163c32842db906a2f745ce870b05b62d7430387e7019a22144928b4517bd0b6e21281e681e3181c849406180c218f45cb40618cb218bc31e8bf31f6a2ee45b4860717ce108c30788150f3a01845ec83b5154a2e0c07883f316d20b6c446864285b7101444088d52126031481b82db1796196e11a8ee88c7b18f441a8bdc8cb318bc21181e6801b108c397800c86b70aa421f835a8c9f2d745f08143177d193625f86c5096d18f6317842303ce183c31e8aa5106a14ce2998b768c7b20d45d7462fa16a18bc31e864d0c5e44a431e882b17521c44268837d16d2445c3058e210f4e3012326c82b17e5190e3ef8bfc8c7b304c5fa84d116d6181c8948bab0aa6) (ReplayFast.packedGroup 6 0xef208bc2e1022e0fdc15581f595d60e8a04bc443012e330c1e283a9074e09cc2a540f39b1a021632e8fc3166d018629e8d9319ea1c2c03091d9088e324c0428d59086609d462780d50c0e10346bf84c10a2a18b45a280f3123e24a483388df1296222410b81f11b1a04dc31a8e25104a1d043ac87570f92143c082820300ee361c32f8d3d083e019c0fa86a506d60da4195902c84eb3564385904d248646bc18c80c5026e361c69e8e150bfe1eb4203832d069623644928b451afd02166c98cf50e1635fc0428c4f01aa181c2068b45125222f46618447015609ac94783c5053208d434f82cd01960a8c1894085a3b2324c31685150982413492191af063203140d4813702f6361c69e8095021e09d404285ff09222d1448f892320ce250c285902f0e8212c46c642179c02391410b406199ea346c1528d93063a0b646ac843100c2324c8e090311b1a03dc1e38d7e80c333d46c980611a350b6667a8d931a36374c649806180c235fa103d03122c6374c4c3810d0212062c1be41859bfa061479f883518ca081c8ec8ca30432005c16c8d68840f00c41bc8f3f18ca00c41008219040d0df6779802c86b70d84828865c84a3108c2b34017888e0aa42118017021e05841ad909d04a209dc3ac817486c3050c1b04185806220d46d3837d23b2328c68282f9030a31921efc2191d2e06e21becda71a0a0be4632818506f3328c131c6390892098a1a1c31b1c1e0d0a0c2c2190309057e0558116829f053c0af802c840b404410243618f5a28d217cc61d204246bc17c42d988b2077c6d842079946369c2118d2d0fbe0404446888101e226e4062813719ba0b3c6a583b71d520b646d68d690c2a0cb47fb8817102a36c438e872f0f62015c31a83610b76081a16cc4231d5236b430a8cdd102e205405583c50e3a1cbc3d88123136e1f9414f4207817a3c820c2c7e710fe40443ef8d2d088e18b4217820702f2082407b82d91ad225cc6d88e2519ba1d5c0a280771b5a0a1c0c28d4a80ef16ec293807685b333741e284d2833f33fc6d2819f1ac105de67f817719c908961128ed31edd0b3e12083cb095908962dd8498842f361c8688d3c83bf283c8d68dad21a2352a0d8c0411b0d067e7d087e682df053c01640d599ea0334627404d81164312020c5210b5e077a018c19f0caa16f4018403783620482018c19f006200a402682170c16035401b843b08c2104c0b8844b0402089444d893d00824374231875d0e7e05bc5fa8bc117da2d7c28f87a902863d620b7c2d9217a2cbc54e83d30e9a1cf4614404d833e00a402686550b5644a40b78bef16f22fac5fa862b165e13441be814b03aa200c3e48b5f0bea182c2098bed17821cfc0b885210f4e2cdc0a1893f1eb2252c29b84ff0b0505be0cf80311f2a00dc0cf8029009a0de40b7837d0296182c209857482df013432a85c303aa0f7c30288030caa16ac85e8b2f02961d043e4841302de18ac1678bf717462ed45e284c10e2210d408087a91e0a2674808906711ee082c2bf8510859f18ac0ea82cf0c0a200c29087a7089a130429b891311f224fc4ce884910961514405918109ae3ffa226cb61174248845e143df981a2eac5b5837d0296182c2098c07179a0e9659b8fc30cbd0de62688028859f10442078b54806300c4533819e8363434c0d7c0b9022505be5d28b65180248845e34031805244a4014819f006218fc85e8b2f0d9224648fe87da806300a40cf803700622fcc026882b17e900c626881af03622024302880306fa182c01887a5082615d4167816f10562ea49108bca859f2da45b28b6316c2154c2908515202d06c64159116835f013485e8631165e304c5b58c0d17562e145ff87410f92154c30380cd0c562d1448f906712963bec10191810f86301a018c03102df20ac60240318f4e00c44158ba9244239bc5e5403196ae18145b48b550aa613ea014c19f14ce00a40cf81af248a2fa45f1803117ba010c5ae81d30c0e200c8be837d0caa458c5ef87c90c1616ac0bc84c10c5214cc5f0403197c649145bb862b00862d745f4841110062f7430381d31f2a0df432a8baf0bc2179430585ab086a2f843d3852106f22f7c2608101070a14dc44a893f133a3d941058549166e202c5e78179026e2efc37e84b3036200c419881350f16038c167816e86f30df43058be10f4e200c5ee804316ba181c0e98b9d17be1cec2608537133900a60cf803700520de402084ec86f32de410c804316bd00a60cf8037035e00a41bc863f0c663ed44e0844d08ae1954329917d2062458c86583a50b5617d430587c901ee05e43a0882f16d62eec6038c0d17fe074c29084c10c52161c4a6895111e623141f282fe874b45f41d2865486f33ed44e083de8053067c01b858f008218fc229858f0052010431986550ca617d430585ab22fa40c48b190cb0c1e1f242cc80f702f21d04417842d175630341bc8c068c1f2d845d08bff17ee0334152831b1f55163e021924507bf20bc1ef45758aea2dba2bbc82f182514de314925287bf2e1410c8b6a878f18a4260851514f106be0d783c7105606ba1e3c82f17cd06be0cf92450c49067e0d783c721ba0f1c0cf91d9176d067e5f881b5035e0f1c1ef8c11174e15dc173871109a2067c818916322f6432c8be8b6702122d1c5e4874d0ea22a7406680f50f52422439e8f3c87bf)) (q (ReplayFast.packedGroup 6 0x1d4489580490462230c3cc884907fa107c6a28d492056351a110c2a50636100c14b8c85083e43440c28c9f19421f3429085af04be1d043a88c9b00ce204c37e82cb04421734459425fa1a2327c0c28ca10b5e14843e682a50636100c11b86fd059622cc45f825f05fa31cc12e826181560f2c72f425f8442326a11bc41f052e205c40985df00ce08be1a08820844318a426082cb116622ec4a588fd0b061414271419f852e34cc644841f030a07e20cec31b04320f7c1108185033d04e614b8c43187e107c868818503f2317c6308c251c8a255461788951eca02a607b8f48806b0c6c19f82d70442115418d833f04420864066829705ba02a401a835b193e03fe03b8483028a04143d88556815318e48189163089245f407b81790f920d0a01ac31b054a0cfc1108219019a181c0e98403052e32841ad8c9f01520fac1f4803519361d44260821500ae01bc2948797027102a630a87cd065a0a9418d84030152205c35686fd2422176c0ce80f71e9231ca01ac31b054a0cfc1108219019a0d6c64f86150f9a181c0e98403052e209c4118c9b0bce130407f81390d5a1b44361819d05ca22ec1638c73046a00d20cec2a50636100c40b86fd059622cc45f81d905fa097c11741398c2a0334303804b042a1bf416588bb109a23f40f8813704c103fe26080cd06b6327c30a87cd14b20cb430381d3054a0c6c20180ff01fa04e435686cf0d8608bc17288e711760f9c4828fb324ae0b1c402880702fe0bec3878237033a3bb2172c607109a23f40f881370f06098630a86fd101e11c4272422f865a100c40a88170f3a1bf41659211116622dc45d8805100e237c46b88fd120a0d24272817f003d04e619681d3054a0c6c201821500ae1bf41659211116622ec40388df109a3ecc0f8826105f604e41178f1a85bb32240ee8639238240c48be90cb1ace030436480850462358a16bc31b18860ae4612903122c645f486580f702f21f243a08905171e44aa15ccc4307620c6c14b823918c20b5c1f482dd18be01dc15c42dd98860ec411c8c61052e0c6c16b83e918b60404316832d0f5a0b643a0912b1182231c46a8893015a17047878ffb04150b6631a829710423c843e8810500de1e0440942d794da05143a08c5b098218b4080912b118e249c05685c10dbe144424884bc84730cb490e8c5a84433854273420398860ec42db88ff20221f7c62d417d86362aec14b861d1cda46bc18c8425250646c4802925d209a492437e8721026e1e74062817b1c2a495c45988b7202222fc46b817d190a34cc6a281011eca44ac1108d4882fb025414b8f0f146a0f8c1f08d631ac217fc2608cbd0a6e080c1ac8d66828f0a5c221853f02ea07cc026815f1c0a05f40a38d291a16349c1d28c3a82fb30dc6748d031a0201046e98678828f0a5c0f9804d02ea14fc6e98f1d03ce11540a38c25190a32841d28c9e828f0a9418d842d052e07cc02681750a7e08645148c3f18c2316c62f862b098204042ff85210b5e1eb40be8741089e44ac46088c7118a23544a088f3124e051c78783490a8a20144038511007e04f411c84d90fc206720bec2970886209c0be8122809b0a5c10a80570e42013403741e7885a0c6c16b8c2503ce321216bc2d7187e0f7c6a242d7863610b40f3826d98b60edc128c5c50fbd090e4828e130cbd08c614b8615153a02ca0fcc1dd206211248be90cb14be07e2103cd03032304141ac4185846214d20bac2970b9e44cc3eb849282bf076c82691af063210948d8925d05a6427439087c480c30aa40308b3c81bb3cfc17c400d801a367c41a8d74816b039c18682d703220372030c42103fa039c0fb815f029a162a006c53d00620614030800d1985025e21182a905ba40f42238de3049e0d443ac87571446179405a400d84da364c6bf8515012e356479f8c4f0846081c15484f9127240f400682410486031469e8e15065a045c6c3861510321ec402b808d0df6438c0ba85f1021e21ec251420784da364c6bf85150982025c6ac8f3f189e108c68d8743040e0ebc1e58d3d08120cb419d82d91b1a47043ea8c930c5a0404287892d11aa085c6c38615103212ac128426d99861bf46c98d7f0a2a130404b8d591e7e313c303800304da0ebc1e58d3d065a0b9419d8d1b23b2324c1b484591b190da61968e011fee238407b8921231a057a19dc32d08621d0c16c8d8d0c6a4704649862d0202143c496893511aa225410b8ea704150b663e682d885cb1cbc38e84230f9204146c682d906d2346a16cc62908621d0c90e8c932062458c07b81790a1e41641c1426d8dfa000c397871d1b2635fc28a84c1012e3564211837d040e0aa48ec8447073613e419582e5143a0cec70a8459192635646c687cd03023fdc7b580f704da06ca103c0ab1b2635fc28a84c11a36081c16c84310e86324c6c6862d0202143c49a88950747082c0bc8de086fb1bf4001872f0e3a108c0828d8d05b20da61cd84f90f320b9216cc6291a36081c3a18c930202143c8418f6484eb196c14e42739c02363202ec05d023d085e2048ec08407012c36886c30539045e204865d0f5a3a7204bcf3f189e181c2118d930886374c00b8c931a3610d46bf87430c5a040477d892d126a220444a88c9041605e404b8cc31a36324c6bf8101086a02ac1e281c7026e045c06281f107b210241808d3d04ba) (q (ReplayFast.packedGroup 6 0xa1c03b8dac850b476465140f9906a0b946cf82c919ba09ac761810301560f14065d28f05321a7c07c80cb1416048a133c28504ce1c6c39687b1011a048a164c835181e20d41728d9f1a0a34b41648d6906f20ed49238c6504320d8c2db42c9906a0b246518dd3181d0b2641a8c0f106a341469682a505b2100c1728d9f0c32491c632821906ca107c2bd83bf1b5a180c1b4887f116607b409b90cd102e08d41644369906a0b946cf924718ca08646e38d2c86cb20d41728d9f1a5a0b64682924718ca086421684031a96375c41a82e51b3e34b49238c6506c708646e4426d987609b461241038c320efc198810321720d9417f83628207107c22387b902050d862e3848524e50cee59b9001042d0c0e20f833a85931bf416440f98e5a0bfc90b8303078a023407c42859416099c10a87b70eb2048a09fc13f0e361cb41eb81050f660a1209fc6192172282c1fa87b90eb204fa0c7c7b7031d0d666a28ea91b45021e5eb8bb7010e2f221a8c1010e8609de7b292132255040e3d98103011a42646db827700cd0d26315862d1b49040e30c81031b6e022a1a1ccaf1656335219dc4430c320efc8df82ff102d0c7e1db8cb685ff1c6c396808a85f71cb41fa42e58896133c00642dd82062092027c4250c3a472c02742d9863e0c6c682425f856605d4642422f84e20aac0a740f1801a064412282d904be03c46888d0b1d1e349c10781851a5103c62118729052e25fc58c85df0c2a03c40338751045d03c610c8d331a8a351c0dc820f111a352444080f1018a0b7465b425f8e520a5c4bf825f16310ab64ab82ad0f6621ca16ccf3f187e30ec16c82b318490b6679f8e8f18be316c080817518860b1c0c28c60858f391485b8f64848b0cfc0188191001a0b1c70a824505b20b8e4bf8615067e2c643b184230e520acc6448c9f06c20d6c46d80c512660b7c1708b370d520fcc0a28ca085b32c643ce897f0c2a1ca410c82d91a4e0a1c68842d98432100416c8d631b4606e4446888111aa03c47e88ee885b308641438ea906de3582122cf3f18860cb44bf861518760cfc58c87630bbe178439484231c2a0acc62d8c250982487463082d90e8230bc31681010f3a100416e80e301b203b4122845105c60512122c235048a0d2408288d30b52419c248851085bb0b7c170824507e60512163c00d058e064216bc08b010a1aa443742c7867e25fc58c86150ec625fc58c872904bf44cc171808a84870fc4103c3f7066a38ba0c8c207001a0644018824304be33b46748319186e0b1c6168c7a858f117c68190d1041e340212fc031001a0644103824304be0b1c165cc2d1909097e018826f059608643f3887f202225cc12f845f19b5097e43f9011085e097a165c2190fce21fc808842f04be32f2137c26f058f107c13ac75505ba0b0a137cc3f235e109492e92750095090e1218ced033e30b422f8c7b0cf246b46814243848609bc13a8c2d18e509d610c845f197a46b466d426f84860cfc70a80ab058e0b2c16b80cd067e38542008c2d0eaa111c9288c89195a327c2ef832d05f61f9c137831304ea0a8c1f688d9102e22e437e84571d2509be6168c9b098249442f382c30f9232243aa8e1504ba09bc146838100960b944734275a4a2177c22382c30eaa0c4c1f6804b102a1b0c3ce827485f70b0c3e484470eaa21fc46f8fb304ba0c4c1f682dd80961b0c3c442c78156033430382cb05ae10046168c9f039e04dc0f8887f1106237c46b82c6839f171c0e742d78cbe414416b42c7880230b43aa82c3088e322464f87c9065a0b1c2628fb285af30b41b08c88859710bc10c87e710fe404412f42c78c2a205c40a87150f3a1ec4774887312c9097e9288621041203dc2c6825907da012e14b82c324a2177c02542438486067c6168c2484870cfc70a8221033e30ba110c2210c3a1094802904d10c605ea110cc43065a117c14b82c318c249447fb85df01ee09642c683ed0095081e006830b0321067e30e8425200a41340bd819d812a497a0c8c00d006a00c20a3c4c10a6d04e651a82a50636236445c8a61059504a608480ab01f7053c0e34035852e051c01a8d1119ca100c07d8c3b0252342c20f90d1030a349c694820f03f231fa094c40301f630ec688812918fe077431c91c12062458c8be90cb018205e43e48751048608c46934129819a08643f3887f202225cc69480ff06b6349a07dcd11157e2aec14b861d1cda46bc18c84252362401492e904d18fe349c7868d0b0dfa1c8409b8d230f3a03140bd85ff065a13041a5805b11a6236449284e501f6064469440fb91be404426085ff03aa06047b285210a6e0e0c07d8129100a201c3e7847a806b051c55d8297006a33b409c8c37033a31ec0ee8639238240c48b1917d219633fc68180f7018205e43e487410ea2130431482311a0214840cf8ce9083e07e20cfc60703a624140a188e111ca220447988c513720f9422b82fe833b08640ce8ce921a206146808a0f1a05067610c817d1a0603fc6808ea910fe40440dc8cfe81ff0a5c07f417d843246b209cc2970c3a39b418c84252362401492e904d18f633a4390813719fe1e740bd8401065a0ec4080834b11a640447b28206806b051c55d817d006a04e40ce80cd0c0e0c6c55d8297033e08840ee8639238240c48b1844922fa432c07b8a5f018205e43e48a9d0e82) (ReplayFast.packedGroup 6 0x3cc0438d3d1a6630fc6a381b11a16117c165820f1a9106c670a8d3d063634cc215802b036232148e0917d219640c48b18d491a8a1f243a080f702f218a48958311230106c669e8219036216da043c0f31c2a00d40158087036a361c6278d59065a0cec8e08d8c836b00ac04380f31c2a00d40548297238230b48be90cb20622a743a0875101ee01243c889f10322366462b8d211b3a0c6c16c408781e6385401a80a9010e06d46c38d1b189e356422f832d067636320dac08701e600d40ef80a91c2a06d46448c7f193e0cb422f833b194106d6054821903ce117c0da8d1083cf0864054829703ce1c9c4f88df924ea0fa402f80c50406358c8d68daa84070d6c0208d6683cf064407c41df815238540158c25187608846174087806a3c7420380f31c2a00ac05482a503be361c6498c4f1ab21eb4301814308660cb41a5811711a6236c06280d5012224cc6ba85d9010e15320efc2971c2a077c0f38c89193e0d6c14380c5019a003c39389f11bf249d41f4805e83cf086410641df995a0a5c70a8c43184a080c11c82b918c2003c0a2c6190e4e37e41f4814502472d3c3c540f3806a00ac05480f31a7a374c61f8c8504320a5c1858d0b0636079c6a28d43235627c43a0812281e700ac6e980f3006a077c0544217818a04920efc30b0a7e30ec68d8d2718fe34a410c804081e70b9c01a802b01520a5c221853f03e6374c0ef872713e237e402f80c501b60d7410b8d8701e6313a10bc2e70496085c18f424b85ce0834527821784e24732091ce3b0245017e6f684f700be2092106c2e70b6e09b447f8901202222041ac8ea90372327a0efc0f9048a361c62780d501e503e60078c571b3201046ce403589a200ac92381e3015203e469e8d4304de00d207cc20d248e03e4105832d080e02a470a904d01ae031492181370c3a076c0f182971cda49748d884cd0f3a49d437e834b00de234c46c879311be22e42a181df0322495c69041df84e6077a106c19f0055082e6ac81911abd03e601580f90151057e6618191199903e60cf844302bd00ae8d48ba7179200ac5f240878e4e105a015c08701f200ac0548bd71b9a0f4410b8615219602dc10587270419085e0b8832d0856101c0188b6718061c9c0e9821706b6050c7a988d31c4e3b3a105c29722fa02943908104839f1c9c05b41b598760a1c69340b7852e45f486586c90429021e5f280a9005603e44cc8f1d1b9a0f447278bd7170202dc04340f9884a03e405441b191fe40443ef8d4481f337e4018402b805603e2026c29703e601320cdc31b195d03e65ca80a9061602a414b853f02e607cc02680f91d9626640d8819b193e321461280411941066e0cd8bb6836334f46c681b1189d066e5d38bc916ce0eec2db40f9a062458c8be81090116024c370824b053502a605480f92352364a0bbccb7065a32f2065c0ad039d02a68d4819b23b2066c06582c9001a03e40bb8c93248e040c6ac8a4f027e363405482c70415066e06580f919ea0b240068d1b033635640da8431063a470481891631afe363407b817905ee18a43e688c310924604105ca5b1b0d06d607c8c930336356467a8d1b01960b24006924702ee293c21881b51b1a10c418e83511afd06d61e580ab063a35fc316810105ee231c44983a28337032c20f82c9001a186407c819b192606d44d586f520c9066e07c80cb0592003468d843519ea0c740e08303069235fc0bc8101242a0bda065c19b23b2032a0c7c0ab2035032e07c8d3d019635641968c9303360b240068e15248e313c0bb8a4f015601746c6818f1b0e45a408b405d865a0172065c19b0592003492381770196293a0cdc0f919ea0b2468d819b063a34f48e08dd32062458c6bf8d8d1ab203dc0bc8e1508620cb417b87cd208e230a0cdc0f91a36324c21a8cf5054a0c7469e82c9001a491c627840d03a6066c6ac832d1afe18b41a887430202363489581eb0c6a230446385db11aa224c4938511041612440bc80ad0b8207347b783af042e361a0cdc0f91a36324c21a8cf5063a0b240069247189e074c0bb84430686066c57187d91b0e050c30187ad1afe040417b88c11282293c05583c5074e073419585ab1e1217642a4434381f2346c649843519ea0c74164800d248e313c0bb8d8d0c5635fc3a181012256230446389411126082c0bc80ad06862cdc6c343438b8e07341e28a4e85cb10349194295881a1c2c066829520d246ea16ccb37067624fc1ee85cc8533149c2a141b5935649c42398a5e82ef05dc0da91d904c605da0dac2c91c3205de14c80f919ea06d4172829901f233d4453829919d206d407c8cf518f605dc30c874b078633b48d681491a0505de14c8c7b02ee33ea14cc29905b206d407c82e519250a6616c81b50532488c07c800d020604fc6ac8d8d141e43446c3429985b206d414c82e587921d2a16cc1b501f20b64649841905ca31fc9168c7285cb1064642831d18e60f347bd87ab0766322216cc1b505b2229c07c800d1a7a491c62782e51ab246b41438d8d1b0e063e2dd8527031e0f5c3d88e7a85cb03e4661800d01970f14055826b01950b660da829909aa0d0a14cc0f90532346a164c0f917c90a665958d7e850b1f2488541df9926134461240f9859220d41728d9f01f235a41428447181e491c632821903be36c431a813f14da20946a58757020a))))) (q (q (q (ReplayFast.packedGroup 6 0x4b20b3c99d134a024445c832b1bb60b32096c837059217e40b381bd025232443138be3105a364418c90d1189a400c10d81d1202225a409642c982ce0b242ee4167906e059a165c4810951059e16582c902ce06f401782d9043605640c2819885b30b6416e82df030a11f431a85130ac611a43a087d50fa202043c342df85b206140cc851b0fce21fc80887df08f90b7601781598b82056216cc1850ba50b2e0b38129030a0af2164c8370592059c4168e951b210b261648167037a3a54165821b043a00e40cc42cb85960b7441b8e9508fa1f7c446888105b10b7620d895f01d615540cb42d99d2a14fc0cc83ad0a3640e4062882d17d2331c1e580ab02361b9416bc4af0f110b2e41b8e95226e0d4a164c16702523a5415ec837090d0ae610f8c2284db03ac09241ab8bf606aa0b3c1bd02520af44198589106e18ec29e90d11b1217dc2d9826d18a2086c15c86270b2e145c0b342b98c7614f420f861921621c6c28c8f210fca1b345f384f519890ab62d98c4a85431e7c29187cb065e1e3a136c319007200ba0ffc5ad03022a320dec1ff037a07fc41b91a91a1100d6198841d02b6489c0d4803483ff20b4136910904da04a40ff82a1043a086c68f831918710a8663e8c81043e0a820ffc1ff02520ae4156829121a220dc68c8d17141e05d468742b983fe061414842ad906e31f2150c319183109b6136882d23522eea0ffc83703fd0a4641b847484db20dc5d741bd905a34320cac31d05ed04a6094826304d904a61369163206204240478dd3238218e4094883703ba18ec14082912252065426890bb22fa17bc23187510e9a030454e8791037a06dc059861f053712242b64291a2c640c40bc80f71ba6470469d8d311a6e34d43e6846d00ba432c69c8741070e49b42744281a2c640c4084808f013e062c139c6390892387c137c0d1024109b613681291c320952136c83702522efa12fc095021a047a12dc2330baa0a447fe4257905a20cc6a74255905a2f32122c8331a7d04a641b8449048a4104094802b04c504a6094898722c640c4084808f048e20b4663424b90663142122c83722f616740af835283fb17b40fe416b82d643320fec6131d1104be4168cd6808f03a48db812f008e04820a6c427017d02d679382ef03fa05342f180b4832703ac92d8232824745f430c89f103be1c9c3c881230f8904a6220833124e20efc0c98377054204a2015c395005508f6086830d01a2095211cc36d0091029e810922701c2035c05341358e52031409a8812846f0f543f3423381d61cac5a085d4817f077422490cb22fa40c405f916284630cb42188f0909f904c63eb87d300da04c2116c4351f51088e074925a844310fc3aa902304272864189420f8eaa1e22106c6130459082e08c80f301a1080e3aa910b088e118c0a583ed1fce195c18941bf813e06fc11e41f9959e449c3508782800b001490b8a9a839f462c332904a8367063476c413189ee426c24582328023005400881b2817f02fc098401380262db20dace2d0e52088c58c419787e6096a0c8c5e50bd60b7450340f98a42253c72240a9812a021e2e0835480531ca41bd80ab07960ab41ba400f832e0634031400d81f2003c01482b3001900a60548029001a003c3948f3f08462c644bf85df0c2a49448948c931ab235fc6c38d1b02020b1c6c68185026a03146278d591b0e38540438d3c826b0b7c17086a907e60cf2006d1a9001902a600780311e7e00a421181e9001a313c026829702ea1ca46c38d3d163225fc29f913305ae3632014c0f9001e02a401440a7811e17842ef90c104260fc4086830d014e04d2014c00f061e00a2078c0ed24cd00a60148191089600340078b1912fe1e742ef861524a206d410c80f11abe36641078f111b3a06146a141b5801e2c6414b872905c632140338751046d06460078f3f089600346128c5701e225fc2ef9250805300a407cc30f001d00a600780290153112c159800c8053003c187853f0052078c225800f001a03e400b844b01e202a207cc04d02ea03e46a140a9889600340078c99048a097a014c00f061e112c007800d1e7e315c612830b01e1003e054800f083e37e48d4802882bf05d420f90cb030a1d4414040298052003c05480310057107c14b8c2d238207e2014c02900563564649800f083e02a40c290d11b1a361c16380f71afe040468d80b785861d5402586d1062900d60e380ab04ad00a600780290632064464c802b0416064462b800f015243440c28d99041e3672015c0a902ea003e8d4800f005602a401a815f0e4e374c05b91c122fa27c454e8fce82bf003c01a9247186e02a46748cf50cf227c40ef879d1a023c440208ced0a7e340a01accf5032233ea007d1a9001e02a401a81df1a7a06446a1400fa35200ac00781b5006a02a40e780a900bb077407f863922fa432c8188751018208c2007c0350152077c0da800f192600ac01a8e150406057c6ac80ab235e185402e8d8d0b76149c92d811f021606c2101c02b006a003c0da8c931c2a346c6ac80a903ce03fc6c641e7865a48746bf400f815200d401581b5001e077e39382971bf208541f487510682208a007d1af0152082c0c88c99001e46b407f8d9c836b00d402680a88363434c07a80731bed045e085927e81e70cdc0a88fca806b46a401a4087865a045a01ac0350152) (ReplayFast.packedGroup 6 0x39b48d8861d12fe1bf492e86a10f3a1094404806103b60c648269243018a0b4c09b83fb0f8a00f42218837009d072e2d68206809f15cc02781cb1a7234c40de83111a6d072e2b990030396345c678838f1aa9104e51a8ea112e50fee0699243026e01848d8904d05a6031418c8e6d0c3a308437e925d0d421e7421281db0f8a184401e8443106e15cc64e8c830396323a069c0d309ba034c1fd840389aa12d21fdc0d308cd0fd640187af1ced081e10e838481a713441a980d309a20d4c41b8206870b17e42d142078ae613441d19003015a174c2fc80610522188c23e851309820fd415e81d5020220b46c58521058e033c01a81f308da0dc439f8eff1e8e3fb429b83850d1a24fc4ca88951fd230d42a2822d0b0204dc23b8179038e081c1d78800874741e41cc83a287eb174c28982910252432c07780b5014e374c81887410a360dc439f80cf01ee13a415284071dfe3bf4218832d11f624d20cfc51317b90186030819f04ea15f42c943e59066362217cd24705f109d6212827480c320dc2be806108cd04964ce873a80c315f41a9857d01a6018423e40d381d20492030d2510bbe4084161875500c2179c2be85d30a260e8c0fc80610afa15cc1b880ad0a8e0de40908f250f121e1c7ea8ff9021e071473f92b70dca41bc069817b1f921bbc7dc87da87c340442b981d5205225cc4018d51028e355215bd1af0632006e350861d03b61f1486a84cd0036008c15b43dd86060e7c10d8b5887b32dac5d581d304362e148ec916323fa2eec0bc835b17b5096e075872b04b6455a1ebcb9d071e2f3a1eacb9d043e2d521e4cb59043e2efa1e3cbb10a262eca1cfc30302522dca149c0ad06f6046a065c0ad06f20f1c090405980e602b42e3848901960e7c02c8293079d0f1e07b80c50412464c13443c38b6634e2119c4f3046501ae047806a877b078c10d80f480cf108c394829712fe204c3c3878b0bbe1a6c3a886e500ce012474d879107e620921ddc6e5053a42b48534243a062458c086818b00c6496a04bc4470656378c04b858b0dfa1cbc1218003204905462dc8150875b45e45c143a9985a14f20ccc8370331057e2618030805700ac0af41239d2a048a01ac49b00690cae071832a874f14b4018419187de06421a4c627069107ce33781f286070cfc1814027867e009a096c33f025902f605e881685070fdc141437b815a171c242837b096e39cc25f41f59e92496c06d811903e9052626a843d083218541d387a503d245540a488171ebe462c8448822874f02b42e38ad7090a193437384be8393072479882c11e5907267e08ad11fad04ae055925b1e9204ac42e4037815a00dc1bc40a9815a17041bc81210172038407681c902f602a424e848f0dbe12f21d1c087074504f63d68525027a22b21d1c0ad02ba22c42e380cb039206a41e786e5215a12fc32285611521072e2fc85210a9224fc4a288df124a21846468e011aa5013e6458d351af235cc02791af248641348478d71026e05ec817893f11be38046a88271197d06fe31186271921021e0ae8865010e22c424480d701d9021e0ae85bb0a4e07ec45881cb03920fac06b8095037d0156921904d02f602548d78055010d03c631a8c2103b616ec6f288651cf2123489284c901e10e560de8ea91a2d0e3e0ea818106b503ce0c680f286fb1c9c3c34361815a0d82106c51b11021f9c24b41e1865a0ecc7fb4151815a121425b85270c6a3a141bd849d02a20784106437b815a121474284b7093a01ca12cc5c71d0507b60f68cf11d52339a0f6c7e703da35c40a18d34816f09641f680b686f302b408f43778e4e1d543c343759e9222821b7c36f1906086c61e42b98572086c10e8c4c86df087410f8c1a86db14746a840c1818202ca106c6130be613241064369905a30ca1b2c82d19610d8e0e9835b88620cb431183b30b621f3411883830bb2416a1acc12919e635f432f887f20ce26ec27442538c46094a19dc32d07660cea1aacd0f1a2e34641c7832d06750d0e0628084862b058c0654307990e087c60e40f5984e087c64a40118022434c44580f485730ae464842e3899a3742016c33d023a043c068913f00590b7e1e5833104d60c1c7198247005a042c4b84035877e00d2103c5c10d1a12e2013c2e3004e44a4108859283a3111c6f1841b01d607441fd839a83a3106c15480eb067a0cac17084a1040e00b2013c33f05c60d0c161875506aa00bc0e883530476009a0e8c33f05c60d0c92885df06aa0c5420f88170dfa0d640e888a7106e0b7a0e8c02f17de2e945fc8837119607445f1435996f22dbc5bd883711962ddc2688b5086ab0d0c74a8e6f06a720dc1a94351885e10cc5e74343867e0b8c90f8592868320cc60b433d855e042c26480db0185081e087820685f7199433382fa83db10342fe81ec865f1b74371804886570aa420d8cb4862b0cfc8ec82e2860704b40de812905c639bc181821d04fa1ccc5f08593105a2fa40ba8bcf17be0c4608082c6860739bc2c242f7905a2f6a173c5fb0bfa2daa171ce6f05c508e63eb87d304710b8e41b8593025a04a45bb82df905a2fa4868817517c2283c5e742dd9066162216cc82d1819070e07581c2859320b463141d189a22d9208ec11f023a0254068415b8a5e056c91380d701c2034c0768095038d0736391878a825704ac0e6412d9cde)) (q (ReplayFast.packedGroup 6 0x2ce3e9807380da1e1a02cc8370052013c2b98b5d00560a5c02c804d0c2a43440ef897f030e0f445ee8b9d16ee03340ee863922fa432c54e875117be02cc0cf91eb1e6901662d885730c76172c02c830b185a09f4013839680b30c0c02c8be100820e7a02cc63b13320f245f082b3024602141ea80cd17b900ae1a98029906e00a402c8297009e00ac2fe821b016e37e43938e9513e20fa41ff81df24ea017c03980c503de21fc80887df06ee345c02081bc816f16c410d85fd0c46012c02b804d0c2a43444bf81390c9602dc6a891ad1a6902de868804d0a26354c8d68d3680970c2c22387550f12151c372804b07da333a02bc5b1043617f4311805702ea01cc030864b0a2635c40208d3480e735ec0208d3680af086c02b83451aa1015e2d8821b0c4605cc2d8821b0bfa10cc0c0838a805700a402c804f0056015c62387270f161b9461540578b6217e402b8c39061631046248433030215c202bc5b10c460e14624402b809e00a41008059052e00ac6fc87271d2a27c4615837507d2077c93a805f01ee312c06d835d06fa0b1c3aa8c4104e2044a015c02b016e0c2c928810b01ee31042f385df058e25fc62580ad0b8e06c4090402b80ce080401b4029906e015c02c804f0c4601cc2fe802b005230b49288611191a177c2d8851312fe192c498905280573a5409181df190601046474029809e016403981d300ae188c2b98029009a1854868897f0182320c63c861118fa321c20482a50fce16c421887cd07660cb443f884d07ce237c4a585d90702160c637825d092202ac1dd4029809e016403985fd00ae15cc801802b0c22323c0208c83191a188c289864b12d62204829802918dd00ae2fe802b22fa432c159903122c6034c0f687c90e8203dc0bc887f02aa252c28983871ae101ce60f8c2d1ba6048c2d88c490386144c6234057906e016414b804f00ae37e43938e9513e2048c1f481df190649d460f8c8f0686017a02bc059052e013c0bf80fd016e0c2c2238c2d0eaa494408b810f060e307c2f385df0306323c03985470b8e015c2b5418386760dbc2a3851882ff019c02c40fd80b2013c07e8dd302ea01343088551191e307c1d28c8281fb1924320864700b2013c07e90d100ba320c3088551060e31f460f8c8d03a60d6c21882a5065a102431184c10306188c19687cd0862074c260817f01ee0dd20c1c57f060a171c77a417f8a1a24b44978f09109217642c140fd8c92191c02c804f038603f4646802b01a503f60e986490c82013c31181cb025206f4308855106de0c1c5218c8f019a1034152852101fa05fc0c1820703fe03dc7a48c6e840f02b463583790dca0f2c16b41ff815a10c415284c10c76113c3a2874703fe230449682fd07b6293c12e8491077507fe260892111e61f844a3880508f503f6290843109821f340e98623070e25344aa89531102248447988e9054207c44a383e3100e0e240a0813b08f208ac07e87e0839715cc19f83550396186c6aa83a519d5072e0e5833b19e1072e0e9833b191e458c0bc835a8387188c61c8c1f1882312421890cb025240c48b1832d0f9a1d041d980f702f203ac1c141558c461742075c8e511ce212c4a985d681a735bc6468cef1af634dc8be91630cbe1f240bc85b480b320dc02781990bfa01640698c2d05861d5419e82bd0f9244d43c4878704361a6438b808b019e06044b9888d111e1b9444088490a120e1c06282931981034e027819900b20a4414082bd0436034c22280eb0e5637b423e87df111e070c27982331092106c4af83f3104a1f2411c80cf03020e1c66040d38522013c02c8281057a10d40cc821b0bfa188c2b9851b054a034c067844308fa1f7c080888d1122223c8088881118a21244b48509217e031409b80ad04b2400c325882d1b161484020846d077e0554180825d1cbe331a0aac7410a0608a441140d38a36013c02c8281057a066410d85fd0c4606044b9888d111e22044248509217e031409b8259105a3a446c5406192d225ac80888810fbe034a02cc8370ba6013c0cc81cb00b2111c61682c30eaa494408b82bd08fa179c2ef821b00c2146c10882a903f23f9c03985c70ad5018646586fd0f0d016602781990ba60a4402c82bd043611f431185b1070901660e5804f0ae604a431c844922fa374c030833f1c3e430480a815503160424186806300b1072e2e9804f0332305431185730c76187c80180c1057a086c0e5829105861d5423e85130c9625a44b583e111021f9c28d80890f0d072e0278199043615cc8018623039503060ee8639089245f48658dd3202a3a2c54e87510181072e1c2847c80c3018409441739a1e0e146a9413992d225ac808888112e60db2069c3951871018619f814c809f1344030804f0b25018602780d31e7e0be2027c4d101a618744bf80611cda013c02690d1235e161441b8bbf07ae2eba027c0d31cda18744bf8c2100c2188c0278173060604e41a88207043a07fc1698bc51786072c5e041ff874e0f1c5d681ff17690b4e10e8173184249743ce82d31b76104a169c62317a22f4c0e58bd4840f0d440ea8573035a0e9c181862317c22efc5d78b9d17be2f745e78521080e0a940cf84c103020cb472183048273034c736804f00c20c0c0b9861d12fe49743ce8b7316ee2dbc5b88b750802413492180c5026e04e2027c0d31842) (q (ReplayFast.packedGroup 6 0x1684692828707ca149c05280770b761c6c01382f10b3d009e396871b0209009600d863b000a491c29e401f80160014168863b0a7a491c41985a1132e47041de401b80160014168853f0c6a18ec29e85932382005c06e88330b42349414383e50c2a149c03b85bb004a20543d880bd020d005e16e85930c7614f410d80dd0495001641b800b000a006c00b8297003e117c0c28129037a34dc64185310fbe2234440802703be37e44f8830f18421c9c1f4927519ce30f41d589dd00bd009e0c28d35004e0e1407f83c2803f34ec09691d9036a3a548688275037e33cc6b990031afa0184626401b800a002c00d8297003e051400f853f0c6a117c01391c101fe0a5c19f8531007a00a4015840900a2010443f9011009e354c1438d7a809f423c3ef839106123452020d08f03da07bc21181348057311c61c8c49055a0e12014cc87183e0a1c647401f803e077c0918c211b0a32446268ea9050e21fc6ab90110616075a00fc01f189a35cc2fc8027052e094c6be8513005218544bf80c119e632443f388cb10fe1bf480882150a8e075a014d003068e361200fcd73004e46bc6be9003003d006e1a980290332006c005828908be0a440028281057a002c144847d0fbe22344408ea902a21382014c01b00160a2429f80cf000a0d4c29f833f044603c41e783710e7e0ecc7c2401b80160a2422f8291067e001401385d323820af400d847f033211f47df86350a26158c23487df0e821f543e8888d14da220410683e907e607bc040900e8037002c144802723820af42e9845f0522001423e85130ac61d0453683e903f60dc439f8f96800b002c0028017052e00a422f81850c6a00ac92e91b11842099400d40298016001400b80291a76009c09691d906320ae200bc0b70512117c0964005802e00a400282970289001619f8017046600142138199017e086c15e4005867e005c119851b005218d432480e906460fa41f68a6d104a380c1a987510fa203c4111806d00be0dc40028ff5058a3ce2014c00b0512048c61082b8802f002c01380170052470431a8297007a117c0338036807b497415b91b08053005c8e082bd043606641d1833f0c92191c1b8873f0b823fb200bc64700160a246b98d7d003e313415c8c2d0566374c818805d01ee005a00fc4c1052e0cfc0ed82751cda46bc30e842524ba46c4177904d248634646488d850f3a49d437e8cf3018a02ec09b817b02020a94037840710c2016c3c6803d123e248c221906703b2235c4a18d5707b613a48e8813d03461adc3a2801e804f00bc5f140179ae60d646c2400b9066005c014800b009e01048ec8083075a009c0354083802e00a4005922300d7229c12b4041802e002c027863b0a7a00ec03590d1008101ae4cb80268083002c04185b1005218ec29e80170076025c1af841f009e16842cb862323b20b741de806100a60bec30c8103102a34943d9843303020234142845a807720dc69f40178052005c8ec803b0082229c04c40418052002c91e88a7068201ac1ab403b8052005c005804f114e169a00bc833001600a48ec82dd0c7614f402786230b2e168410d80411a4a005c1af803b04ce014c2d880608077165c31d853d088e188c2d8806100a6186404183210f3a204440a872d05fe428c412808d0bce00ea041c83707c901862fe82368083013c005806b0b4100a603083030016020c419800b005201840668573071a013c1a68b8318160eb42fe862317720104602828f0bd22ff41c287df17e622341878881219227742b440cd80c2026600584dc810720cc5e5406190660182035c21b23590186005802900c207a420c840280c3002c014806104c613540278c31087a410426a800b197244a426a800b096a31d48d6804102923592030c0290016018410d826323520d5a030c0290016013c8d485a6805320cc41b802900162f9a014c837106600a2028c96b00c2220469b8ea91af500a600585970016188c014806b009e314468e80511ab6374c64a85b1088606442fe87df070a22340298881015a0c3c67b90bf207204dc062825907ca3aa469f8331083e0ff48588f1502350146005806b0052014464a8973111e21240c086230f9a46048d6852b07c901ae005804f0c46191c324806b1072087c10e80f5025245f4865903122c6374c3e4874101ee05e462e84eb01d62412035c8330016013c62882630779016621a827680a3002c131402988ce002e01480510015015e26a820280a3020c3d283ed08c610e410782c30eaa1b0c189828d199d002e01491290052002c8848302801700a48d48029001648f412a8029001648f421b8565009e15e42af91fd0ab2015c17384bb0fbe2234440809904d21f9c062815f105a301c09881531049002e00580510ab2015c12a91ad05ed015e014804f07ba20b41ec4051809e458c0948179105a2eec5d58bdb06c62daa005c02909aa012c01484d500160a0426d804f06d201342fe862306ca10d4065404d8436136a025c82d1975002e005804f006d002e01484d5087a118c02785730c7618e48be90cb0bde030481891631bea1b2484f906f0c3e042403581b7001615b402885b103921572015c12906dd00a6027802900b200ac41b820104fa009c31d85730b62012c0ef85cb02e2193c7a5404b840209f4013804b16ba2efc8d68057009a2f3a05bc83708d9) (ReplayFast.packedGroup 6 0x3ad41824199830a48fa0a4c00d01ba118c1e68098822304dc0fe410d815e00cc372811f0f121e2c088810d038a1292075c10d206101be075800d029214f41e6806e811b111c04682128293118c0a4419584f60cca050c0a122a505be318860d0061055e0ab854e8267005403040a38db6137a049c0f5010a04bc1438122802b0054006875d0a79005600680a302de0054099882b01b602bc7fe4015a06204248b18015012505be0b7903101ee3c1c00690dd032a20ac03680db026a04cc14a81a70c5204520cac82b0261028e006882b0131005600a80a304e505be8ec819882674764006816f087600344158133201a0262099c82b001a3c1c098806d206203dc0968431032a230445a82e5026a074c3a1831d056a47644c391630c7207743ae80f3065a3c247438eaf0132073c057823d1d5604846e781330e0a13bc5818e9e82d7106c126816a8297052c03384350215001e00392188293003429e40c38556036406184cb094d008601885011aee05240108149248a15da0a4c00d0291006e43b801a8337003406d4199801a05be415813880ab16bc094405380aa0904029908701b209c40b74193820e0646006882f01b9063e06d882f019d05f634e86a30f15038e41781068013106c1fe8a530012038c0be41779c5205da0c3c06102060864098418581ee0de20c1c09902ff20bc04d417d87d6385a0bdc82f0269025604a80ab04fd05de4dc813482eb20bc0b9c0670fbe007a0afc5bf00990016002817682ab00140cd400d800a0032018c0050061035600280d482a700146e14151800a3bba0a6c0051c29052e0028cac829300146fe4145800a2e0209fc005174d04f60028bb6827300146974135800a3682098c00518cd04be0028d58825b00146b54129800a300a091c0051b0d04760028dae823700146c64115800a36ca085c0051925041e0028be4820700146ca40ff800a35d207ec005179103d60028d3c81e700146a640f1800a3022076c00517ad03ae0028c0e81cb00145b340dd800a304206dc0051a0d034e0028cfa819f001467a40cd800a2e52065c00519b503060028cb6817f001465740bd800a32a205bc00518e502960028cbc813700146614099800a337a042c005189d020e0028c3e8103001462f407f800a336203bc005185d01c60028ccc80df001466e406d800a36a2035c00519a9019e0028d1a80c700145fd4061800a329202dc0af024214ec772826b00c2105416a8115053a018c29e805b0eae1f4c197406380c20b5429d826b022a1b9414e40618a76043c0b08063066e0e6a02ec05d17d1017e03f8a19062d017600280211b29016e223853880ab090420d9037045e4332029c41b07963b6c5578a8b0db60cd4040400f800a0134627804f001e33d468d8c93001a365440181d31b1a34f40298d591c2a016a029c005001a14f4002804d189e013c0298d75000a34f46c680551b0e0214062925b198501560028cc301e6047422180ab078a07d492d83f70672082c701887300e1014e002804d189e013c00784cf006d003e0028d1b192634f46c6800f1ab238540f3400f800a003429e8005001e08cc6ba400f800a35fc0068d950c12200c0e98d8d1a7a13040078d87166e14dc49f400f800a171c0078cc2809f0134002804f0486330a027c005001a0532026c005009a0084006882f1b650136002804d056a00840068427017e0014006804f00a6017402a4053800a00340278053105e14f400b8cde80bb20bc652817d1ad5016e3e68181046101560028e5080a700141db800d00a220bc6528d2f043209446d44051800a0034728404f800a3be2026c83500960134002882f004236ca026c005009a012c41780211b6a319c683804f194a090c66f404f800a0864315842f0326368430380ca809b0014025882f00423532007d25b001e063a025c005248a0032020c005063e330a01ec0051db900ee0028e06805f00144178ca4805700144178c92802f1d542238016805300146ac91ad1925009e0028a1e804b130409b83f4803f00146bf401b87a6118a005c3b10015005e0f9826b078a0c4c11082af0135002e2008e8c800b002c002801b003e009400291a9000a005c26a84dd003f001400f843d005241ac013402989aa48a401784c70dc20732013c005003e135400582d8804b46a412b401f800a10f4835800b000a006c00b804a8037487c0964017802e118c0024017802e46a40024017896a0cfc00b801b0a7e0f4a00dc0050036229c894910d002e156c01b910d00a9006e00280170ab648f4268845f2452052c263875107d619a400d806d0f161a7427b80c501b60394076801f06d217f4134887f2022009407b84db025e189c10487df0b49009608e84f1023d007e02683688037001400b845f0ab644a42688036802f0014101800b17260014268800b2352052c16481ab07fe005c140804d00362234440821703dd006e00d800b09b61f7c669401b8016069200bc00509a244a401b8005235248f4268843d0c7618e48be85ef0182458c818825f021237d43c8861f212e0a6c0474005906e18ec002853d00160b4400d8017048a04fc09640178036002c00282d10c7614f402985932382037416e80170c4e20cc2d0803b025a0dcc868859706be1194030401b800a164c012801b003e002c00282d10a7e18d431d853d1066)))) (q (q (ReplayFast.packedGroup 6 0x18d485d84c7047e054489484d500fe03040a18070808714fc0214053832e0b82021c0e300a60f3c06f8027829a0114013882f024604bc1968043018a00ca029c04701c60534404873f02a2200c31a8ec500a601140308027105e042c091812f08660cb4124925111a63f34052809105d60bb41748f451fba0a9c7e34053901205440a6873f1f0a3f3422b808700a303a492d809a808f0034031800d0c7211240ee8dd324d6458c81880eb0316042404e917d01523a2c137803b05c50106200840b020500ee818810900760afc04f80e1024100ee0238030805f0fbc1f683e9053a0d3c14f402d817a026a014c0a50271001e0c98029005a00346e9805b00a201740208dd3001a110c02280c3007600bc29f81f3009a0cc41df841b00f606e4446888102ee04dc735800700a6426202ec04502f600ec017818f03120f7c0364007877e110c02e87d704f206cc003405d888637548df805381121f4c1988443011629dc3a680ca800f106c1df833101f209fc0b080070ce20aac4df814f02d60592020c1930082014c06140418082064a028c1931ba600340148045043200ba016c0290326014419e853f009a0cc41df8e33029e00b2028c0290326110c061853f03e601341df805d237e42640288dd480bb030c02e874d047e022a02ec1f30166428a014c1930052010629f805b001d00a601480c2805b00b40c691bc805301743aa800903e60b0c3e98073008200a202ec1931ba6042c0e0811b0c560efc02281d300ce007c02e80cf00be2254035c00d020609b407f85410a420c54091405f8186064c02983bf1ba6110c1168179237e0ccc705806a80bb007c06181f300ce064c1df8dd30216110c02e822d02f20ccc04a837902423fac0d7405d808a064c6e98067054a042c006801f086a070408d862b077e040c30484111006110c0e9888d112a220445a899f10e201740f881270136014407f87110a821cec1668521019101760c982b5001a0efc221808300a2060a02dc00d01860b0c3aa87d303060a2c15880a30f1101460558f4924b63fac05c811901f5011602280510109011607284d500ed01068ec89990023117c22382c30eaa045c07f800d00ba033c38880030f0e1e24022906f18b21a6404680490022109c06d91908023043c8ec8011029e31c437791bc8053111c3aa90cb08be045c006805d01fe0214303801f0982042c0ea811b24a2177c2f382c30052033c04187110fce02d4710887f110a1e7480889250f0e1e2436f854712e61394837812f08ee017c04687a90ade043c1d0815701e900a6006805d08be046c16187552196111c822800900520e4c07a81f900b61ea40208f8481631cfc05881711eb5018e06180b7006220bc08380630c7242ec11f84c6816f00c46e080dc80c7030c069813d087a018c43b80fc80c744a409f82a5017603b405b80dd081e200c03180f100620cfc19687a9076648740a281dd1e0e18e48be90cb01ca2a74893875103a60cec3ed86e902521e5c46986130be604441a540d3887202ec07680b700c603c48ec82c30eaa05140d6815310ee037407e81f90f5207847b885071ed902ee23183c1019902de018910d018501ee417806c8043008407f404b8cee02ec55c4029805203d2021c65d20a20922008c3cb0156496c7a4886305be004405c80fa8043034c4178021009604d2010c82f106a00844e08f950086334405b80310896057c055807b1e91034e069882f248a33f2089c00d0266002a07cc4430662065206cc62b01b1014e1e2805281df02bc72f404d8896013206dc3f9050502a62cd82f4810f021c05440d983aa03e206ac40b08d502063008609010102f60aa80bc8187030c03740cb8be2264a05ac085020603fc00f811b0246200c6dc80b50649008e081810b064a464c0b9401d8046007408940c38eba003429e882b0186003404c40c3801a20ac26a80dc80e302f40388691013102fe38c874d0f0d02de3188494816b051c43f40b181ca03f40a18128814f200c26088f50e750296052882f00cd029609e84d5017d01ae090811f01b22baa002c0a5017e01ac00280b7243a032a04bc725049e1ef43f140098656111c6f1858b0552025c0e8841b0422030c0048e35023d00260b080088107035407f406180c203d4202808280c310042048084807b02c475f400b801a052406e806f0016026401e8103025a02ac1e580a7076a117c08a87cd075201840c3818112e6223c47181a104ba397a053c3cb014e0e640ad80b500c100f6096803d014e0e6403080990796056c05ac115023a0614163403d820604c401e8061030e101409c812d0856026405580b501ee01ec06d82a50636081416d407b87963edc4ab807b211902d609681390132074c03681b90202224c05a839d01b502d618d8e0d044d00f6818898702120afc1238098801700340a48103025a037403780f3007a02d408a80ef08be04e48e08131065a040c2158061030e3bdc08e863500da06e4005888f11c60dfc1c081791d59002e2dd81d3065a100421581b9020218b44468891111e404442588e311fe002c17482f310e2176c2888491044903be04c80df810e00cc07480a8816b00340968149020600f406e8573009a03cc19684010856066403080b501de037c06d811d0e7e054403681350bfe148431484c123b204e418d82a51d62) (q (ReplayFast.packedGroup 5 0x6a41e28024805f008402d8106805718d424f40278156005409581c71e9216ec1dc4021832220bc225875d001a002c002800724b207ec0ae80d703520fac0298024802b40c40848449004247644c38027002a01bc015807501420062015c021089247644c3801500de009c0ee917d21963a2c3648a9d00921b940578033021a2c54017804a804f009c8bd8021040205fc08940278076009c06691c1009d009e00a806f004210ec02390cb22fa1d448b1846302da006c818810922c6470404781bb036e422484a8120804b071c7e5809c804347f40238065000d005e2e4816e800b005c01080050476009a010c0050042442401080170086011c01a802a80430084021804702a606b42e580251ed247ec0c94021804239bc0024035815a20bc091811b025e01a41634021802e00140108027800e00d40714021875e001400b8043008e05fc1e585cb004a054c0d680391ec1001602e801710120544002802709a2008402180470216048c08d80cf003e07541a486010a42029c02880fe804f005c00284d101c5001600b88090086001401384d50099009e0028017000e009a002c0171012010c002804d82a2172c01280b0800b010c026800508c6026a002c3af0086011c02a923d00ae001202ac007079d00e6021804702a606b44cc85cb004a3da41e880390061008689480210325009602a83268043009415a80171006010c023912900c20114040826d004200ac038806d00c501c610c812f0246046c00f84c101b101b602380250012018400b80432252018c022802b101205d44468881064a38a40628137059e060a031c04d012501860738060804b0ad400b8043008e01740319129000e042c091811b003e1084073803503aa18ac30085210b5e09b40fb80f5004a0082031c0632252001a031c05d09a2041a02ec82f002f00343ae800b002e0174225800701ce0374030c91d0241005e00b805d801a1d74005810300b748f405d4017801a066c3ae800b0896001c02d875d00160c6c09c8099002e037202dc00d01ba00d40a8873f01e60edc7e68053878a0262021c75d008614fc0054043905e010c02d8053008a0564083405380ba014a02fc0ad1331017602d81e3008e293c02d804703c6266402183cb0b8204aa029c05d00b6010c023802b03c6001c30484110c6a20bc097801f08661e9c02f888d1122224c440899f118a0a841928e291016031409d81410dfa4944033810100c2033c20d855500a5018606382c10e1a1bfc15d822b05f9017e928817280bb016c417812280b739bc021c809008613440228635087a209485d84c700b6033437280af02fa12e42ca84be80b7) (ReplayFast.packedGroup 4 0x8420d91290006012419a87b5020e058c1b582410135000e894800502d201140008755004200540068555012e03140b18999004500063c387890d321bf43ae80070016200c0108015000a00ac085812f03aa10cc01c8003008a1044304800108be29b4214806707e20fa405f8717019e020c07f82a50136002407a87a90dd20492004c80302c60f2c1b381671dbd0006010802b0236001c3c387890d32001401c8003025e00540858001001e002487180f501ee0782007c11b002a042c0ea80670066003a000c001000e1e1c3c48699000a00e4001802b001a1cf4008819d06c1004600280070042003c00e802680030084003802b025e046c3e687870f121a6400280390006005405f87171d1600440008823001e0fc41f4805f0136047c09083cb0049000e37e8003001a117430b806103f61cf401a83e91d16208a01cc02b0042041a01ac29916521bcc082402b887a00d443b802a806b1e240f286c30f0e1a6491480071d160124002800d225202b4837802f823e048405c837a8057118c00387890dca0f4a013c163004e026a00ec005002a02b408f8121003a034403c807d005e00ac007402f804200ba019c0150216007c080862d1eca2254035802f8796026a012c0b91d31001e010800500b6001c017815d03f622c404d83eb01ae))) (q (ReplayFast.packedGroup 3 0x4600480010eaa003400180290eba001c005880300420054008810b025e052c07a80ff0082063c0ea87a9065a0a942c84011801e002426a8030801f00043aa80070012000c010800f013613442318015006e0f4a007c0212252026a004c0090dca00240108003001e041c12d90350f160054003800300021d5415380131e560062007c03d0009002600280070042026c21e801b015a00ba001ce6f0042041c01080010eaa00140038003023618d42dd85270596098404d4003802a008408580010eaa019c00f81010006033c1528007029604bc3a08f6500b2224401688c507960c0412e80ee800700043a8874d000a) (q (ReplayFast.packedGroup 2 0x44a400882b5001e00240008755001a000c014874d000a1d043ae80070016008400a810b025e052c00f814d01ea03fc02081d50f520cb408086051fee046c31a8013054630a437e872510160354082899d046a40442378175045a379c4cc4013865a200c374887503d6234c4ce832906963c14466803f0d7d) (ReplayFast.packedGroup 0 0xc00b800080071954000c0c30022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35805 : (runProg 6 (evenMask 217) (s35805,get4 s35805 0) p35805).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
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
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6263 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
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
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 57] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6619 := (m.poolC false [39, 57] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6691 := (m.poolC false [54, 57] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h60 h64 h72 h80 h88 h100 h103 h104 h124 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35805 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u60 Z3076 60),Z7846,(R u1 Z3 1)⟩,⟨Z724,Z4124,Z724,Z724⟩,⟨(R u29 Z1501 29),(R Z5036 u12 12),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2335 45),Z6090,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u65 Z129 65),Z3452,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z986,(R Z4286 u20 20),Z986,Z986⟩,⟨(R Z1735 u36 36),Z5233,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2521 113),Z6390,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z320,Z3615,Z320,Z320⟩,⟨Z1174,Z4539,Z1174,Z1174⟩,⟨Z1982,Z5489,Z1982,Z1982⟩,⟨Z2744,Z6630,Z2744,Z2744⟩⟩,⟨⟨Z531,Z3811,Z531,Z531⟩,⟨Z1382,(R Z4932 u12 12),Z1382,Z1382⟩,⟨Z2209,(R Z5728 u103 103),Z2209,Z2209⟩,⟨(R (R Z2887 u104 104) u128 128),(R (R Z7432 u80 80) u88 88),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z798 u8 8) u12 12),(R Z4159 u103 103),(R (R Z798 u8 8) u12 12),(R (R Z798 u8 8) u12 12)⟩,⟨(R u93 Z1534 93),Z5064,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2382,Z6182,Z2382,Z2382⟩⟩,⟨⟨(R u72 Z179 72),Z3489,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R Z1041 u88 88),Z4347,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u100 Z1846 100),Z5298,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2553 113),(R Z6458 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),Z3672,(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104)⟩,⟨Z1216,(R Z4623 u103 103),Z1216,Z1216⟩,⟨(R u45 Z2084 45),Z5554,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2771,(R Z6798 u104 104),Z2771,Z2771⟩⟩,⟨⟨Z554,Z3875,Z554,Z554⟩,⟨Z1406,(R (R Z4958 u12 12) u103 103),Z1406,Z1406⟩,⟨Z2237,Z5809,Z2237,Z2237⟩,⟨(R u60 Z2950 60),(R Z7481 u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3320,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z920,Z4206,Z920,Z920⟩,⟨(R u93 Z1591 93),Z5127,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u64 Z2451 64),(R Z6262 u104 104),(R u64 Z2451 64),(R u64 Z2451 64)⟩⟩,⟨⟨(R u65 Z233 65),Z3538,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1111,Z4403,Z1111,Z1111⟩,⟨(R u45 Z1873 45),(R Z5366 u20 20),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2602 113),Z6514,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z477,Z3708,Z477,Z477⟩,⟨Z1316,Z4694,Z1316,Z1316⟩,⟨Z2155,Z5606,Z2155,Z2155⟩,⟨Z2787,(R Z7080 u80 80),Z2787,Z2787⟩⟩,⟨⟨Z606,(R Z4065 u12 12),Z606,Z606⟩,⟨Z1444,(R Z4982 u12 12),Z1444,Z1444⟩,⟨(R u100 Z2277 100),Z5958,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R Z2994 u124 124),Z7547,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3365,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z954,Z4246,Z954,Z954⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5178,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2497 49),(R Z6337 u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u72 Z284 72),Z3574,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R Z1145 u88 88),Z4495,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1946,(R Z5413 u20 20),Z1946,Z1946⟩,⟨Z2667,Z6574,Z2667,Z2667⟩⟩,⟨⟨Z500,Z3738,Z500,Z500⟩,⟨Z1353,(R (R Z4913 u12 12) u103 103),Z1353,Z1353⟩,⟨Z2180,(R Z5682 u103 103),Z2180,Z2180⟩,⟨Z2844,(R Z7300 u80 80),Z2844,Z2844⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4095 u12 12),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1478 29),(R Z5005 u12 12),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2314 109),Z6018,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u60 Z3056 60),Z7735,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3158,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z748,Z4131,Z748,Z748⟩,⟨(R u29 Z1506 29),(R Z5042 u12 12),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2339 45),Z6118,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3458,(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1019,(R Z4296 u20 20),Z1019,Z1019⟩,⟨(R u100 Z1753 100),Z5253,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2525 49),Z6410,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u72 Z328 72),Z3633,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1191,Z4548,Z1191,Z1191⟩,⟨Z1996,Z5510,Z1996,Z1996⟩,⟨Z2749,Z6658,Z2749,Z2749⟩⟩,⟨⟨(R Z536 u12 12),Z3824,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1386,(R (R Z4939 u12 12) u20 20),Z1386,Z1386⟩,⟨Z2213,Z5734,Z2213,Z2213⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),(R Z7444 u80 80),(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 (R Z3263 u125 125) 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4169,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1553,(R Z5073 u20 20),Z1553,Z1553⟩,⟨(R u45 Z2393 45),Z6194,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u100 Z183 100),Z3498,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u93 Z1070 93),Z4362,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u100 Z1853 100),(R Z5322 u20 20),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2557 113),(R Z6474 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z429,Z3679,Z429,Z429⟩,⟨(R (R Z1227 u8 8) u20 20),(R Z4636 u103 103),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R u109 Z2115 109),Z5572,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2775,(R Z6944 u80 80),Z2775,Z2775⟩⟩,⟨⟨Z559,Z3879,Z559,Z559⟩,⟨Z1410,(R Z4962 u12 12),Z1410,Z1410⟩,⟨Z2241,(R Z5830 u103 103),Z2241,Z2241⟩,⟨(R u60 Z2959 60),(R (R Z7504 u88 88) u104 104),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3333,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z924,Z4212,Z924,Z924⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z5140 u103 103),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u64 Z2455 64),(R Z6294 u80 80),(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨Z256,Z3543,Z256,Z256⟩,⟨Z1117,Z4427,Z1117,Z1117⟩,⟨(R u109 Z1906 109),(R Z5383 u20 20),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2612 113),Z6535,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z483 u12 12),Z3715,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1329,Z4703,Z1329,Z1329⟩,⟨Z2159,Z5638,Z2159,Z2159⟩,⟨(R Z2808 u63 63),Z7165,(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4071 u12 12),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1451,(R Z4986 u12 12),Z1451,Z1451⟩,⟨(R u100 Z2286 100),Z5974,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z2999,(R Z7609 u104 104),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3373,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z962,(R Z4256 u20 20),Z962,Z962⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5188,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2508 113),Z6350,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u72 Z288 72),Z3579,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1149,Z4520,Z1149,Z1149⟩,⟨Z1957,Z5438,Z1957,Z1957⟩,⟨Z2681,Z6582,Z2681,Z2681⟩⟩,⟨⟨Z504,Z3758,Z504,Z504⟩,⟨Z1357,(R Z4917 u12 12),Z1357,Z1357⟩,⟨Z2184,Z5698,Z2184,Z2184⟩,⟨(R u64 Z2848 64),Z7346,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z685,(R Z4100 u12 12),Z685,Z685⟩,⟨(R u93 Z1484 93),(R Z5010 u12 12),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2319 109),(R Z6042 u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u60 Z3060 60),(R Z7773 u104 104),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3205 u125 125) u128 128),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z771 u80 80),Z4139,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1510 29),(R Z5049 u12 12),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2359 109),Z6131,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R (R (R (R Z166 u8 8) u12 12) u20 20) u36 36),Z3464,(R (R (R (R Z166 u8 8) u12 12) u20 20) u36 36),(R (R (R (R Z166 u8 8) u12 12) u20 20) u36 36)⟩,⟨Z1029,Z4316,Z1029,Z1029⟩,⟨Z1765,Z5262,Z1765,Z1765⟩,⟨(R u49 Z2529 49),Z6426,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u72 Z334 72),Z3641,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R Z1195 u88 88),Z4599,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2003,Z5527,Z2003,Z2003⟩,⟨Z2754,Z6678,Z2754,Z2754⟩⟩,⟨⟨Z543,Z3840,Z543,Z543⟩,⟨Z1394,(R (R Z4945 u12 12) u20 20),Z1394,Z1394⟩,⟨Z2220,Z5741,Z2220,Z2220⟩,⟨(R u113 Z2921 113),(R Z7459 u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u64 Z3280 64),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4175,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1564 29),(R Z5084 u20 20),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6210,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨(R u100 Z187 100),Z3506,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u93 Z1083 93),Z4378,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u100 Z1860 100),(R Z5338 u20 20),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u49 Z2577 49),(R Z6481 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3684,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1281 93),Z4651,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2133,Z5587,Z2133,Z2133⟩,⟨Z2779,(R Z6975 u88 88),Z2779,Z2779⟩⟩,⟨⟨Z563,(R Z4052 u12 12),Z563,Z563⟩,⟨Z1414,(R Z4970 u12 12),Z1414,Z1414⟩,⟨(R u60 Z2248 60),Z5853,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z2978,(R Z7523 u104 104),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3351,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z928,(R Z4223 u103 103),Z928,Z928⟩,⟨Z1623,Z5144,Z1623,Z1623⟩,⟨(R (R Z2484 u80 80) u128 128),(R Z6310 u80 80),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨(R Z269 u8 8),Z3550,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1128,Z4444,Z1128,Z1128⟩,⟨Z1925,(R Z5388 u20 20),Z1925,Z1925⟩,⟨(R u113 Z2616 113),Z6543,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z489,Z3721,Z489,Z489⟩,⟨Z1337,(R Z4904 u12 12),Z1337,Z1337⟩,⟨Z2165,Z5654,Z2165,Z2165⟩,⟨(R u127 Z2818 127),(R Z7207 u104 104),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨Z618,(R Z4078 u12 12),Z618,Z618⟩,⟨(R Z1462 u124 124),(R Z4993 u12 12),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2300 45),Z5986,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u127 Z3037 127),(R (R Z7662 u88 88) u104 104),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3401,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z970,(R Z4262 u20 20),Z970,Z970⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5199 u20 20),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2512 113),Z6366,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z292,Z3589,Z292,Z292⟩,⟨Z1154,Z4526,Z1154,Z1154⟩,⟨Z1969,Z5457,Z1969,Z1969⟩,⟨(R u113 Z2708 113),Z6591,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z508,Z3767,Z508,Z508⟩,⟨Z1362,(R Z4923 u12 12),Z1362,Z1362⟩,⟨Z2188,Z5718,Z2188,Z2188⟩,⟨(R u64 Z2854 64),Z7392,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z696,(R Z4106 u12 12),Z696,Z696⟩,⟨(R u93 Z1489 93),(R Z5024 u12 12),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2326 109),Z6058,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 (R u60 Z3065 60) 64),(R Z7804 u104 104),(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3209 u125 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z780,Z4148,Z780,Z780⟩,⟨(R u93 Z1530 93),Z5059,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2363 109),Z6150,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u100 (R u72 Z174 72) 100),Z3471,(R u100 (R u72 Z174 72) 100),(R u100 (R u72 Z174 72) 100)⟩,⟨(R Z1036 u88 88),Z4334,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1788 u36 36),Z5280,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2549 113),Z6442,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),Z3647,(R (R (R u72 Z401 72) u80 80) u104 104),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨(R Z1199 u88 88),Z4608,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2044,Z5536,Z2044,Z2044⟩,⟨Z2764,Z6690,Z2764,Z2764⟩⟩,⟨⟨Z547,Z3866,Z547,Z547⟩,⟨Z1401,(R (R Z4950 u12 12) u20 20),Z1401,Z1401⟩,⟨Z2225,Z5797,Z2225,Z2225⟩,⟨(R u113 Z2934 113),(R (R Z7466 u80 80) u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u64 Z3284 64),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z901,Z4184,Z901,Z901⟩,⟨(R u93 Z1581 93),Z5104,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R Z6246 u88 88),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3531,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1101,(R Z4390 u103 103),Z1101,Z1101⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5348 u20 20),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u49 Z2588 49),Z6494,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z465,Z3690,Z465,Z465⟩,⟨(R u93 Z1293 93),Z4667,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2146,Z5601,Z2146,Z2146⟩,⟨Z2783,(R Z7013 u104 104),Z2783,Z2783⟩⟩,⟨⟨Z595,(R (R Z4058 u12 12) u20 20),Z595,Z595⟩,⟨(R (R Z1434 u12 12) u20 20),(R Z4975 u12 12),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u100 Z2270 100),(R Z5907 u88 88),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z2990,(R Z7541 u104 104),Z2990,Z2990⟩⟩⟩,⟨⟨⟨Z87,Z3357,Z87,Z87⟩,⟨Z933,Z4233,Z933,Z933⟩,⟨Z1627,Z5163,Z1627,Z1627⟩,⟨(R u49 Z2490 49),(R Z6315 u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u72 Z276 72),Z3568,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1140,Z4463,Z1140,Z1140⟩,⟨Z1937,(R Z5398 u20 20),Z1937,Z1937⟩,⟨(R u100 Z2660 100),Z6554,(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨Z496,Z3729,Z496,Z496⟩,⟨Z1348,(R Z4908 u12 12),Z1348,Z1348⟩,⟨Z2175,Z5658,Z2175,Z2175⟩,⟨(R u127 Z2831 127),(R Z7269 u104 104),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4088 u12 12),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1470 29),(R Z4998 u12 12),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2307 45),Z6002,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u127 Z3044 127),(R Z7680 u88 88),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3417,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z982,(R Z4278 u20 20),Z982,Z982⟩,⟨Z1729,Z5211,Z1729,Z1729⟩,⟨(R u113 Z2516 113),Z6374,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z314,Z3595,Z314,Z314⟩,⟨Z1165,Z4534,Z1165,Z1165⟩,⟨(R Z1974 u104 104),Z5462,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2720 113),(R Z6610 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z512,Z3794,Z512,Z512⟩,⟨Z1374,(R Z4928 u12 12),Z1374,Z1374⟩,⟨Z2197,Z5723,Z2197,Z2197⟩,⟨(R u64 Z2858 64),(R Z7421 u80 80),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4115 u12 12),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1494 93),(R (R Z5030 u12 12) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2331 45),Z6074,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 (R u60 Z3069 60) 64),(R Z7812 u104 104),(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u45 (R u29 Z3115 29) 45),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z729,(R Z4126 u20 20),Z729,Z729⟩,⟨(R u29 Z1502 29),(R Z5037 u12 12),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2336 45),Z6102,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z130 65),Z3454,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z988,(R Z4290 u20 20),Z988,Z988⟩,⟨(R Z1736 u36 36),Z5236,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2522,Z6394,Z2522,Z2522⟩⟩,⟨⟨(R Z321 u8 8),Z3618,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1186,Z4540,Z1186,Z1186⟩,⟨Z1983,Z5494,Z1983,Z1983⟩,⟨Z2746,Z6634,Z2746,Z2746⟩⟩,⟨⟨Z532,Z3818,Z532,Z532⟩,⟨Z1383,(R Z4933 u12 12),Z1383,Z1383⟩,⟨Z2210,(R Z5730 u103 103),Z2210,Z2210⟩,⟨(R (R Z2888 u88 88) u128 128),(R Z7437 u80 80),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z799 u8 8) u12 12),(R Z4160 u103 103),(R (R Z799 u8 8) u12 12),(R (R Z799 u8 8) u12 12)⟩,⟨(R u93 Z1535 93),Z5067,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2383 45),(R Z6186 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u100 (R u72 Z180 72) 100),Z3493,(R u100 (R u72 Z180 72) 100),(R u100 (R u72 Z180 72) 100)⟩,⟨Z1042,Z4351,Z1042,Z1042⟩,⟨(R u100 Z1847 100),Z5303,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2554 113),(R (R Z6462 u88 88) u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z406,Z3674,Z406,Z406⟩,⟨(R (R Z1222 u8 8) u20 20),(R Z4630 u103 103),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u45 Z2089 45),(R Z5561 u103 103),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2772,(R Z6826 u88 88),Z2772,Z2772⟩⟩,⟨⟨Z555,Z3876,Z555,Z555⟩,⟨Z1407,(R Z4959 u12 12),Z1407,Z1407⟩,⟨Z2238,(R Z5818 u103 103),Z2238,Z2238⟩,⟨Z2952,(R Z7484 u80 80),Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3325,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z921,Z4209,Z921,Z921⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5133,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u64 Z2452 64),(R Z6263 u104 104),(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z244,Z3539,Z244,Z244⟩,⟨Z1112,Z4414,Z1112,Z1112⟩,⟨(R u45 Z1880 45),(R Z5368 u20 20),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2603 113),Z6518,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z478,Z3710,Z478,Z478⟩,⟨Z1321,Z4695,Z1321,Z1321⟩,⟨Z2156,Z5620,Z2156,Z2156⟩,⟨Z2797,(R Z7087 u104 104),Z2797,Z2797⟩⟩,⟨⟨Z607,(R Z4066 u12 12),Z607,Z607⟩,⟨Z1445,(R (R Z4983 u12 12) u103 103),Z1445,Z1445⟩,⟨(R u100 Z2279 100),Z5962,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R Z2995 u124 124),Z7559,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3366,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z957 u20 20),Z4247,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5181,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2505 49),(R Z6341 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u72 Z285 72),Z3575,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1146,Z4506,Z1146,Z1146⟩,⟨Z1948,(R Z5423 u103 103),Z1948,Z1948⟩,⟨(R u100 Z2670 100),Z6575,(R u100 Z2670 100),(R u100 Z2670 100)⟩⟩,⟨⟨Z501,Z3739,Z501,Z501⟩,⟨Z1354,(R Z4914 u12 12),Z1354,Z1354⟩,⟨Z2181,Z5688,Z2181,Z2181⟩,⟨(R u64 Z2845 64),(R Z7305 u80 80),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z671,(R Z4096 u12 12),Z671,Z671⟩,⟨(R u29 Z1479 29),(R Z5006 u12 12),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 Z2315 109),Z6022,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 (R u60 Z3057 60) 64),Z7738,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3183,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z750,Z4134,Z750,Z750⟩,⟨(R u29 Z1507 29),(R Z5043 u12 12),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2356 109),(R Z6122 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),Z3460,(R (R (R Z163 u8 8) u12 12) u36 36),(R (R (R Z163 u8 8) u12 12) u36 36)⟩,⟨Z1023,(R Z4306 u20 20),Z1023,Z1023⟩,⟨Z1755,Z5259,Z1755,Z1755⟩,⟨(R u49 Z2526 49),Z6414,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u72 Z329 72),Z3635,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1192,(R Z4590 u103 103),Z1192,Z1192⟩,⟨Z1998,Z5516,Z1998,Z1998⟩,⟨Z2750,Z6662,Z2750,Z2750⟩⟩,⟨⟨Z539,Z3830,Z539,Z539⟩,⟨Z1388,(R (R Z4941 u12 12) u20 20),Z1388,Z1388⟩,⟨Z2215,Z5736,Z2215,Z2215⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R Z7445 u80 80) u104 104),(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u64 (R u60 Z3275 60) 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4170,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1554 29),(R Z5077 u20 20),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2395 45),Z6195,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u72 Z184 72),Z3500,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u93 Z1076 93),Z4363,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u100 Z1854 100),(R Z5325 u20 20),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2558 113),(R Z6475 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3680,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1254,(R Z4642 u103 103),Z1254,Z1254⟩,⟨(R u109 Z2116 109),Z5575,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2776,(R Z6951 u104 104),Z2776,Z2776⟩⟩,⟨⟨Z560,Z3881,Z560,Z560⟩,⟨Z1411,(R Z4964 u12 12),Z1411,Z1411⟩,⟨Z2242,Z5838,Z2242,Z2242⟩,⟨(R u60 Z2961 60),(R Z7505 u88 88),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3335,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z925,Z4219,Z925,Z925⟩,⟨Z1606,Z5141,Z1606,Z1606⟩,⟨Z2457,(R Z6298 u80 80),Z2457,Z2457⟩⟩,⟨⟨Z265,Z3545,Z265,Z265⟩,⟨Z1119,Z4435,Z1119,Z1119⟩,⟨(R u109 Z1917 109),(R Z5384 u20 20),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2613 113),(R Z6538 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z485 u12 12),Z3716,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1330,Z4714,Z1330,Z1330⟩,⟨Z2160,Z5643,Z2160,Z2160⟩,⟨Z2810,(R Z7195 u80 80),Z2810,Z2810⟩⟩,⟨⟨(R Z614 u80 80),(R Z4074 u12 12),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1453,(R Z4987 u12 12),Z1453,Z1453⟩,⟨(R Z2291 u124 124),Z5978,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R u60 Z3003 60),Z7625,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3375,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z967,(R Z4258 u20 20),Z967,Z967⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5193 u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2509 113),(R Z6354 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u72 Z289 72),Z3582,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1151,(R Z4522 u103 103),Z1151,Z1151⟩,⟨Z1960,Z5443,Z1960,Z1960⟩,⟨(R u49 Z2682 49),Z6586,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z505,Z3759,Z505,Z505⟩,⟨Z1358,(R Z4919 u12 12),Z1358,Z1358⟩,⟨Z2185,Z5700,Z2185,Z2185⟩,⟨(R u64 Z2849 64),Z7351,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z686,(R Z4102 u12 12),Z686,Z686⟩,⟨(R u93 Z1485 93),(R (R Z5021 u12 12) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2321 109),Z6046,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u60 Z3061 60),Z7789,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3206 u125 125) u128 128),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z772 u80 80),Z4143,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1527 93),(R Z5052 u12 12),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2360 109),Z6134,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R (R (R (R Z167 u8 8) u12 12) u20 20) u36 36),Z3465,(R (R (R (R Z167 u8 8) u12 12) u20 20) u36 36),(R (R (R (R Z167 u8 8) u12 12) u20 20) u36 36)⟩,⟨Z1030,Z4326,Z1030,Z1030⟩,⟨Z1782,Z5263,Z1782,Z1782⟩,⟨(R u49 Z2530 49),Z6430,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3642,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1196 u88 88),Z4603,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2032,Z5530,Z2032,Z2032⟩,⟨Z2755,Z6681,Z2755,Z2755⟩⟩,⟨⟨Z544,Z3854,Z544,Z544⟩,⟨Z1395,(R (R Z4946 u12 12) u20 20),Z1395,Z1395⟩,⟨Z2222,Z5743,Z2222,Z2222⟩,⟨(R u113 Z2927 113),(R (R Z7461 u80 80) u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u64 (R u60 Z3281 60) 64),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4176,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1565 29),(R Z5086 u20 20),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2412 109),Z6214,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z194,Z3527,Z194,Z194⟩,⟨Z1091,Z4379,Z1091,Z1091⟩,⟨(R u100 Z1864 100),(R Z5343 u20 20),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u49 Z2578 49),(R Z6482 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3686,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1286 93),Z4655,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2136,Z5593,Z2136,Z2136⟩,⟨Z2780,(R Z6979 u88 88),Z2780,Z2780⟩⟩,⟨⟨Z564,(R Z4054 u12 12),Z564,Z564⟩,⟨(R u60 Z1417 60),(R (R Z4971 u12 12) u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2254 60),Z5855,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z2979,(R Z7531 u104 104),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3352,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z930,(R Z4224 u103 103),Z930,Z930⟩,⟨(R u64 Z1624 64),Z5146,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u128 128),(R Z6311 u80 80),(R (R (R Z2485 u80 80) u104 104) u128 128),(R (R (R Z2485 u80 80) u104 104) u128 128)⟩⟩,⟨⟨(R Z270 u8 8),Z3563,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1131,Z4451,Z1131,Z1131⟩,⟨Z1931,(R (R Z5391 u20 20) u103 103),Z1931,Z1931⟩,⟨(R u113 Z2617 113),Z6546,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z491,Z3722,Z491,Z491⟩,⟨Z1342,(R (R Z4905 u12 12) u20 20),Z1342,Z1342⟩,⟨Z2166,(R Z5655 u103 103),Z2166,Z2166⟩,⟨Z2820,Z7243,Z2820,Z2820⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4079 u12 12),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1463 u124 124),(R (R Z4994 u12 12) u103 103),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2301 45),Z5990,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u127 Z3038 127),(R (R Z7663 u88 88) u104 104),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3408,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z971,(R Z4266 u20 20),Z971,Z971⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5203 u20 20),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2513 113),(R Z6369 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z293,Z3591,Z293,Z293⟩,⟨Z1155,Z4527,Z1155,Z1155⟩,⟨(R Z1971 u104 104),Z5458,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2713 113),Z6594,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z509,Z3773,Z509,Z509⟩,⟨Z1365,(R Z4924 u12 12),Z1365,Z1365⟩,⟨Z2189,Z5719,Z2189,Z2189⟩,⟨(R u64 Z2855 64),(R (R Z7403 u80 80) u104 104),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z714,(R Z4107 u12 12),Z714,Z714⟩,⟨(R u93 Z1490 93),(R Z5025 u12 12),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6062,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨(R u60 Z3066 60),(R Z7808 u104 104),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3254 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z781,Z4155,Z781,Z781⟩,⟨(R u93 Z1531 93),Z5060,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2364 109),Z6154,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z175,Z3472,Z175,Z175⟩,⟨(R Z1037 u88 88),Z4336,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1789 u36 36),(R Z5287 u103 103),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2550 113),(R Z6450 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z3649,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1203,Z4614,Z1203,Z1203⟩,⟨(R (R Z2053 u8 8) u36 36),Z5537,(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,⟨Z2768,Z6691,Z2768,Z2768⟩⟩,⟨⟨Z548,Z3868,Z548,Z548⟩,⟨Z1402,(R Z4953 u12 12),Z1402,Z1402⟩,⟨Z2231,Z5800,Z2231,Z2231⟩,⟨(R Z2942 u125 125),(R Z7472 u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3317,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z904 u20 20),(R Z4190 u20 20),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1582 93),Z5110,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2435,Z6254,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z226 65),Z3533,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1105,(R Z4392 u103 103),Z1105,Z1105⟩,⟨(R u100 Z1868 100),(R Z5350 u20 20),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u49 Z2589 49),Z6498,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z466,Z3691,Z466,Z466⟩,⟨(R u93 Z1299 93),Z4675,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2150,Z5602,Z2150,Z2150⟩,⟨Z2784,Z7017,Z2784,Z2784⟩⟩,⟨⟨Z599,(R (R Z4060 u12 12) u20 20),Z599,Z599⟩,⟨Z1440,(R Z4977 u12 12),Z1440,Z1440⟩,⟨Z2272,Z5935,Z2272,Z2272⟩,⟨Z2991,(R Z7542 u104 104),Z2991,Z2991⟩⟩⟩,⟨⟨⟨Z88,Z3359,Z88,Z88⟩,⟨Z934,Z4234,Z934,Z934⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5167 u103 103),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2491 49),(R (R Z6318 u80 80) u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u72 Z277 72),Z3569,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R Z1142 u88 88),Z4470,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1940,(R Z5403 u20 20),Z1940,Z1940⟩,⟨Z2661,Z6558,Z2661,Z2661⟩⟩,⟨⟨Z497,Z3733,Z497,Z497⟩,⟨Z1349,(R Z4909 u12 12),Z1349,Z1349⟩,⟨Z2176,Z5659,Z2176,Z2176⟩,⟨(R Z2836 u103 103),Z7275,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4091 u12 12) u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1472 29),(R Z5000 u12 12),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2309 45),Z6006,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3049 u124 124),Z7725,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3422,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z983,(R Z4280 u20 20),Z983,Z983⟩,⟨Z1730,Z5217,Z1730,Z1730⟩,⟨(R u113 Z2517 113),Z6378,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z315,Z3596,Z315,Z315⟩,⟨Z1167,Z4535,Z1167,Z1167⟩,⟨Z1975,Z5476,Z1975,Z1975⟩,⟨(R Z2731 u125 125),(R Z6614 u104 104),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z524,Z3795,Z524,Z524⟩,⟨Z1377,(R (R Z4929 u12 12) u103 103),Z1377,Z1377⟩,⟨Z2198,(R Z5725 u103 103),Z2198,Z2198⟩,⟨Z2859,(R (R Z7423 u80 80) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R Z720 u80 80),(R Z4116 u12 12),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1496 93),(R (R Z5031 u12 12) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2332 45),Z6078,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 (R u60 Z3070 60) 64),Z7825,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u45 (R u29 Z3124 29) 45),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z745,(R Z4128 u20 20),Z745,Z745⟩,⟨(R u29 Z1503 29),(R Z5038 u12 12),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2337 45),(R Z6110 u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z139,Z3455,Z139,Z139⟩,⟨Z1017,(R Z4294 u20 20),Z1017,Z1017⟩,⟨(R u100 Z1749 100),Z5242,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u49 Z2523 49),(R Z6402 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z323 u8 8),Z3620,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1187,Z4546,Z1187,Z1187⟩,⟨Z1984,Z5499,Z1984,Z1984⟩,⟨Z2747,Z6638,Z2747,Z2747⟩⟩,⟨⟨(R Z533 u12 12),Z3821,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1384,(R Z4935 u12 12),Z1384,Z1384⟩,⟨Z2211,Z5732,Z2211,Z2211⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7441 u80 80),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z802 u8 8) u12 12),Z4163,(R (R Z802 u8 8) u12 12),(R (R Z802 u8 8) u12 12)⟩,⟨(R u93 Z1536 93),Z5068,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2384 45),Z6190,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z181,Z3495,Z181,Z181⟩,⟨(R u29 Z1044 29),Z4354,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u100 Z1848 100),Z5305,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2555 113),(R Z6466 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3675,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1224 u8 8) u20 20),(R Z4631 u103 103),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u45 Z2090 45),(R Z5562 u103 103),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2773,(R Z6860 u104 104),Z2773,Z2773⟩⟩,⟨⟨Z556,Z3877,Z556,Z556⟩,⟨Z1408,(R Z4960 u12 12),Z1408,Z1408⟩,⟨Z2239,(R Z5823 u103 103),Z2239,Z2239⟩,⟨Z2956,(R Z7486 u80 80),Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3327,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z922,Z4210,Z922,Z922⟩,⟨(R u93 Z1593 93),Z5134,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2453,Z6270,Z2453,Z2453⟩⟩,⟨⟨Z247,Z3540,Z247,Z247⟩,⟨Z1114,Z4415,Z1114,Z1114⟩,⟨(R u45 Z1886 45),(R Z5369 u20 20),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2604 113),Z6521,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z480 u12 12),Z3712,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1322,Z4696,Z1322,Z1322⟩,⟨Z2157,(R Z5627 u103 103),Z2157,Z2157⟩,⟨Z2803,Z7125,Z2803,Z2803⟩⟩,⟨⟨Z611,(R Z4068 u12 12),Z611,Z611⟩,⟨Z1447,(R Z4984 u12 12),Z1447,Z1447⟩,⟨Z2281,Z5966,Z2281,Z2281⟩,⟨(R Z2996 u124 124),(R Z7575 u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3368,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z959 u20 20),Z4248,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z5183,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2506 113),(R Z6342 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u72 Z286 72),Z3577,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R Z1147 u88 88),Z4507,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1949,Z5426,Z1949,Z1949⟩,⟨(R u100 Z2673 100),Z6578,(R u100 Z2673 100),(R u100 Z2673 100)⟩⟩,⟨⟨Z502,Z3741,Z502,Z502⟩,⟨Z1355,(R Z4915 u12 12),Z1355,Z1355⟩,⟨Z2182,Z5689,Z2182,Z2182⟩,⟨Z2846,(R Z7312 u104 104),Z2846,Z2846⟩⟩,⟨⟨Z682,(R Z4098 u12 12),Z682,Z682⟩,⟨(R u29 Z1481 29),(R Z5007 u12 12),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2317 109),Z6030,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 (R u60 Z3058 60) 64),(R Z7741 u104 104),(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3201,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z767,Z4136,Z767,Z767⟩,⟨(R u29 Z1508 29),(R Z5045 u12 12),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2357 109),(R Z6123 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),Z3462,(R (R (R Z164 u8 8) u20 20) u36 36),(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨Z1024,(R Z4308 u20 20),Z1024,Z1024⟩,⟨Z1756,(R Z5260 u103 103),Z1756,Z1756⟩,⟨(R u49 Z2527 49),(R Z6418 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u72 Z331 72),Z3637,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1193,(R Z4592 u103 103),Z1193,Z1193⟩,⟨Z1999,Z5519,Z1999,Z1999⟩,⟨Z2752,Z6666,Z2752,Z2752⟩⟩,⟨⟨Z541,Z3835,Z541,Z541⟩,⟨Z1389,(R (R Z4943 u12 12) u20 20),Z1389,Z1389⟩,⟨Z2217,Z5738,Z2217,Z2217⟩,⟨Z2893,(R Z7451 u80 80),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 (R u60 Z3276 60) 64),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4171,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1555 29),(R Z5079 u20 20),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2397 45),Z6198,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u100 (R u72 Z185 72) 100),Z3501,(R u100 (R u72 Z185 72) 100),(R u100 (R u72 Z185 72) 100)⟩,⟨(R u93 Z1077 93),Z4364,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u100 Z1858 100),(R (R Z5332 u20 20) u103 103),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2575,(R Z6478 u88 88),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z440 65),Z3682,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1255 29),(R Z4643 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2121 109),Z5577,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2777,Z6952,Z2777,Z2777⟩⟩,⟨⟨Z561,(R Z4050 u12 12),Z561,Z561⟩,⟨Z1412,(R Z4967 u12 12),Z1412,Z1412⟩,⟨Z2243,Z5843,Z2243,Z2243⟩,⟨(R u60 Z2962 60),(R Z7509 u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3337,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z926,Z4220,Z926,Z926⟩,⟨(R u64 Z1616 64),Z5142,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R (R Z2482 u104 104) u128 128),(R (R Z6302 u80 80) u88 88),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩⟩,⟨⟨Z267,Z3546,Z267,Z267⟩,⟨Z1120,(R Z4439 u103 103),Z1120,Z1120⟩,⟨(R Z1920 u103 103),(R Z5385 u20 20),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2614 113),(R Z6539 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z486,Z3718,Z486,Z486⟩,⟨Z1332,Z4715,Z1332,Z1332⟩,⟨Z2161,Z5645,Z2161,Z2161⟩,⟨(R u127 Z2815 127),(R Z7199 u80 80),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4075 u12 12),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1456,(R Z4989 u12 12),Z1456,Z1456⟩,⟨(R u45 Z2297 45),(R Z5982 u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3009 60),(R Z7640 u88 88),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3382,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z968,(R Z4260 u20 20),Z968,Z968⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5194 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2510 113),Z6358,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z290,Z3585,Z290,Z290⟩,⟨Z1152,(R Z4523 u103 103),Z1152,Z1152⟩,⟨Z1967,Z5449,Z1967,Z1967⟩,⟨(R u49 Z2687 49),Z6587,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z506,Z3763,Z506,Z506⟩,⟨Z1359,(R (R Z4921 u12 12) u20 20),Z1359,Z1359⟩,⟨Z2186,Z5703,Z2186,Z2186⟩,⟨Z2850,(R Z7374 u104 104),Z2850,Z2850⟩⟩,⟨⟨Z694,(R Z4103 u12 12),Z694,Z694⟩,⟨(R u93 Z1486 93),(R Z5022 u12 12),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2322 109),Z6050,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 (R u60 Z3063 60) 64),(R Z7800 u104 104),(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3207 u125 125) u128 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z773 u80 80),Z4146,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1528 93),(R Z5057 u20 20),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2361 109),(R Z6138 u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u72 Z172 72),Z3467,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1031,Z4327,Z1031,Z1031⟩,⟨Z1783,Z5264,Z1783,Z1783⟩,⟨(R u49 Z2531 49),Z6434,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u72 Z380 72),Z3644,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R Z1197 u88 88),Z4604,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2033,Z5533,Z2033,Z2033⟩,⟨Z2762,Z6682,Z2762,Z2762⟩⟩,⟨⟨Z545,Z3858,Z545,Z545⟩,⟨Z1396,(R (R Z4947 u12 12) u20 20),Z1396,Z1396⟩,⟨Z2223,Z5745,Z2223,Z2223⟩,⟨(R u113 Z2928 113),(R (R Z7463 u80 80) u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u64 (R u60 Z3282 60) 64),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z883,Z4182,Z883,Z883⟩,⟨(R u29 Z1567 29),Z5091,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6218,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R u1 Z195 1),Z3528,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1095,Z4380,Z1095,Z1095⟩,⟨(R (R u100 Z1865 100) u104 104),(R Z5345 u20 20),(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R u49 Z2579 49),(R Z6483 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z455,Z3688,Z455,Z455⟩,⟨(R u93 Z1287 93),Z4659,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2138,Z5599,Z2138,Z2138⟩,⟨Z2781,(R Z6984 u104 104),Z2781,Z2781⟩⟩,⟨⟨Z593,(R Z4055 u12 12),Z593,Z593⟩,⟨(R u60 Z1420 60),(R Z4972 u12 12),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R (R Z2264 u12 12) u36 36),Z5864,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z2982,(R Z7539 u104 104),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3353,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z931,Z4227,Z931,Z931⟩,⟨(R u64 Z1625 64),(R Z5157 u103 103),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u128 128),(R Z6313 u80 80),(R (R (R Z2486 u80 80) u104 104) u128 128),(R (R (R Z2486 u80 80) u104 104) u128 128)⟩⟩,⟨⟨(R Z273 u8 8),Z3564,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1138,Z4455,Z1138,Z1138⟩,⟨Z1935,(R (R Z5392 u20 20) u103 103),Z1935,Z1935⟩,⟨Z2628,Z6547,Z2628,Z2628⟩⟩,⟨⟨Z492,Z3724,Z492,Z492⟩,⟨Z1344,(R Z4906 u12 12),Z1344,Z1344⟩,⟨Z2171,Z5656,Z2171,Z2171⟩,⟨(R u127 Z2822 127),(R Z7265 u104 104),(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4080 u12 12),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1464 u124 124),(R Z4995 u12 12),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2304 45),Z5994,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u127 Z3042 127),(R (R Z7664 u88 88) u104 104),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3410,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z979,(R Z4270 u20 20),Z979,Z979⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5204 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2514 113),(R Z6370 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z298,Z3593,Z298,Z298⟩,⟨Z1158,Z4530,Z1158,Z1158⟩,⟨(R Z1972 u104 104),Z5459,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2714 113),(R Z6603 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z510,Z3774,Z510,Z510⟩,⟨Z1368,(R Z4925 u12 12),Z1368,Z1368⟩,⟨Z2191,Z5720,Z2191,Z2191⟩,⟨Z2856,(R Z7408 u80 80),Z2856,Z2856⟩⟩,⟨⟨Z715,(R Z4108 u12 12),Z715,Z715⟩,⟨(R u93 Z1491 93),(R Z5027 u12 12),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2329,Z6066,Z2329,Z2329⟩,⟨(R u60 Z3067 60),(R Z7809 u104 104),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3255 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z787,Z4156,Z787,Z787⟩,⟨(R u93 Z1532 93),Z5061,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2365 109),(R Z6174 u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u100 Z176 100),Z3473,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R Z1038 u88 88),(R Z4338 u103 103),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u100 Z1800 100),Z5292,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2551 113),(R Z6454 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),Z3651,(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104)⟩,⟨Z1205,Z4615,Z1205,Z1205⟩,⟨(R (R Z2055 u8 8) u36 36),Z5538,(R (R Z2055 u8 8) u36 36),(R (R Z2055 u8 8) u36 36)⟩,⟨Z2769,Z6694,Z2769,Z2769⟩⟩,⟨⟨Z550,Z3873,Z550,Z550⟩,⟨Z1403,(R Z4955 u12 12),Z1403,Z1403⟩,⟨Z2235,Z5802,Z2235,Z2235⟩,⟨Z2946,(R Z7477 u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3318,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z906 u20 20),(R Z4192 u20 20),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5116,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u64 Z2445 64),Z6255,(R u64 Z2445 64),(R u64 Z2445 64)⟩⟩,⟨⟨(R u65 Z227 65),Z3534,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1107,Z4395,Z1107,Z1107⟩,⟨(R (R u100 Z1869 100) u104 104),(R Z5358 u20 20),(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R u49 Z2590 49),Z6506,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z469,Z3692,Z469,Z469⟩,⟨Z1304,Z4686,Z1304,Z1304⟩,⟨Z2151,Z5603,Z2151,Z2151⟩,⟨Z2785,Z7028,Z2785,Z2785⟩⟩,⟨⟨Z601,(R Z4062 u12 12),Z601,Z601⟩,⟨Z1441,(R Z4979 u12 12),Z1441,Z1441⟩,⟨(R u100 Z2273 100),Z5939,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z2992,(R Z7543 u104 104),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3361,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z936,Z4235,Z936,Z936⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5168 u103 103),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2493 49),(R Z6323 u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z281,Z3570,Z281,Z281⟩,⟨(R Z1143 u88 88),Z4471,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1943,(R Z5408 u20 20),Z1943,Z1943⟩,⟨(R u100 Z2664 100),Z6562,(R u100 Z2664 100),(R u100 Z2664 100)⟩⟩,⟨⟨Z498,Z3735,Z498,Z498⟩,⟨Z1351,(R Z4910 u12 12),Z1351,Z1351⟩,⟨Z2177,Z5661,Z2177,Z2177⟩,⟨Z2840,Z7285,Z2840,Z2840⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4092 u12 12) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1473 29),(R Z5003 u12 12),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2312 45),Z6010,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 (R u60 Z3053 60) 64),Z7727,(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3427,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z984,(R (R Z4282 u20 20) u103 103),Z984,Z984⟩,⟨(R Z1733 u36 36),Z5224,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2518 113),Z6382,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z316,Z3613,Z316,Z316⟩,⟨Z1169,Z4536,Z1169,Z1169⟩,⟨(R Z1976 u104 104),Z5479,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2734,(R Z6617 u104 104),Z2734,Z2734⟩⟩,⟨⟨Z525,Z3799,Z525,Z525⟩,⟨Z1380,(R Z4930 u12 12),Z1380,Z1380⟩,⟨Z2199,(R Z5726 u103 103),Z2199,Z2199⟩,⟨(R u64 Z2860 64),(R (R Z7429 u80 80) u88 88),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R Z721 u80 80),Z4122,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5032 u12 12) u103 103),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2333 45),Z6082,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 (R u60 Z3071 60) 64),Z7835,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u45 (R u29 Z3125 29) 45),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z747,Z4130,Z747,Z747⟩,⟨(R u29 Z1505 29),(R Z5040 u12 12),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2338 45),Z6114,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z141,Z3456,Z141,Z141⟩,⟨Z1018,(R Z4295 u20 20),Z1018,Z1018⟩,⟨(R u100 Z1751 100),Z5247,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2524 49),(R Z6403 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z325 u8 8),Z3632,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1190,Z4547,Z1190,Z1190⟩,⟨Z1987,Z5501,Z1987,Z1987⟩,⟨Z2748,Z6654,Z2748,Z2748⟩⟩,⟨⟨(R Z534 u12 12),Z3823,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1385,(R (R Z4937 u12 12) u20 20),Z1385,Z1385⟩,⟨Z2212,Z5733,Z2212,Z2212⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),(R Z7442 u80 80),(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z803 u8 8) u12 12),Z4167,(R (R Z803 u8 8) u12 12),(R (R Z803 u8 8) u12 12)⟩,⟨Z1552,Z5069,Z1552,Z1552⟩,⟨(R u45 Z2386 45),Z6191,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u100 Z182 100),Z3496,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u29 Z1056 29),Z4356,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u100 Z1852 100),Z5308,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2556 113),(R Z6470 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3677,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1226 u8 8) u20 20),(R Z4635 u103 103),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R u109 Z2110 109),Z5567,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2774,Z6876,Z2774,Z2774⟩⟩,⟨⟨Z557,Z3878,Z557,Z557⟩,⟨Z1409,(R Z4961 u12 12),Z1409,Z1409⟩,⟨Z2240,(R Z5828 u103 103),Z2240,Z2240⟩,⟨(R u60 Z2958 60),(R Z7493 u104 104),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3328,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z923,Z4211,Z923,Z923⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5139,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u64 Z2454 64),Z6274,(R u64 Z2454 64),(R u64 Z2454 64)⟩⟩,⟨⟨Z255,Z3542,Z255,Z255⟩,⟨Z1116,Z4426,Z1116,Z1116⟩,⟨(R u109 Z1905 109),(R Z5371 u20 20),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2605 113),Z6534,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z481 u12 12),Z3713,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1327,Z4702,Z1327,Z1327⟩,⟨Z2158,Z5633,Z2158,Z2158⟩,⟨Z2806,(R Z7149 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R Z612 u80 80),(R Z4070 u12 12),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1450,(R Z4985 u12 12),Z1450,Z1450⟩,⟨(R u100 Z2283 100),(R Z5970 u80 80),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R Z2998 u124 124),Z7585,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3370,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z960 u20 20),(R Z4254 u20 20),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5185,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2507 113),(R Z6343 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u72 Z287 72),Z3578,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1148,Z4519,Z1148,Z1148⟩,⟨Z1956,Z5432,Z1956,Z1956⟩,⟨(R Z2676 u124 124),Z6579,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z503,Z3756,Z503,Z503⟩,⟨Z1356,(R Z4916 u12 12),Z1356,Z1356⟩,⟨Z2183,Z5693,Z2183,Z2183⟩,⟨Z2847,(R Z7332 u88 88),Z2847,Z2847⟩⟩,⟨⟨Z684,(R Z4099 u12 12),Z684,Z684⟩,⟨(R u29 Z1483 29),(R Z5008 u12 12),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2318 109),Z6034,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u64 (R u60 Z3059 60) 64),Z7761,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3202,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z768,Z4138,Z768,Z768⟩,⟨(R u29 Z1509 29),(R Z5047 u12 12),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2358 109),Z6130,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3463,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1025,Z4314,Z1025,Z1025⟩,⟨Z1763,Z5261,Z1763,Z1763⟩,⟨(R u49 Z2528 49),Z6422,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u72 Z332 72),Z3639,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1194,Z4595,Z1194,Z1194⟩,⟨Z2001,Z5521,Z2001,Z2001⟩,⟨Z2753,Z6674,Z2753,Z2753⟩⟩,⟨⟨Z542,Z3837,Z542,Z542⟩,⟨Z1391,(R (R (R Z4944 u12 12) u20 20) u103 103),Z1391,Z1391⟩,⟨Z2218,Z5739,Z2218,Z2218⟩,⟨Z2916,(R Z7454 u80 80),Z2916,Z2916⟩⟩⟩,⟨⟨⟨Z35,(R u64 (R u60 Z3277 60) 64),Z35,Z35⟩,⟨(R u113 (R u65 Z872 65) 113),Z4172,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1556 29),(R Z5083 u20 20),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2409 109),(R Z6202 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u100 (R u72 Z186 72) 100),Z3505,(R u100 (R u72 Z186 72) 100),(R u100 (R u72 Z186 72) 100)⟩,⟨(R u93 Z1082 93),Z4374,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u100 Z1859 100),(R Z5335 u20 20),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u49 Z2576 49),(R Z6479 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3683,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1267 29),(R Z4644 u103 103),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2122 109),Z5579,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2778,Z6956,Z2778,Z2778⟩⟩,⟨⟨Z562,(R Z4051 u12 12),Z562,Z562⟩,⟨Z1413,(R Z4968 u12 12),Z1413,Z1413⟩,⟨(R u60 Z2245 60),Z5845,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z2965,(R Z7514 u104 104),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3339,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z927,(R Z4222 u103 103),Z927,Z927⟩,⟨Z1620,Z5143,Z1620,Z1620⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6307 u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨(R Z268 u8 8),Z3547,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1127,Z4442,Z1127,Z1127⟩,⟨Z1924,(R Z5386 u20 20),Z1924,Z1924⟩,⟨(R u113 Z2615 113),Z6542,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z488,Z3719,Z488,Z488⟩,⟨Z1335,Z4716,Z1335,Z1335⟩,⟨Z2162,Z5648,Z2162,Z2162⟩,⟨Z2817,(R Z7200 u80 80),Z2817,Z2817⟩⟩,⟨⟨(R Z617 u80 80),(R Z4077 u12 12),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1461 u124 124),(R Z4991 u12 12),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2298 45),(R Z5983 u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3019,(R (R Z7661 u88 88) u104 104),Z3019,Z3019⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3385,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z969,(R Z4261 u20 20),Z969,Z969⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5197 u20 20),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2511 113),Z6362,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z291,Z3586,Z291,Z291⟩,⟨Z1153,(R Z4524 u103 103),Z1153,Z1153⟩,⟨Z1968,(R Z5456 u103 103),Z1968,Z1968⟩,⟨(R u49 Z2688 49),Z6590,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z507,Z3765,Z507,Z507⟩,⟨Z1360,(R Z4922 u12 12),Z1360,Z1360⟩,⟨Z2187,(R Z5717 u103 103),Z2187,Z2187⟩,⟨Z2853,Z7390,Z2853,Z2853⟩⟩,⟨⟨Z695,(R Z4104 u12 12),Z695,Z695⟩,⟨(R u93 Z1487 93),(R Z5023 u12 12),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2324 109),(R Z6054 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 (R u60 Z3064 60) 64),(R Z7803 u104 104),(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3208 u125 125) u128 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z774 u80 80),Z4147,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1529 93),Z5058,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2362 109),Z6146,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u72 Z173 72),Z3470,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1035,Z4328,Z1035,Z1035⟩,⟨(R Z1787 u36 36),Z5266,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2532 49),Z6438,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z3645,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R Z1198 u88 88),Z4607,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2038,Z5535,Z2038,Z2038⟩,⟨Z2763,Z6683,Z2763,Z2763⟩⟩,⟨⟨Z546,Z3861,Z546,Z546⟩,⟨Z1400,(R (R Z4948 u12 12) u20 20),Z1400,Z1400⟩,⟨Z2224,Z5748,Z2224,Z2224⟩,⟨(R u113 Z2933 113),(R (R Z7465 u80 80) u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u64 (R u60 Z3283 60) 64),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z900,Z4183,Z900,Z900⟩,⟨(R u93 Z1580 93),Z5097,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2421 109),Z6238,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z218,Z3530,Z218,Z218⟩,⟨Z1096,Z4386,Z1096,Z1096⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z5347 u20 20),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u49 Z2587 49),(R Z6486 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z459,Z3689,Z459,Z459⟩,⟨(R u93 Z1292 93),Z4666,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2145,(R Z5600 u103 103),Z2145,Z2145⟩,⟨Z2782,(R Z7011 u104 104),Z2782,Z2782⟩⟩,⟨⟨Z594,(R Z4056 u12 12),Z594,Z594⟩,⟨(R u60 Z1426 60),(R Z4974 u12 12),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2269,Z5899,Z2269,Z2269⟩,⟨Z2989,(R Z7540 u104 104),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3355,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z932,Z4231,Z932,Z932⟩,⟨(R u64 Z1626 64),Z5160,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u128 128),(R Z6314 u80 80),(R (R (R Z2487 u80 80) u104 104) u128 128),(R (R (R Z2487 u80 80) u104 104) u128 128)⟩⟩,⟨⟨(R u72 Z275 72),Z3566,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1139,Z4462,Z1139,Z1139⟩,⟨Z1936,(R (R Z5395 u20 20) u103 103),Z1936,Z1936⟩,⟨(R (R Z2651 u20 20) u36 36),Z6550,(R (R Z2651 u20 20) u36 36),(R (R Z2651 u20 20) u36 36)⟩⟩,⟨⟨Z495,Z3725,Z495,Z495⟩,⟨Z1347,(R Z4907 u12 12),Z1347,Z1347⟩,⟨Z2174,Z5657,Z2174,Z2174⟩,⟨(R u127 Z2828 127),(R Z7267 u104 104),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4087 u12 12),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R Z1465 u124 124),(R Z4997 u12 12),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2306 45),(R Z5998 u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u127 Z3043 127),(R Z7668 u88 88),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3413,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z980,(R Z4272 u20 20),Z980,Z980⟩,⟨Z1712,(R Z5206 u20 20),Z1712,Z1712⟩,⟨(R u113 Z2515 113),(R Z6371 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z300,Z3594,Z300,Z300⟩,⟨Z1160,Z4531,Z1160,Z1160⟩,⟨(R Z1973 u104 104),Z5460,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2719 113),(R Z6606 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z511,Z3793,Z511,Z511⟩,⟨Z1369,(R Z4926 u12 12),Z1369,Z1369⟩,⟨Z2194,Z5721,Z2194,Z2194⟩,⟨(R u64 Z2857 64),(R Z7409 u80 80),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4114 u12 12),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1493 93),(R (R Z5029 u12 12) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2330 45),(R Z6070 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u60 Z3068 60),(R Z7810 u104 104),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u127 Z3257 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z793,(R Z4158 u103 103),Z793,Z793⟩,⟨(R u93 Z1533 93),Z5062,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2381,Z6178,Z2381,Z2381⟩⟩,⟨⟨(R u72 Z178 72),Z3488,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R Z1040 u88 88),Z4343,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1817 u103 103),Z5293,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2552 113),(R Z6455 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),Z3671,(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104)⟩,⟨Z1210,Z4616,Z1210,Z1210⟩,⟨(R (R Z2056 u8 8) u36 36),Z5540,(R (R Z2056 u8 8) u36 36),(R (R Z2056 u8 8) u36 36)⟩,⟨Z2770,(R Z6791 u80 80),Z2770,Z2770⟩⟩,⟨⟨Z551,Z3874,Z551,Z551⟩,⟨Z1404,(R Z4957 u12 12),Z1404,Z1404⟩,⟨Z2236,Z5807,Z2236,Z2236⟩,⟨(R u60 Z2949 60),(R Z7480 u80 80),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3319,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z907 u20 20),Z4195,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1590 93),Z5122,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2450,Z6258,Z2450,Z2450⟩⟩,⟨⟨(R u65 Z232 65),Z3536,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1108,Z4401,Z1108,Z1108⟩,⟨(R (R u100 Z1870 100) u104 104),(R Z5364 u20 20),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨(R u49 Z2591 49),Z6510,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z476,Z3707,Z476,Z476⟩,⟨Z1307,Z4687,Z1307,Z1307⟩,⟨Z2154,Z5604,Z2154,Z2154⟩,⟨Z2786,Z7029,Z2786,Z2786⟩⟩,⟨⟨Z605,(R Z4064 u12 12),Z605,Z605⟩,⟨Z1442,(R Z4980 u12 12),Z1442,Z1442⟩,⟨Z2275,Z5954,Z2275,Z2275⟩,⟨(R Z2993 u124 124),(R Z7544 u104 104),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3363,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z953,Z4236,Z953,Z953⟩,⟨(R (R Z1655 u80 80) u128 128),Z5173,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u49 Z2494 49),(R Z6330 u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z282,Z3572,Z282,Z282⟩,⟨(R Z1144 u88 88),Z4487,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1945,(R Z5410 u20 20),Z1945,Z1945⟩,⟨(R u100 Z2666 100),(R Z6570 u104 104),(R u100 Z2666 100),(R u100 Z2666 100)⟩⟩,⟨⟨Z499,Z3737,Z499,Z499⟩,⟨Z1352,(R Z4912 u12 12),Z1352,Z1352⟩,⟨Z2178,Z5675,Z2178,Z2178⟩,⟨Z2841,(R Z7298 u80 80),Z2841,Z2841⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4094 u12 12),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1477 29),(R (R Z5004 u12 12) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2313 109),Z6014,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u60 Z3054 60),Z7734,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3451,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z985,(R (R Z4284 u20 20) u103 103),Z985,Z985⟩,⟨(R Z1734 u36 36),Z5230,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2519 113),Z6386,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z319,Z3614,Z319,Z319⟩,⟨Z1172,Z4538,Z1172,Z1172⟩,⟨Z1978,(R Z5483 u103 103),Z1978,Z1978⟩,⟨Z2743,(R Z6619 u104 104),Z2743,Z2743⟩⟩,⟨⟨Z528,Z3800,Z528,Z528⟩,⟨Z1381,(R Z4931 u12 12),Z1381,Z1381⟩,⟨Z2204,(R Z5727 u103 103),Z2204,Z2204⟩,⟨Z2867,(R (R Z7431 u80 80) u88 88),Z2867,Z2867⟩⟩,⟨⟨Z722,Z4123,Z722,Z722⟩,⟨Z1500,(R (R Z5034 u12 12) u103 103),Z1500,Z1500⟩,⟨(R u45 Z2334 45),Z6086,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u60 Z3072 60),Z7844,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35805 ok35805)
