import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1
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
private def s37880 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16577798361) (lf 972859991474765846) (lf 57349)) (node (lf 10478164998020038557708) (lf 123156241842192) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1564851) (lf 954868679756480528) (lf 1564851) (lf 1564851)) (node (lf 135804116164807) (lf 7896161332227578953792) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 7305658333200028598407) (lf 3277079) (lf 135255500439656) (lf 7305658333200028598407)) (node (lf 57727112224777) (lf 819747502097350696) (lf 57727112224777) (lf 57727112224777)) (node (lf 117111747322053) (lf 7822284261949826400280) (lf 117111747322053) (lf 117111747322053)) (node (lf 6510321693) (lf 91268592222216) (lf 6510321693) (lf 6510321693))) (node (node (lf 1171471) (lf 3547567) (lf 936856483223175236) (lf 1171471)) (node (lf 11745452199) (lf 963869287243235380) (lf 11745452199) (lf 11745452199)) (node (lf 7969930299079227113608) (lf 8265105201110486532124) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7852564517) (lf 7969633027961332547596) (lf 7852564517) (lf 7852564517))) (node (node (lf 117110136283269) (lf 3285391) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339772796951) (lf 756688302966505488) (lf 31339772796951) (lf 31339772796951)) (node (lf 14027432137) (lf 8265105209906579554348) (lf 14027432137) (lf 14027432137)) (node (lf 1957999) (lf 7305739393590442262542) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1204363) (lf 1711438234393477180) (lf 108862791794726) (lf 1204363)) (node (lf 352291) (lf 900809545872900120) (lf 352291) (lf 352291)) (node (lf 499757) (lf 6641530511643681980440) (lf 499757) (lf 499757)) (node (lf 48934106505241) (lf 10403086356) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 79791760605869320014209030) (lf 3178789) (lf 747687706687225892) (lf 79791760605869320014209030)) (node (lf 101716168319113) (lf 878297596391964716) (lf 101716168319113) (lf 101716168319113)) (node (lf 1035945575462789314) (lf 7379454319987958022172) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1843297) (lf 8560027915313891016712) (lf 1843297) (lf 1843297))) (node (node (lf 95667109314694) (lf 3490125) (lf 8707908146763358076998) (lf 95667109314694)) (node (lf 1581229) (lf 1008913531129298998) (lf 1581229) (lf 1581229)) (node (lf 44535388872717) (lf 7084369471799921393704) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986798663) (lf 9396289548) (lf 7986798663) (lf 7986798663))) (node (node (lf 118207768879251) (lf 3375485) (lf 118207768879251) (lf 118207768879251)) (node (lf 135802102669479) (lf 864776894657298448) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327135158293) (lf 7896071250339426730030) (lf 64327135158293) (lf 64327135158293)) (node (lf 1958097) (lf 101165002326036) (lf 1958097) (lf 1958097)))) (node (node (node (lf 4630814725) (lf 3285391) (lf 12349079608) (lf 4630814725)) (node (lf 125905692565637) (lf 774708756574732316) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953575607) (lf 8264898033328603856920) (lf 12953575607) (lf 12953575607)) (node (lf 14564384969) (lf 8559919828922833928200) (lf 14564384969) (lf 14564384969))) (node (node (lf 13624254603) (lf 3506477) (lf 8707691956389057855526) (lf 13624254603)) (node (lf 1417261) (lf 1008900885470511148) (lf 1417261) (lf 1417261)) (node (lf 48933703852101) (lf 7084333436405832597532) (lf 48933703852101) (lf 48933703852101)) (node (lf 827459) (lf 7674728314962298044424) (lf 827459) (lf 827459))) (node (node (lf 12013707411) (lf 3178841) (lf 1098997064925085784) (lf 12013707411)) (node (lf 1482805) (lf 1008911880586788928) (lf 1482805) (lf 1482805)) (node (lf 130305886822541) (lf 8265105207707556298792) (lf 130305886822541) (lf 130305886822541)) (node (lf 13282128667113555558440) (lf 8707836057283482812428) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 48932092846103) (lf 107212852920336) (lf 48932092846103) (lf 48932092846103)) (node (lf 35737953542169) (lf 783720896249823248) (lf 35737953542169) (lf 35737953542169)) (node (lf 121510599237781) (lf 7527136372163099492404) (lf 121510599237781) (lf 121510599237781)) (node (lf 7852679221) (lf 8560181044298291658772) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 1543626759) (lf 3178765) (lf 13288603718) (lf 1543626759)) (node (lf 100617059360903) (lf 918841536836894748) (lf 100617059360903) (lf 100617059360903)) (node (lf 565315) (lf 7895990173451506008088) (lf 565315) (lf 565315)) (node (lf 680011) (lf 7231790284410349322248) (lf 680011) (lf 680011))) (node (node (lf 42334217674757) (lf 3178809) (lf 7674728341350577111096) (lf 42334217674757)) (node (lf 11611185293) (lf 963865983540813870) (lf 11611185293) (lf 11611185293)) (node (lf 128107132035271) (lf 7822239228152575868956) (lf 128107132035271) (lf 128107132035271)) (node (lf 1892515) (lf 8781587002582412951560) (lf 1892515) (lf 1892515))) (node (node (lf 83418980840614172431630340) (lf 3539297) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 99517816152213) (lf 954875284275494988) (lf 99517816152213) (lf 99517816152213)) (node (lf 1504246260973486094) (lf 7822239236948668891180) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 16040943819) (lf 108861181181966) (lf 16040943819) (lf 16040943819))) (node (node (lf 119307280490633) (lf 105564055535632) (lf 119307280490633) (lf 119307280490633)) (node (lf 12416622745) (lf 1008901980485435408) (lf 12416622745) (lf 12416622745)) (node (lf 48934106587159) (lf 8265006136212335362102) (lf 48934106587159) (lf 48934106587159)) (node (lf 1684411689229664342) (lf 130851950936086) (lf 1684411689229664342) (lf 1684411689229664342))))) (node (node (node (node (lf 548875) (lf 16443580601) (lf 107763145932836) (lf 548875)) (node (lf 990895282651873428) (lf 702645109250031640) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1466523) (lf 954873077803057168) (lf 1466523) (lf 1466523)) (node (lf 9076798002144061571270) (lf 7896125307828606435400) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 40133315338247) (lf 3375389) (lf 135255768875116) (lf 40133315338247)) (node (lf 101716168335525) (lf 900812295390167080) (lf 101716168335525) (lf 101716168335525)) (node (lf 8412670172896167502018) (lf 7896107267041817853976) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 761933) (lf 114358336749576) (lf 761933) (lf 761933))) (node (node (lf 3154255887) (lf 3293509) (lf 972885280242204740) (lf 3154255887)) (node (lf 16040452263) (lf 1008913530995081268) (lf 16040452263) (lf 16040452263)) (node (lf 8560262142083443753096) (lf 7527046293573482151976) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906676933) (lf 90169349013516) (lf 15906676933) (lf 15906676933))) (node (node (lf 7822230218758660702340) (lf 3178869) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 65424767508503) (lf 819738698689216528) (lf 65424767508503) (lf 65424767508503)) (node (lf 1728595) (lf 7527082325669036064814) (lf 1728595) (lf 1728595)) (node (lf 1958123) (lf 8560181040999756775438) (lf 1958123) (lf 1958123)))) (node (node (node (lf 1597587) (lf 16510730462) (lf 129753513033766) (lf 1597587)) (node (lf 1400995) (lf 918841536568459288) (lf 1400995) (lf 1400995)) (node (lf 12953559197) (lf 7526974227183351070744) (lf 12953559197) (lf 12953559197)) (node (lf 53332287234073) (lf 13154607172) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 110512261243017) (lf 3309861) (lf 8707745998485074772004) (lf 110512261243017)) (node (lf 15637881001) (lf 819749701120606252) (lf 15637881001) (lf 15637881001)) (node (lf 1035945575395639430) (lf 8264898035527627112476) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1585337444088905816) (lf 6789149491433807593480) (lf 1585337444088905816) (lf 1585337444088905816))) (node (node (lf 44531361882121) (lf 3457359) (lf 1098987169320435782) (lf 44531361882121)) (node (lf 3691421747) (lf 918839888039215168) (lf 3691421747) (lf 3691421747)) (node (lf 100344827885064449117683724) (lf 7379562412976084877352) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16577798375) (lf 6789149493632830849036) (lf 16577798375) (lf 16577798375))) (node (node (lf 819738705199775878) (lf 3473789) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9076653869361651925142) (lf 963856087935844368) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327135043605) (lf 7896107279136445759534) (lf 64327135043605) (lf 64327135043605)) (node (lf 1908945) (lf 118757188632596) (lf 1908945) (lf 1908945)))) (node (node (node (lf 13221568645) (lf 3350935) (lf 127556503011396) (lf 13221568645)) (node (lf 8412526037914533249156) (lf 878297595318222876) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1564855) (lf 7084324427007554584600) (lf 1564855) (lf 1564855)) (node (lf 15101272277) (lf 78074452492296) (lf 15101272277) (lf 15101272277))) (node (node (lf 1155085) (lf 3506479) (lf 891803994274971686) (lf 1155085)) (node (lf 59927477723173) (lf 819750800632234030) (lf 59927477723173) (lf 59927477723173)) (node (lf 48933166948361) (lf 7895990175650529263644) (lf 48933166948361) (lf 48933166948361)) (node (lf 942187) (lf 9002893888271801679880) (lf 942187) (lf 942187))) (node (node (lf 1220629) (lf 3359067) (lf 1220629) (lf 1220629)) (node (lf 33538930286629) (lf 918844280247222339) (lf 33538930286629) (lf 33538930286629)) (node (lf 8707854109071898132620) (lf 7527055302971760164908) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15638257865) (lf 81373390077966) (lf 15638257865) (lf 15638257865))) (node (node (lf 48932092846089) (lf 94562496643088) (lf 48932092846089) (lf 48932092846089)) (node (lf 11511025036863824265240) (lf 900814488306286608) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 134705007206597) (lf 7527172400960118521908) (lf 134705007206597) (lf 134705007206597)) (node (lf 7852433461) (lf 8707836061681529323540) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 4764917767) (lf 3293453) (lf 130855843250256) (lf 4764917767)) (node (lf 8486285992611741450374) (lf 963859940924637212) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1614019) (lf 7379508360984463310872) (lf 1614019) (lf 1614019)) (node (lf 1810635) (lf 8559955857719852957704) (lf 1810635) (lf 1810635))) (node (node (lf 95118293049483) (lf 3391803) (lf 936849886153408568) (lf 95118293049483)) (node (lf 130303739076749) (lf 1008913530592428078) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595147913) (lf 7527136358968959959068) (lf 128106595147913) (lf 128106595147913)) (node (lf 1990819) (lf 8707836055084459556872) (lf 1990819) (lf 1990819))) (node (node (lf 99516339626131) (lf 3342691) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702591025317) (lf 1008918477656555596) (lf 134702591025317) (lf 134702591025317)) (node (lf 1712209) (lf 7527136367765052981292) (lf 1712209) (lf 1712209)) (node (lf 7315742797) (lf 129751902421006) (lf 7315742797) (lf 7315742797))) (node (node (lf 972861642219094152) (lf 109962102112272) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 7084382990303170461848) (lf 918833285130780688) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 65426781003847) (lf 7822338321638029361206) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577880247) (lf 7305739397988488773654) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 1138821) (lf 135256306679992) (lf 127554355527716) (lf 1138821)) (node (lf 157234323701774) (lf 878297595049787416) (lf 157234323701774) (lf 157234323701774)) (node (lf 4362575925) (lf 963882476215304208) (lf 4362575925) (lf 4362575925)) (node (lf 9076798002144061472918) (lf 7896161338824648720460) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 22541666230281) (lf 3490077) (lf 15972958318) (lf 22541666230281)) (node (lf 11342766217) (lf 954855490918711336) (lf 11342766217) (lf 11342766217)) (node (lf 8412670172895966150788) (lf 8265060162915189489688) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15101305037) (lf 130851011411976) (lf 15101305037) (lf 15101305037))) (node (node (lf 3154239495) (lf 3260743) (lf 8560226107782356140102) (lf 3154239495)) (node (lf 8781505959233624260750) (lf 900819985864613942) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 876619) (lf 7084333443002902364200) (lf 876619) (lf 876619)) (node (lf 15369543845) (lf 108861046964236) (lf 15369543845) (lf 15369543845))) (node (node (lf 1677910035) (lf 3309941) (lf 1677910035) (lf 1677910035)) (node (lf 93696104730989123407855654) (lf 954846689523597328) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430150867) (lf 7379517380278345973806) (lf 14430150867) (lf 14430150867)) (node (lf 1958063) (lf 8560262105793049591822) (lf 1958063) (lf 1958063)))) (node (node (node (lf 1409359877) (lf 135255903944894) (lf 11141120038) (lf 1409359877)) (node (lf 55528894341157) (lf 963853888912908312) (lf 55528894341157) (lf 55528894341157)) (node (lf 864795044384964764) (lf 6420223625954293252120) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 12691792317210304249880) (lf 16510050422) (lf 12691792317210304249880) (lf 12691792317210304249880))) (node (node (lf 7379454317793297612932) (lf 3260711) (lf 8560262117887677497380) (lf 7379454317793297612932)) (node (lf 3154485291) (lf 878307491996762156) (lf 3154485291) (lf 3154485291)) (node (lf 57729259987013) (lf 7084324429206577840156) (lf 57729259987013) (lf 57729259987013)) (node (lf 123709890961617) (lf 8707610875103090622472) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1225023080250851340) (lf 3375445) (lf 8707908152260916215888) (lf 1225023080250851340)) (node (lf 7717969971) (lf 954868685058244672) (lf 7717969971) (lf 7717969971)) (node (lf 114912724082885) (lf 8265006128515753967656) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040911015) (lf 7305793435686459179020) (lf 16040911015) (lf 16040911015))) (node (node (lf 963870386017198214) (lf 3277185) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1515577) (lf 810740295393411088) (lf 1515577) (lf 1515577)) (node (lf 102762974708232082422267924) (lf 8265060175009817395246) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 13651122103080490516530) (lf 135249863294996) (lf 13651122103080490516530) (lf 13651122103080490516530)))) (node (node (node (lf 11074183301) (lf 3547567) (lf 13154385988) (lf 11074183301)) (node (lf 25841275035655) (lf 819740898585133084) (lf 25841275035655) (lf 25841275035655)) (node (lf 11806492703664705601592) (lf 7895981166252251250712) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 14564368537) (lf 8559928836122088685576) (lf 14564368537) (lf 14564368537))) (node (node (lf 24740957888523) (lf 3375413) (lf 936839990548758566) (lf 24740957888523)) (node (lf 11068532857727317475340) (lf 878307492130979886) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 57729796874249) (lf 7379508363183486566428) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892581) (lf 7969885227341442498568) (lf 1892581) (lf 1892581))) (node (node (lf 29139004497941) (lf 3490139) (lf 29139004497941) (lf 29139004497941)) (node (lf 64325524299813) (lf 954873085252239432) (lf 64325524299813) (lf 64325524299813)) (node (lf 7449747531) (lf 7084360466799689891884) (lf 7449747531) (lf 7449747531)) (node (lf 1908937) (lf 6051207674188580175886) (lf 1908937) (lf 1908937))) (node (node (lf 10330573028832560971784) (lf 107214061027344) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12416639157) (lf 1008900880973791248) (lf 12416639157) (lf 12416639157)) (node (lf 8117540287063797563540) (lf 7896125296833490157620) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443662517) (lf 91269531746326) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 11208302727) (lf 3490065) (lf 127557845188696) (lf 11208302727)) (node (lf 31338833174565) (lf 1008895937198424092) (lf 31338833174565) (lf 31338833174565)) (node (lf 1613893) (lf 7084369463003828371480) (lf 1613893) (lf 1613893)) (node (lf 1826971) (lf 82472499068936) (lf 1826971) (lf 1826971))) (node (node (lf 112711552835717) (lf 3522875) (lf 8560181070686570725444) (lf 112711552835717)) (node (lf 61026049810471) (lf 878307492533633076) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107668906181) (lf 7527172387765978988572) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315726437) (lf 9003074032256896827400) (lf 7315726437) (lf 7315726437))) (node (node (lf 99516339658901) (lf 3309929) (lf 99516339658901) (lf 99516339658901)) (node (lf 6936804533563976614036) (lf 963886881576763476) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510223433) (lf 7527172396562072010796) (lf 6510223433) (lf 6510223433)) (node (lf 13429720636300764741676) (lf 9530507278) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 972878684850651272) (lf 112161125400592) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 516147) (lf 864791188308672528) (lf 516147) (lf 516147)) (node (lf 12618104419557713788950) (lf 8265105215404137693238) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16577781943) (lf 8560172038198548529174) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 1138823) (lf 134155989614776) (lf 135250937036836) (lf 1138823)) (node (lf 157234323701774) (lf 878301993096364056) (lf 157234323701774) (lf 157234323701774)) (node (lf 4094074925) (lf 1008923970718318608) (lf 4094074925) (lf 4094074925)) (node (lf 48934106603593) (lf 10402988040) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 79790579942186610048679940) (lf 3440927) (lf 6789149506826970382372) (lf 79790579942186610048679940)) (node (lf 128104447402121) (lf 1008898686447255592) (lf 128104447402121) (lf 128104447402121)) (node (lf 98531217821732469624815622) (lf 6420223628153316507676) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 14832738461) (lf 6125057697579801018376) (lf 14832738461) (lf 14832738461))) (node (node (lf 9597698182) (lf 3424585) (lf 936857582734803014) (lf 9597698182)) (node (lf 1433769) (lf 963870381587324982) (lf 1433769) (lf 1433769)) (node (lf 1679437) (lf 6715425583125804515368) (lf 1679437) (lf 1679437)) (node (lf 7986815079) (lf 129751768203276) (lf 7986815079) (lf 7986815079))) (node (node (lf 5838659603) (lf 3342711) (lf 5838659603) (lf 5838659603)) (node (lf 93696104730988573316399126) (lf 774704900767711248) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14430134419) (lf 8264961095818015064110) (lf 14430134419) (lf 14430134419)) (node (lf 16040960209) (lf 7674521155976508391444) (lf 16040960209) (lf 16040960209)))) (node (node (node (lf 2483134469) (lf 3187075) (lf 118759604551736) (lf 2483134469)) (node (lf 88255274414894044026257412) (lf 1008889885857701912) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 532543) (lf 7379454317788934766616) (lf 532543) (lf 532543)) (node (lf 119311441764505) (lf 6124949611188743929864) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 1006739467) (lf 3375405) (lf 1062939680603734052) (lf 1006739467)) (node (lf 15772000427) (lf 918828887084392492) (lf 15772000427) (lf 15772000427)) (node (lf 44535120453641) (lf 7895981168451274506268) (lf 44535120453641) (lf 44535120453641)) (node (lf 123709958095056) (lf 7674674271766769500168) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 1543675923) (lf 3359063) (lf 8781695132953935151192) (lf 1543675923)) (node (lf 16308936883) (lf 963875884313002048) (lf 16308936883) (lf 16308936883)) (node (lf 121510062301381) (lf 7896125290236420390952) (lf 121510062301381) (lf 121510062301381)) (node (lf 1908841) (lf 891789700623810572) (lf 1908841) (lf 1908841))) (node (node (lf 31337759301653) (lf 83567380201488) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953558569) (lf 918826688060915728) (lf 35737953558569) (lf 35737953558569)) (node (lf 119311307530389) (lf 7084369478396991160372) (lf 119311307530389) (lf 119311307530389)) (node (lf 16309182643) (lf 7674674278363839266836) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 1006706695) (lf 3260681) (lf 129755660517446) (lf 1006706695)) (node (lf 88859811120682653817520134) (lf 900809546141335580) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1441222253865304120) (lf 7084333434206809341976) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 14564270233) (lf 639585922467348488) (lf 14564270233) (lf 14564270233))) (node (node (lf 42332338626565) (lf 3359031) (lf 8707908129171172032550) (lf 42332338626565)) (node (lf 11611234445) (lf 918841538044854318) (lf 11611234445) (lf 11611234445)) (node (lf 119310502125765) (lf 8264952078723155656732) (lf 119310502125765) (lf 119310502125765)) (node (lf 1876131) (lf 891787501600555016) (lf 1876131) (lf 1876131))) (node (node (lf 46731190509573) (lf 3408225) (lf 46731190509573) (lf 46731190509573)) (node (lf 93091568025198314593337364) (lf 1008916274136809539) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7449698375) (lf 8264952087519248678956) (lf 7449698375) (lf 7449698375)) (node (lf 1925227) (lf 90169483231246) (lf 1925227) (lf 1925227))) (node (node (lf 101715094462601) (lf 100066497314832) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416639129) (lf 900815587817930768) (lf 12416639129) (lf 12416639129)) (node (lf 9003002018649834291348) (lf 7379562420672666271798) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16443416757) (lf 114359276273686) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 13355835527) (lf 3227925) (lf 14496563288) (lf 13355835527)) (node (lf 57728185999399) (lf 878296496611885096) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926090784102505085681668) (lf 7896026202248525037592) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1810525) (lf 8559964864919107715080) (lf 1810525) (lf 1810525))) (node (node (lf 918828891447050372) (lf 3440961) (lf 7969930296323065118788) (lf 918828891447050372)) (node (lf 11142112669538808283150) (lf 918833290969448500) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 119311039013001) (lf 7822338307344378200092) (lf 119311039013001) (lf 119311039013001)) (node (lf 7852630117) (lf 6051171644292049518604) (lf 7852630117) (lf 7852630117))) (node (node (lf 117110136316053) (lf 3244397) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857884217955877012) (lf 1008923975214694486) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 44535388905489) (lf 7896125292435443646508) (lf 44535388905489) (lf 44535388905489)) (node (lf 15906676941) (lf 8560027918612425900046) (lf 15906676941) (lf 15906676941))) (node (node (lf 1286173) (lf 116561319460880) (lf 1286173) (lf 1286173)) (node (lf 1564861) (lf 963870381587218448) (lf 1564861) (lf 1564861)) (node (lf 119311441748119) (lf 8265042170506912530496) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577650871) (lf 8560226081394077073430) (lf 16577650871) (lf 16577650871)))))) (node (node (node (node (node (lf 548869) (lf 16577798329) (lf 8707908120375079010326) (lf 548869)) (node (lf 103914386137229) (lf 123151745310736) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564843) (lf 963875879145439248) (lf 1564843) (lf 1564843)) (node (lf 118211661586583) (lf 8265096213702441074752) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 1122313) (lf 3326231) (lf 15570305128) (lf 1122313)) (node (lf 57728185999369) (lf 819747495654899752) (lf 57728185999369) (lf 57728185999369)) (node (lf 125907840344261) (lf 7896071238244798824472) (lf 125907840344261) (lf 125907840344261)) (node (lf 6241820749) (lf 101164197019656) (lf 6241820749) (lf 6241820749))) (node (node (lf 1140973579) (lf 3178821) (lf 8560262135479863541828) (lf 1140973579)) (node (lf 11745452175) (lf 963869282075697204) (lf 11745452175) (lf 11745452175)) (node (lf 8560226109437932765320) (lf 6420241649148895789096) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 6778560549) (lf 8559928838321111941132) (lf 6778560549) (lf 6778560549))) (node (node (lf 6641530511650192507012) (lf 3482023) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 34638441930791) (lf 774702701744422928) (lf 34638441930791) (lf 34638441930791)) (node (lf 15101206733) (lf 6715425586424339398702) (lf 15101206733) (lf 15101206733)) (node (lf 7449960495) (lf 7674674275065304383502) (lf 7449960495) (lf 7449960495)))) (node (node (node (lf 1335435) (lf 1711431637323710524) (lf 114360350015526) (lf 1335435)) (node (lf 417827) (lf 900827138058944536) (lf 417827) (lf 417827)) (node (lf 499741) (lf 6715317487938654404632) (lf 499741) (lf 499741)) (node (lf 53332287332425) (lf 10403102742) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 79791760605869320014209028) (lf 3195173) (lf 8560118002699601379364) (lf 79791760605869320014209028)) (node (lf 128105521160357) (lf 810742501865848876) (lf 128105521160357) (lf 128105521160357)) (node (lf 963880284776317062) (lf 7527028272577902870556) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 70925010280529) (lf 8707601867903835865096) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 9346855575561) (lf 3539277) (lf 1044943973791891526) (lf 9346855575561)) (node (lf 1581225) (lf 900825489529700416) (lf 1581225) (lf 1581225)) (node (lf 59928820162573) (lf 7379517376979811090472) (lf 59928820162573) (lf 59928820162573)) (node (lf 7986798631) (lf 6789140486433576091660) (lf 7986798631) (lf 7986798631))) (node (node (lf 100615582834823) (lf 3391869) (lf 100615582834823) (lf 100615582834823)) (node (lf 135801968320663) (lf 900805692213133328) (lf 135801968320663) (lf 135801968320663)) (node (lf 64327403610181) (lf 8265006131814288850990) (lf 64327403610181) (lf 64327403610181)) (node (lf 15906709713) (lf 107762072190996) (lf 15906709713) (lf 15906709713)))) (node (node (node (lf 9463472261) (lf 3293443) (lf 108864805060676) (lf 9463472261)) (node (lf 6641602578041397330052) (lf 878296495806578716) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953575599) (lf 6420241640352802766872) (lf 12953575599) (lf 12953575599)) (node (lf 119311441666201) (lf 8707493781512778776584) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 11476787339) (lf 3359023) (lf 828753599491670054) (lf 11476787339)) (node (lf 24741897609229) (lf 1008900880973979692) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729796874309) (lf 7379481341585722294300) (lf 57729796874309) (lf 57729796874309)) (node (lf 827427) (lf 7969876220142187741192) (lf 827427) (lf 827427))) (node (node (lf 14161191059) (lf 3211609) (lf 8781713156148537688168) (lf 14161191059)) (node (lf 31339638579237) (lf 1008911876090257472) (lf 31339638579237) (lf 31339638579237)) (node (lf 8707854109071898132676) (lf 6641611587432091074604) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1621353597059530792) (lf 972854493916626956) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 31337759285257) (lf 92369915805712) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339638497305) (lf 810742494416699408) (lf 31339638497305) (lf 31339638497305)) (node (lf 134704738771141) (lf 7822284277342989189172) (lf 134704738771141) (lf 134704738771141)) (node (lf 64329148440629) (lf 891794098670321684) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 2617368583) (lf 3195149) (lf 118761215164496) (lf 2617368583)) (node (lf 127005875364007) (lf 954852741669879836) (lf 127005875364007) (lf 127005875364007)) (node (lf 581699) (lf 8264925054926368129048) (lf 581699) (lf 581699)) (node (lf 190221686292554) (lf 7305577260705321746440) (lf 190221686292554) (lf 190221686292554))) (node (node (lf 42334217805837) (lf 3211577) (lf 8560172056890246201400) (lf 42334217805837)) (node (lf 15906218149) (lf 963877534318641198) (lf 15906218149) (lf 15906218149)) (node (lf 114912455614601) (lf 7896026204447548293148) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925315) (lf 9076734907762302648328) (lf 1925315) (lf 1925315))) (node (node (lf 86321931657363) (lf 3162467) (lf 86321931657363) (lf 86321931657363)) (node (lf 103916265447589) (lf 963882481382768716) (lf 103916265447589) (lf 103916265447589)) (node (lf 1504262754050588686) (lf 7896026213243641315372) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 16040943787) (lf 114358739402766) (lf 16040943787) (lf 16040943787))) (node (node (lf 119309428007061) (lf 105557613084688) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953526441) (lf 819754091852234768) (lf 12953526441) (lf 12953526441)) (node (lf 65426915254343) (lf 7527172402059630149686) (lf 65426915254343) (lf 65426915254343)) (node (lf 13798700558169410289718) (lf 134150485868566) (lf 13798700558169410289718) (lf 13798700558169410289718))))) (node (node (node (node (lf 548883) (lf 16443449529) (lf 108862657576996) (lf 548883)) (node (lf 990895282651873420) (lf 756694357796782104) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1400987) (lf 963880277192015888) (lf 1400987) (lf 1400987)) (node (lf 8191327264458147414166) (lf 8265060189303468556360) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 40133852209159) (lf 3391773) (lf 15838740588) (lf 40133852209159)) (node (lf 92919941079177) (lf 900827139132686376) (lf 92919941079177) (lf 92919941079177)) (node (lf 7822338331541218279556) (lf 8265042148516679974936) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6241755165) (lf 118756383326216) (lf 6241755165) (lf 6241755165))) (node (node (lf 3154239499) (lf 3342661) (lf 8707908145663846449220) (lf 3154239499)) (node (lf 16040452239) (lf 864791194952532022) (lf 16040452239) (lf 16040452239)) (node (lf 1663051) (lf 7822194198753371848744) (lf 1663051) (lf 1663051)) (node (lf 15906676901) (lf 91268860657676) (lf 15906676901) (lf 15906676901))) (node (node (lf 7822230220957683957892) (lf 3195253) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 30239992635415) (lf 864774695634010128) (lf 30239992635415) (lf 30239992635415)) (node (lf 5839167571) (lf 7896017207143898185774) (lf 5839167571) (lf 5839167571)) (node (lf 16040943791) (lf 891790800135438350) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 7158066364012550996100) (lf 16510730430) (lf 130853024677926) (lf 7158066364012550996100)) (node (lf 1466531) (lf 954852741401444376) (lf 1466531) (lf 1466531)) (node (lf 12685058221) (lf 7895909108658213191704) (lf 12685058221) (lf 12685058221)) (node (lf 12691792317210438565912) (lf 13288824902) (lf 12691792317210438565912) (lf 12691792317210438565912))) (node (node (lf 756688309476966532) (lf 3326245) (lf 9002893903664964468772) (lf 756688309476966532)) (node (lf 15637749897) (lf 864785690750451747) (lf 15637749897) (lf 15637749897)) (node (lf 1646665) (lf 6420241642551826022428) (lf 1646665) (lf 1646665)) (node (lf 1585337444088905808) (lf 7674593206973476683784) (lf 1585337444088905808) (lf 1585337444088905808))) (node (node (lf 1224988445433233416) (lf 3539279) (lf 8560262142076933308496) (lf 1224988445433233416)) (node (lf 3557187603) (lf 918839882200670272) (lf 3557187603) (lf 3557187603)) (node (lf 100344827939109294114947084) (lf 7527136365566029725736) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638257863) (lf 7674593209172499939340) (lf 15638257863) (lf 15638257863))) (node (node (lf 963853893275631750) (lf 3506557) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9076626847213796245654) (lf 1008892084880637968) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762974726248130400632900) (lf 8265042160611307880494) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 130857723298000) (lf 127553281785876) (lf 130857723298000) (lf 130857723298000)))) (node (node (node (lf 10000375941) (lf 3449251) (lf 129755526299716) (lf 10000375941)) (node (lf 8412526040113556504708) (lf 810737553593761820) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564847) (lf 7379472332187444281368) (lf 1564847) (lf 1564847)) (node (lf 123709622493337) (lf 6051171642093026263048) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 15944059559947) (lf 3522863) (lf 7969930279830390702118) (lf 15944059559947)) (node (lf 59926403915789) (lf 878301994572759086) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259970569) (lf 8264925057125391384604) (lf 57729259970569) (lf 57729259970569)) (node (lf 876611) (lf 9076680864566774104072) (lf 876611) (lf 876611))) (node (node (lf 29139004465171) (lf 3391835) (lf 29139004465171) (lf 29139004465171)) (node (lf 31339638464533) (lf 918844288233209928) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854107422429315212) (lf 7822203208151649861676) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1908965) (lf 9002677718788222386190) (lf 1908965) (lf 1908965))) (node (node (lf 10330428896601853558792) (lf 107213926793232) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11511056563710483300376) (lf 918828887084204048) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 121510330671253) (lf 7822320306140008218676) (lf 121510330671253) (lf 121510330671253)) (node (lf 64328208916533) (lf 972858891963138068) (lf 64328208916533) (lf 64328208916533)))) (node (node (node (lf 4765048839) (lf 3375377) (lf 134154378182736) (lf 4765048839)) (node (lf 8486322021408760414342) (lf 963856087936163868) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630403) (lf 7527082313574408159256) (lf 1630403) (lf 1630403)) (node (lf 1810587) (lf 8707529810309797806088) (lf 1810587) (lf 1810587))) (node (node (lf 112710479093899) (lf 3440955) (lf 8707908139066776682552) (lf 112710479093899)) (node (lf 8707709974640019669132) (lf 819754099167117364) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311039013061) (lf 7822284264148849655836) (lf 119311039013061) (lf 119311039013061)) (node (lf 1597603) (lf 972852294893371400) (lf 1597603) (lf 1597603))) (node (node (lf 117108525670547) (lf 3178857) (lf 117108525670547) (lf 117108525670547)) (node (lf 134702591025301) (lf 1008918473160097859) (lf 134702591025301) (lf 134702591025301)) (node (lf 5436448841) (lf 7822284272944942678060) (lf 5436448841) (lf 5436448841)) (node (lf 59930564993069) (lf 130851414065166) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 972878684850667668) (lf 109955995164688) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 516157) (lf 954862082686615568) (lf 516157) (lf 516157)) (node (lf 65426780905495) (lf 7896125297933001785398) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023655) (lf 7674674279463350894614) (lf 2023655) (lf 2023655))))) (node (node (node (node (lf 1204357) (lf 135256306548920) (lf 129753378816036) (lf 1204357)) (node (lf 19193315342) (lf 810737553325326360) (lf 19193315342) (lf 19193315342)) (node (lf 4362575917) (lf 1008918473160097808) (lf 4362575917) (lf 4362575917)) (node (lf 9076798001593970114710) (lf 8265096220299510841420) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 40133852274697) (lf 3522845) (lf 135256305746036) (lf 40133852274697)) (node (lf 15637749927) (lf 954855485616971816) (lf 15637749927) (lf 15637749927)) (node (lf 1630279) (lf 8265096191712208519192) (lf 1630279) (lf 1630279)) (node (lf 15101304989) (lf 134149546344456) (lf 15101304989) (lf 15101304989))) (node (node (lf 122887) (lf 3293511) (lf 8707800060372300988486) (lf 122887)) (node (lf 11745468585) (lf 918834384642531382) (lf 11745468585) (lf 11745468585)) (node (lf 15772262603) (lf 7527055300772736909352) (lf 15772262603) (lf 15772262603)) (node (lf 9003074085041038983332) (lf 114358605185036) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 3691192343) (lf 3162487) (lf 3691192343) (lf 3691192343)) (node (lf 93696104730989123407855638) (lf 963853888912556048) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16309199059) (lf 7527091332868290822190) (lf 16309199059) (lf 16309199059)) (node (lf 16040943791) (lf 8707836058382994440206) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 2483101701) (lf 8657838145) (lf 107764488110136) (lf 2483101701)) (node (lf 88255274414894044227608610) (lf 963877532842246168) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1564735) (lf 6641584554839210524696) (lf 1564735) (lf 1564735)) (node (lf 123709622509781) (lf 1269888) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 900812294652502150) (lf 3309863) (lf 8707836070477622345764) (lf 900812294652502150)) (node (lf 7181017131) (lf 900814494413422636) (lf 7181017131) (lf 7181017131)) (node (lf 40136939708425) (lf 7379472334386467536924) (lf 40136939708425) (lf 40136939708425)) (node (lf 1013431976714764496) (lf 747672313524437000) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1225023080250851336) (lf 3391829) (lf 1044949471350030416) (lf 1225023080250851336)) (node (lf 92487031301390908245950482) (lf 954868679756505152) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 114912724082829) (lf 7527172394363048755240) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577781959) (lf 7969876222341210996748) (lf 16577781959) (lf 16577781959))) (node (node (lf 963870385950048390) (lf 98966985793588) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35737953558581) (lf 819747494782369808) (lf 35737953558581) (lf 35737953558581)) (node (lf 102762974726246480931749908) (lf 7896161322331974303790) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577896691) (lf 9933160468) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 13221666949) (lf 3178761) (lf 114362497499206) (lf 13221666949)) (node (lf 30239724199943) (lf 864780749122306076) (lf 30239724199943) (lf 30239724199943)) (node (lf 11806492703664705601592) (lf 8264916047727113371672) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15101272265) (lf 8707502788712033533960) (lf 15101272265) (lf 15101272265))) (node (node (lf 42333143932939) (lf 3391797) (lf 8560262118987189125158) (lf 42333143932939)) (node (lf 11068532865973856059404) (lf 900815593925050414) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57730333745161) (lf 7527082315773431414812) (lf 57730333745161) (lf 57730333745161)) (node (lf 1925349) (lf 8560181037701221892104) (lf 1925349) (lf 1925349))) (node (node (lf 46731190542357) (lf 3539291) (lf 46731190542357) (lf 46731190542357)) (node (lf 64324987297813) (lf 963880282359513160) (lf 64324987297813) (lf 64324987297813)) (node (lf 7449747527) (lf 7379508371979579588652) (lf 7449747527) (lf 7449747527)) (node (lf 1908905) (lf 6789077437138304417806) (lf 1908905) (lf 1908905))) (node (node (lf 84122774184073) (lf 98966985670672) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288719513) (lf 810743593928343568) (lf 106115288719513) (lf 106115288719513)) (node (lf 9003002018649834406036) (lf 8265060178308352278580) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 134706483601589) (lf 101165136543766) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 13355786375) (lf 3522833) (lf 129756868477016) (lf 13355786375)) (node (lf 22542605918217) (lf 1008892084880957468) (lf 22542605918217) (lf 22542605918217)) (node (lf 46734412161093) (lf 7379517368183718068248) (lf 46734412161093) (lf 46734412161093)) (node (lf 1728715) (lf 7231799291609604079624) (lf 1728715) (lf 1728715))) (node (node (lf 112711552966797) (lf 3350935) (lf 8707755023276515573828) (lf 112711552966797)) (node (lf 34637770711055) (lf 900818892459933748) (lf 34637770711055) (lf 34637770711055)) (node (lf 119310502109321) (lf 7822320292945868685340) (lf 119310502109321) (lf 119310502109321)) (node (lf 7852597349) (lf 1071931486695702536) (lf 7852597349) (lf 7852597349))) (node (node (lf 117108525703317) (lf 3342697) (lf 117108525703317) (lf 117108525703317)) (node (lf 9002857885867424759972) (lf 1008922875703066708) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5436416017) (lf 7822320301741961707564) (lf 5436416017) (lf 5436416017)) (node (lf 15906726093) (lf 6125057700878335901710) (lf 15906726093) (lf 15906726093))) (node (node (lf 1286299) (lf 112155286855696) (lf 1286299) (lf 1286299)) (node (lf 516139) (lf 900819985864507408) (lf 516139) (lf 516139)) (node (lf 12618104419557713690646) (lf 7527172407557188288576) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16577650871) (lf 7674737329858134196246) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 1204359) (lf 8658002029) (lf 11006902308) (lf 1204359)) (node (lf 1335331) (lf 864780748853870616) (lf 1335331) (lf 1335331)) (node (lf 4094074909) (lf 6198808653873847435288) (lf 4094074909) (lf 4094074909)) (node (lf 48934106603545) (lf 10403020812) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 79791760533807327459983364) (lf 3473695) (lf 7969741127546529169444) (lf 79791760533807327459983364)) (node (lf 12416524453) (lf 1008898681950724136) (lf 12416524453) (lf 12416524453)) (node (lf 127008023060679) (lf 6641584557038233780252) (lf 127008023060679) (lf 127008023060679)) (node (lf 15101321431) (lf 6789140484234552836104) (lf 15101321431) (lf 15101321431))) (node (node (lf 95667109314694) (lf 3375437) (lf 8560262136579375169606) (lf 95667109314694)) (node (lf 1581231) (lf 963877534855512118) (lf 1581231) (lf 1581231)) (node (lf 59928820162635) (lf 7084360464600666636328) (lf 59928820162635) (lf 59928820162635)) (node (lf 7047274567) (lf 130851279847436) (lf 7047274567) (lf 7047274567))) (node (node (lf 5838921751) (lf 3449251) (lf 5838921751) (lf 5838921751)) (node (lf 101717107957927) (lf 783712100156669968) (lf 101717107957927) (lf 101717107957927)) (node (lf 8929188018558074372242) (lf 7379562416274619760686) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1958125) (lf 9002686729286012026900) (lf 1958125) (lf 1958125)))) (node (node (node (lf 4630618117) (lf 3195139) (lf 127555697705016) (lf 4630618117)) (node (lf 99517413531813) (lf 1008913529116033048) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228309039) (lf 7527028270378879615000) (lf 4228309039) (lf 4228309039)) (node (lf 123709622509769) (lf 7231754255613330292744) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 9814001136676590682123) (lf 3391789) (lf 7231952430489609371686) (lf 9814001136676590682123)) (node (lf 11745452171) (lf 954857684640227372) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745223) (lf 8264916049926136627228) (lf 57730333745223) (lf 57730333745223)) (node (lf 123709958062288) (lf 8560117987306438590472) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 3422740499) (lf 3408215) (lf 8781713147352444665944) (lf 3422740499)) (node (lf 12282388627) (lf 963875879145463872) (lf 12282388627) (lf 12282388627)) (node (lf 130306155323589) (lf 8265060171711282511912) (lf 130306155323589) (lf 130306155323589)) (node (lf 1621353597059760200) (lf 8560226075896518934540) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 48929945346069) (lf 107212584452112) (lf 48929945346069) (lf 48929945346069)) (node (lf 35737953558553) (lf 954855485616750608) (lf 35737953558553) (lf 35737953558553)) (node (lf 134704470319301) (lf 7527091336166825705524) (lf 134704470319301) (lf 134704470319301)) (node (lf 1108019665060905138) (lf 7305793440084505690132) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 1543577607) (lf 3293449) (lf 130855172161606) (lf 1543577607)) (node (lf 88859811120685952352403462) (lf 900805692213452828) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953575609) (lf 7379481339386699038744) (lf 12953575609) (lf 12953575609)) (node (lf 8265118743802991411352) (lf 81372987424776) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 24740957921293) (lf 3408183) (lf 1062940780115361830) (lf 24740957921293)) (node (lf 15906218155) (lf 954858784151855150) (lf 15906218155) (lf 15906218155)) (node (lf 128106595147973) (lf 7084369465202851627036) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925351) (lf 7969930263337716285448) (lf 1925351) (lf 1925351))) (node (node (lf 46732801187861) (lf 3473761) (lf 46732801187861) (lf 46732801187861)) (node (lf 93091568025196665124454420) (lf 1008916280780783688) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5033746447) (lf 7084369473998944649260) (lf 5033746447) (lf 5033746447)) (node (lf 7449976939) (lf 91268994875406) (lf 7449976939) (lf 7449976939))) (node (node (lf 119307280507017) (lf 100060054863888) (lf 119307280507017) (lf 119307280507017)) (node (lf 106115288703129) (lf 918829986595848208) (lf 106115288703129) (lf 106115288703129)) (node (lf 1761367) (lf 7527136373262611120182) (lf 1761367) (lf 1761367)) (node (lf 134705544077493) (lf 118757322850326) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 11208417415) (lf 3277077) (lf 129757942218856) (lf 11208417415)) (node (lf 57727112241161) (lf 783718705078321192) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681079912863791333380) (lf 8264961083723387158552) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510321749) (lf 8707538817509052563464) (lf 6510321749) (lf 6510321749))) (node (node (lf 918828892453707914) (lf 3473729) (lf 8560226106682844512324) (lf 918828892453707914)) (node (lf 11142328842320922066958) (lf 918841538447507508) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 128107132035209) (lf 7896125283639350624284) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315693637) (lf 7231763265011608305676) (lf 7315693637) (lf 7315693637))) (node (node (lf 99516339626117) (lf 3260781) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857885867424645268) (lf 1008923970718318659) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53331750395921) (lf 8265060173910305767468) (lf 53331750395921) (lf 53331750395921)) (node (lf 15906676909) (lf 738668412804562958) (lf 15906676909) (lf 15906676909))) (node (node (lf 1279055281468375052) (lf 117658683621392) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 1548467) (lf 1008906378532012048) (lf 1548467) (lf 1548467)) (node (lf 122610110881991) (lf 7822338327135587500096) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577896681) (lf 8707800033984021921814) (lf 16577896681) (lf 16577896681)))))) (node (node (node (node (node (lf 286727) (lf 16577667257) (lf 91270471270436) (lf 286727)) (node (lf 846763051944411276) (lf 123158389325840) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564827) (lf 1008911876090232848) (lf 1564827) (lf 1564827)) (node (lf 135804653068487) (lf 8265105220901695832128) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 13745036271623) (lf 3408153) (lf 130857722298476) (lf 13745036271623)) (node (lf 10920724715757726105608) (lf 864783498371137576) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 125908377247941) (lf 8265006119719660945432) (lf 125908377247941) (lf 125908377247941)) (node (lf 761941) (lf 107761266884616) (lf 761941) (lf 761941))) (node (node (lf 3154255887) (lf 3195205) (lf 8707836088069808390212) (lf 3154255887)) (node (lf 12819226791) (lf 1008905283517022260) (lf 12819226791) (lf 12819226791)) (node (lf 8560262138234951729288) (lf 7084324435803647606824) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638241477) (lf 81373255860236) (lf 15638241477) (lf 15638241477))) (node (node (lf 7822122132367603810436) (lf 3391859) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 31339772698647) (lf 783709901133381648) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101206729) (lf 7084360467899201519662) (lf 15101206729) (lf 15101206729)) (node (lf 7449927727) (lf 8560117990604973473806) (lf 7449927727) (lf 7449927727)))) (node (node (node (lf 1597579) (lf 16577847487) (lf 118758396592166) (lf 1597579)) (node (lf 1351843) (lf 918823944382414872) (lf 1351843) (lf 1351843)) (node (lf 12953559221) (lf 7084252369413516525592) (lf 12953559221) (lf 12953559221)) (node (lf 53332287332377) (lf 11007123492) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 110511187370119) (lf 3227941) (lf 8707691955289546227748) (lf 110511187370119)) (node (lf 128104447385737) (lf 810742495423397932) (lf 128104447385737) (lf 128104447385737)) (node (lf 1035937878814244998) (lf 7822176177757792567324) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 12987084341976316444752) (lf 9002749773083725561864) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 44531361898509) (lf 3359055) (lf 1062958372301406278) (lf 44531361898509)) (node (lf 105564794618024) (lf 900825483422752832) (lf 105564794618024) (lf 105564794618024)) (node (lf 59928551661581) (lf 7527091329569755938856) (lf 59928551661581) (lf 59928551661581)) (node (lf 6912794663) (lf 7969732107153134878732) (lf 6912794663) (lf 6912794663))) (node (node (lf 118207768879239) (lf 3416479) (lf 118207768879239) (lf 118207768879239)) (node (lf 7010591510958326464662) (lf 918820090991050768) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48933972254741) (lf 7527172397661583638574) (lf 48933972254741) (lf 48933972254741)) (node (lf 1941737) (lf 108861583835156) (lf 1941737) (lf 1941737)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 114362363281476) (lf 10000343173)) (node (lf 8412526040113757855906) (lf 783715955829489692) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1581247) (lf 6641602569237720039448) (lf 1581247) (lf 1581247)) (node (lf 14564384921) (lf 8781280757807751200776) (lf 14564384921) (lf 14564384921))) (node (node (lf 13624270987) (lf 3408175) (lf 8707745999584586399782) (lf 13624270987)) (node (lf 59926403964965) (lf 1008913530458210348) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535120437257) (lf 7527055294175667142684) (lf 44535120437257) (lf 44535120437257)) (node (lf 942183) (lf 8560172030501967134728) (lf 942183) (lf 942183))) (node (node (lf 14161207443) (lf 3277145) (lf 9003074085033454960744) (lf 14161207443)) (node (lf 31339638579221) (lf 1008913531800387648) (lf 31339638579221) (lf 31339638579221)) (node (lf 8117504253868195217548) (lf 6715398563727063498796) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1621353596925313064) (lf 8707908114877520871436) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 48929945329673) (lf 107213658325008) (lf 48929945329673) (lf 48929945329673)) (node (lf 35737953443865) (lf 819749693805658128) (lf 35737953443865) (lf 35737953443865)) (node (lf 119311307415701) (lf 7896071253637961613364) (lf 119311307415701) (lf 119311307415701)) (node (lf 7852564565) (lf 8560226080294565445652) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 4764852231) (lf 3244301) (lf 127557308317776) (lf 4764852231)) (node (lf 6715398561535624495238) (lf 954848888547205148) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 614467) (lf 6715425574329711493144) (lf 614467) (lf 614467)) (node (lf 1827037) (lf 7674512142180183867400) (lf 1827037) (lf 1827037))) (node (node (lf 81000833945388945089052676) (lf 3277113) (lf 7674737348549831868472) (lf 81000833945388945089052676)) (node (lf 12684992653) (lf 1008901984982138926) (lf 12684992653) (lf 12684992653)) (node (lf 128107668906183) (lf 8264961085922410414108) (lf 128107668906183) (lf 128107668906183)) (node (lf 1925283) (lf 936823497874341896) (lf 1925283) (lf 1925283))) (node (node (lf 99516071190675) (lf 3195235) (lf 99516071190675) (lf 99516071190675)) (node (lf 103916265447573) (lf 963882476215304259) (lf 103916265447573) (lf 103916265447573)) (node (lf 1504262754050555918) (lf 8264961094718503436332) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 1071986469458493610) (lf 118756785979406) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 119309428007049) (lf 107215269134352) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953526425) (lf 864790088797028368) (lf 12953526425) (lf 12953526425)) (node (lf 48934106488855) (lf 7896107283534492270646) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023667) (lf 135249997512726) (lf 2023667) (lf 2023667))))) (node (node (node (node (lf 77978150488493595035746308) (lf 15638143161) (lf 114360215797796) (lf 77978150488493595035746308)) (node (lf 8117414155484147122316) (lf 774708756306296856) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 855787295240175770) (lf 1008916274136809488) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 9076798002144061571222) (lf 8265096218100487585864) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 40133852209157) (lf 3440925) (lf 134156391448686) (lf 40133852209157)) (node (lf 128104447402149) (lf 918826693899681832) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412634141899923931268) (lf 7822338305145354944536) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 761885) (lf 127552476479496) (lf 761885) (lf 761885))) (node (node (lf 122891) (lf 3162439) (lf 1044942874280263748) (lf 122891)) (node (lf 96218744414351) (lf 864791188510081078) (lf 96218744414351) (lf 96218744414351)) (node (lf 630859) (lf 7895981175048344272936) (lf 630859) (lf 630859)) (node (lf 16443547845) (lf 101164465455116) (lf 16443547845) (lf 16443547845))) (node (node (lf 7822230220957885309060) (lf 3228021) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 65424633159703) (lf 900803493189845008) (lf 65424633159703) (lf 65424633159703)) (node (lf 5704933395) (lf 8264952088618760306734) (lf 5704933395) (lf 5704933395)) (node (lf 1958119) (lf 8560226076996030562318) (lf 1958119) (lf 1958119)))) (node (node (node (lf 1089541) (lf 16510599358) (lf 134151559610406) (lf 1089541)) (node (lf 1351717) (lf 954846689523949592) (lf 1351717) (lf 1351717)) (node (lf 12685058205) (lf 8264843990133075312664) (lf 12685058205) (lf 12685058205)) (node (lf 12691760790363645214744) (lf 15838961772) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 900803497552822404) (lf 3162407) (lf 9002902910864219226148) (lf 900803497552822404)) (node (lf 8560118005452542083208) (lf 864785697394393132) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 44535120453701) (lf 6641602571436743295004) (lf 44535120453701) (lf 44535120453701)) (node (lf 1585337444088873040) (lf 7969741112153366380552) (lf 1585337444088873040) (lf 1585337444088873040))) (node (node (lf 10035389073414974177288) (lf 3293523) (lf 8707836094666878156880) (lf 10035389073414974177288)) (node (lf 7717953587) (lf 918841539252813888) (lf 7717953587) (lf 7717953587)) (node (lf 100344827939107644646129676) (lf 7822284270745919422504) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15638257831) (lf 8707610877302113878028) (lf 15638257831) (lf 15638257831))) (node (node (lf 963870386017198226) (lf 3539325) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 9076653869361651826838) (lf 774711497837576208) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762089264516544363790356) (lf 7822338317239982850094) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986913395) (lf 129752305074196) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 11074117765) (lf 3482023) (lf 134153572876356) (lf 11074117765)) (node (lf 1368103) (lf 878300893853155356) (lf 1368103) (lf 1368103)) (node (lf 1581121) (lf 7527046284777389129752) (lf 1581121) (lf 1581121)) (node (lf 14564368585) (lf 6124958618387998687240) (lf 14564368585) (lf 14564368585))) (node (node (lf 24740152582155) (lf 3162419) (lf 8560226090190170095654) (lf 24740152582155)) (node (lf 11068316684945203691532) (lf 864786796906020910) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57730333810761) (lf 6715425576528734748700) (lf 57730333810761) (lf 57730333810761)) (node (lf 942147) (lf 882780302345797640) (lf 942147) (lf 942147))) (node (node (lf 46731190509587) (lf 3440987) (lf 46731190509587) (lf 46731190509587)) (node (lf 64325255864357) (lf 954873083104755784) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707854109071898083468) (lf 7895990184446622285868) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15638241481) (lf 666610818766503950) (lf 15638241481) (lf 15638241481))) (node (node (lf 10330573028832560988180) (lf 95668450738192) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 106115288719541) (lf 954857684640038928) (lf 106115288719541) (lf 106115288719541)) (node (lf 134704470204565) (lf 8265042163909842763828) (lf 134704470204565) (lf 134704470204565)) (node (lf 13724904574675183108148) (lf 8707908119275567382548) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 9597689991) (lf 3408145) (lf 135253889826896) (lf 9597689991)) (node (lf 8486322024707295297670) (lf 963877533110681628) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663171) (lf 7896017195049270280216) (lf 1663171) (lf 1663171)) (node (lf 1827027) (lf 9002677715489687502856) (lf 1827027) (lf 1827027))) (node (node (lf 95118293049477) (lf 3473723) (lf 7674737355146901635140) (lf 95118293049477)) (node (lf 1433647) (lf 864790095440904244) (lf 1433647) (lf 1433647)) (node (lf 128107132035269) (lf 7896071240443822080028) (lf 128107132035269) (lf 128107132035269)) (node (lf 8929278100447367282850) (lf 8707908112678497615880) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 117110136283283) (lf 3211625) (lf 117110136283283) (lf 117110136283283)) (node (lf 103915996881045) (lf 1008918479804039244) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510223437) (lf 7896071249239915102252) (lf 6510223437) (lf 6510223437)) (node (lf 7315693613) (lf 134149948997646) (lf 7315693613) (lf 7315693613))) (node (node (lf 7969822186296669536392) (lf 109964249595920) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 499763) (lf 963869282075574288) (lf 499763) (lf 499763)) (node (lf 12618104419557713788998) (lf 8265060179407863906358) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2023639) (lf 7305793441184017317910) (lf 2023639) (lf 2023639))))) (node (node (node (node (lf 1335429) (lf 1108019664322756792) (lf 130852890460196) (lf 1335429)) (node (lf 19193643030) (lf 819744752580083736) (lf 19193643030) (lf 19193643030)) (node (lf 4362575901) (lf 963886874261880848) (lf 4362575901) (lf 4362575901)) (node (lf 1777753) (lf 8265105227498765598796) (lf 1777753) (lf 1777753))) (node (node (lf 40134926016521) (lf 3359007) (lf 16375611508) (lf 40134926016521)) (node (lf 101716168335497) (lf 954870334661230632) (lf 101716168335497) (lf 101716168335497)) (node (lf 5839069255) (lf 8265105198911463276568) (lf 5839069255) (lf 5839069255)) (node (lf 14832804045) (lf 135249057988616) (lf 14832804045) (lf 14832804045))) (node (node (lf 385039) (lf 3342663) (lf 9002947965552190685254) (lf 385039)) (node (lf 12953444525) (lf 918841538581725238) (lf 12953444525) (lf 12953444525)) (node (lf 13758980235) (lf 7895990182247599030312) (lf 13758980235) (lf 13758980235)) (node (lf 1892455) (lf 118756651761676) (lf 1892455) (lf 1892455))) (node (node (lf 5838675991) (lf 3252619) (lf 5838675991) (lf 5838675991)) (node (lf 93696104703966975552176150) (lf 1008889885857349648) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14295916691) (lf 7822239238048180518958) (lf 14295916691) (lf 14295916691)) (node (lf 16040911023) (lf 8707908115977032499214) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 4630585349) (lf 211114890362944) (lf 108863999754296) (lf 4630585349)) (node (lf 88255274378863047984037892) (lf 1008889885857439768) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592311) (lf 6715371531134182948888) (lf 4362592311) (lf 4362592311)) (node (lf 119311441764553) (lf 5239505895649074839560) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 900812294652502148) (lf 3326247) (lf 972867688056160292) (lf 900812294652502148)) (node (lf 11745468587) (lf 900827139401121836) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852103) (lf 7527046286976412385308) (lf 48933703852103) (lf 48933703852103)) (node (lf 1013431976714764496) (lf 7231952413996934955016) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1225023080250834952) (lf 3424597) (lf 1098992666878574672) (lf 1225023080250834952)) (node (lf 12282405043) (lf 954870336271843392) (lf 12282405043) (lf 12282405043)) (node (lf 130305886871749) (lf 8265042157312772997160) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577781927) (lf 8560172032700990390284) (lf 16577781927) (lf 16577781927))) (node (node (lf 1253401) (lf 83565232717840) (lf 1253401) (lf 1253401)) (node (lf 31339772813353) (lf 864783491727163408) (lf 31339772813353) (lf 31339772813353)) (node (lf 102762974726248130400518164) (lf 8265096203806836424750) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577880275) (lf 9002749779680795328532) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 13221798021) (lf 3211529) (lf 118760544075846) (lf 13221798021)) (node (lf 88858040197222780681601030) (lf 864776894858919964) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1441222253865320508) (lf 6641611576436974796824) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 123709622395033) (lf 9002650693891923230728) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 15944059559941) (lf 3424565) (lf 8707836071577133973542) (lf 15944059559941)) (node (lf 11068532865973856010252) (lf 900827139535339566) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 99135164195684672269221896) (lf 7822230220953321111580) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990885) (lf 8707754990291166740488) (lf 1990885) (lf 1990885))) (node (node (lf 46732801155093) (lf 3318163) (lf 46732801155093) (lf 46732801155093)) (node (lf 93089501971846011145191444) (lf 963880277192015939) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5436399631) (lf 7527082324569524437036) (lf 5436399631) (lf 5436399631)) (node (lf 15638012073) (lf 7674521152677973508110) (lf 15638012073) (lf 15638012073))) (node (node (lf 101715094462613) (lf 107214463729680) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953526455) (lf 819750793317302288) (lf 12953526455) (lf 12953526455)) (node (lf 9002984002601856041108) (lf 8265096207105371308084) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443547861) (lf 107762206408726) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 10134610055) (lf 3522835) (lf 134154915053656) (lf 10134610055)) (node (lf 57727112241189) (lf 1008913529384468508) (lf 57727112241189) (lf 57727112241189)) (node (lf 55531042086981) (lf 7527091320773662916632) (lf 55531042086981) (lf 55531042086981)) (node (lf 1663131) (lf 7305586267904576503816) (lf 1663131) (lf 1663131))) (node (node (lf 774704907278172292) (lf 3375425) (lf 9076689904751377694788) (lf 774704907278172292)) (node (lf 61027123585063) (lf 900818886352986164) (lf 61027123585063) (lf 61027123585063)) (node (lf 128106595131529) (lf 7896107269240841109532) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047258181) (lf 1098953084459974664) (lf 7047258181) (lf 7047258181))) (node (node (lf 99516071190661) (lf 3178861) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857885867424759956) (lf 1008922871206674499) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510223377) (lf 7896107278036934131756) (lf 6510223377) (lf 6510223377)) (node (lf 15906726061) (lf 6789140487533087719438) (lf 15906726061) (lf 15906726061))) (node (node (lf 1269907) (lf 112163272884240) (lf 1269907) (lf 1269907)) (node (lf 417835) (lf 918834384642424848) (lf 417835) (lf 417835)) (node (lf 12618104419007622332438) (lf 7822320312737077985344) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16577880247) (lf 8560181045397803286550) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 1335431) (lf 1711438234930479164) (lf 101166210285606) (lf 1335431)) (node (lf 303139) (lf 864774695835664408) (lf 303139) (lf 303139)) (node (lf 499765) (lf 6346382606463792283672) (lf 499765) (lf 499765)) (node (lf 53332287348809) (lf 85221547442188) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 79791760605864921497911300) (lf 3490079) (lf 8560036937906308562980) (lf 79791760605864921497911300)) (node (lf 11342749833) (lf 1008913530189774888) (lf 11342749833) (lf 11342749833)) (node (lf 118210990497927) (lf 6715371533333206204444) (lf 118210990497927) (lf 118210990497927)) (node (lf 1843423) (lf 7305649318299359805448) (lf 1843423) (lf 1843423))) (node (node (lf 11678113930) (lf 3391821) (lf 8707836089169320017990) (lf 11678113930)) (node (lf 12953428137) (lf 1008906383028650038) (lf 12953428137) (lf 12953428137)) (node (lf 59928551710789) (lf 7822230227550390878248) (lf 59928551710789) (lf 59928551710789)) (node (lf 7047274535) (lf 134149814779916) (lf 7047274535) (lf 7047274535))) (node (node (lf 84023517546404981246148614) (lf 3187075) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015777091751) (lf 810733698323546128) (lf 105015777091751) (lf 105015777091751)) (node (lf 1744981) (lf 7527136368864564609070) (lf 1744981) (lf 1744981)) (node (lf 16040927441) (lf 90169885884436) (lf 16040927441) (lf 16040927441)))) (node (node (node (lf 2483200005) (lf 3219847) (lf 129754720993336) (lf 2483200005)) (node (lf 99517413499013) (lf 756694358065217564) (lf 99517413499013) (lf 99517413499013)) (node (lf 516151) (lf 7822176175558769311768) (lf 516151) (lf 516151)) (node (lf 15101272279) (lf 7305541231908302716936) (lf 15101272279) (lf 15101272279))) (node (node (lf 9597722763) (lf 3440941) (lf 7674674288259443916838) (lf 9597722763)) (node (lf 15772016811) (lf 954870334929666092) (lf 15772016811) (lf 15772016811)) (node (lf 48933166964745) (lf 6641611578635998052380) (lf 48933166964745) (lf 48933166964745)) (node (lf 123709823844560) (lf 8707691939896383438856) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 10109185075051545919507) (lf 3424599) (lf 9003074076237361938520) (lf 10109185075051545919507)) (node (lf 16308953267) (lf 963877535526600768) (lf 16308953267) (lf 16308953267)) (node (lf 114912724033677) (lf 7896161319033439420456) (lf 114912724033677) (lf 114912724033677)) (node (lf 1621353597059760168) (lf 8707800028486463782924) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 31337759301641) (lf 89620666875920) (lf 31337759301641) (lf 31337759301641)) (node (lf 31339772715033) (lf 963862685005709328) (lf 31339772715033) (lf 31339772715033)) (node (lf 117112149942421) (lf 8264961099116549947444) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007157) (lf 7674728321559367811092) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2617319431) (lf 3326217) (lf 134153707094086) (lf 2617319431)) (node (lf 100617059377319) (lf 900827138327379996) (lf 100617059377319) (lf 100617059377319)) (node (lf 12953559225) (lf 7527055291976643887128) (lf 12953559225) (lf 12953559225)) (node (lf 761939) (lf 6051198663690790535176) (lf 761939) (lf 761939))) (node (node (lf 42333143965709) (lf 3424567) (lf 1098969577134391334) (lf 42333143965709)) (node (lf 95119232770189) (lf 954870335063883822) (lf 95119232770189) (lf 95119232770189)) (node (lf 110514274869385) (lf 7379517370382741323804) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990887) (lf 8560226073697495678984) (lf 1990887) (lf 1990887))) (node (node (lf 46732801122309) (lf 3490145) (lf 46732801122309) (lf 46732801122309)) (node (lf 101716973740197) (lf 954875282128011340) (lf 101716973740197) (lf 101716973740197)) (node (lf 7449665551) (lf 7379517379178834346028) (lf 7449665551) (lf 7449665551)) (node (lf 7315742795) (lf 101164599672846) (lf 7315742795) (lf 7315742795))) (node (node (lf 119309428007063) (lf 107214597963792) (lf 119309428007063) (lf 119309428007063)) (node (lf 12953526453) (lf 954858784151683088) (lf 12953526453) (lf 12953526453)) (node (lf 48934106587207) (lf 7822284278442500816950) (lf 48934106587207) (lf 48934106587207)) (node (lf 1103514964915290292) (lf 127553416003606) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 13355901063) (lf 3293461) (lf 130857453863016) (lf 13355901063)) (node (lf 31338833158153) (lf 878297596123529256) (lf 31338833158153) (lf 31338833158153)) (node (lf 97926681115941660810297348) (lf 7379562404179991855128) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6510321741) (lf 675614719486377992) (lf 6510321741) (lf 6510321741))) (node (node (lf 7527046286980775231620) (lf 3506497) (lf 8707800059272789360708) (lf 7527046286980775231620)) (node (lf 11142328850567594852366) (lf 954862087988478004) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 128107668906121) (lf 8265060165114212745244) (lf 128107668906121) (lf 128107668906121)) (node (lf 7315693605) (lf 7305550241306580729868) (lf 7315693605) (lf 7315693605))) (node (node (lf 117108525670533) (lf 3309933) (lf 117108525670533) (lf 117108525670533)) (node (lf 1499191) (lf 1008923977362178134) (lf 1499191) (lf 1499191)) (node (lf 53331750363153) (lf 7896161321232462676012) (lf 53331750363153) (lf 53331750363153)) (node (lf 15906480301) (lf 7674593210272011567118) (lf 15906480301) (lf 15906480301))) (node (node (lf 1279072875734867988) (lf 117653516083216) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 1548459) (lf 900825483422728208) (lf 1548459) (lf 1548459)) (node (lf 135804250415303) (lf 7896125303430559924288) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577896665) (lf 936831194455736342) (lf 16577896665) (lf 16577896665)))))) (node (node (node (node (node (lf 548871) (lf 16443580633) (lf 101166076067876) (lf 548871)) (node (lf 990878240020267148) (lf 734172511369134104) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1466539) (lf 918844280247222288) (lf 1466539) (lf 1466539)) (node (lf 135804116066455) (lf 7822338331533634011208) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 22541129293831) (lf 3424537) (lf 134156257230956) (lf 22541129293831)) (node (lf 11342766245) (lf 878307491728326696) (lf 11342766245) (lf 11342766245)) (node (lf 117111747289221) (lf 7822320290746845429784) (lf 117111747289221) (lf 117111747289221)) (node (lf 6241820701) (lf 108860778528776) (lf 6241820701) (lf 6241820701))) (node (node (lf 139279) (lf 3260741) (lf 8781623064364780814404) (lf 139279)) (node (lf 11745419407) (lf 1008905279020490804) (lf 11745419407) (lf 11745419407)) (node (lf 8560262142083443769480) (lf 7379472340983537303592) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638241445) (lf 82472767504396) (lf 15638241445) (lf 15638241445))) (node (node (lf 7822230220957885309074) (lf 3539315) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 65424767508519) (lf 810731499300257808) (lf 65424767508519) (lf 65424767508519)) (node (lf 123159329734856) (lf 7379508373079091216430) (lf 123159329734856) (lf 123159329734856)) (node (lf 1648378493627318318) (lf 7969876223440722624526) (lf 1648378493627318318) (lf 1648378493627318318)))) (node (node (node (lf 1335443) (lf 16577716415) (lf 127554489745446) (lf 1335443)) (node (lf 1368227) (lf 918817891968114712) (lf 1368227) (lf 1368227)) (node (lf 12953559213) (lf 7379400274593406222360) (lf 12953559213) (lf 12953559213)) (node (lf 48933972287513) (lf 12349300792) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 110511187370117) (lf 3260709) (lf 828752499980042276) (lf 110511187370117)) (node (lf 12416524425) (lf 878300894926897196) (lf 12416524425) (lf 12416524425)) (node (lf 8486466154191170060422) (lf 7895963154052764991516) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1585320401323098192) (lf 738665114269679624) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 44531361898505) (lf 3408207) (lf 1071965571556163654) (lf 44531361898505)) (node (lf 1466419) (lf 900827140743299136) (lf 1466419) (lf 1466419)) (node (lf 100344237589254090412032012) (lf 8264961092519480180776) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040927463) (lf 8707601870102859120652) (lf 16040927463) (lf 16040927463))) (node (node (lf 118209782161559) (lf 3441021) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653869361651925158) (lf 954848888546885648) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327403610133) (lf 7822320302841473335342) (lf 64327403610133) (lf 64327403610133)) (node (lf 1941713) (lf 114359142055956) (lf 1941713) (lf 1941713)))) (node (node (node (lf 11074084997) (lf 3326211) (lf 118760409858116) (lf 11074084997)) (node (lf 8412490009117514285188) (lf 783712101566103580) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819292335) (lf 6715389545532692463640) (lf 12819292335) (lf 12819292335)) (node (lf 123709622493385) (lf 5534662808028219293704) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 7453250302387237781643) (lf 3457327) (lf 9002893904764476096550) (lf 7453250302387237781643)) (node (lf 59926403964941) (lf 810743601377476654) (lf 59926403964941) (lf 59926403964941)) (node (lf 57730333745221) (lf 7822203199355556839452) (lf 57730333745221) (lf 57730333745221)) (node (lf 843843) (lf 8707745983091911983112) (lf 843843) (lf 843843))) (node (node (lf 7748434236364146507923) (lf 3293529) (lf 1108019657342632052) (lf 7748434236364146507923)) (node (lf 64324987412517) (lf 918844286085726280) (lf 64324987412517) (lf 64324987412517)) (node (lf 8707800064226900869260) (lf 7084333445201925619756) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1908967) (lf 1062926486464200716) (lf 1908967) (lf 1908967))) (node (node (lf 48932092846101) (lf 94568939094032) (lf 48932092846101) (lf 48932092846101)) (node (lf 11511056563710617616408) (lf 864785690750451728) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 134704738771093) (lf 8265006135112823734324) (lf 134704738771093) (lf 134704738771093)) (node (lf 7852564533) (lf 8707800032884510294036) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 2617434119) (lf 3260685) (lf 129756331606096) (lf 2617434119)) (node (lf 8486322024707362447522) (lf 954870333855924252) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 680003) (lf 7084360455804573614104) (lf 680003) (lf 680003)) (node (lf 1810643) (lf 7969660047360073564168) (lf 1810643) (lf 1810643))) (node (node (lf 81000834017446539126980612) (lf 3359035) (lf 8560226100085774745656) (lf 81000834017446539126980612)) (node (lf 15906218125) (lf 1008901980485607470) (lf 15906218125) (lf 15906218125)) (node (lf 119310502125705) (lf 7379562406379015110684) (lf 119310502125705) (lf 119310502125705)) (node (lf 1990851) (lf 8560262102494514708488) (lf 1990851) (lf 1990851))) (node (node (lf 117108257235091) (lf 3309923) (lf 117108257235091) (lf 117108257235091)) (node (lf 101716973625493) (lf 963882483530252364) (lf 101716973625493) (lf 101716973625493)) (node (lf 1504262753647902734) (lf 7379562415175108132908) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 1941613) (lf 127552879132686) (lf 1941613) (lf 1941613))) (node (node (lf 828746454143238280) (lf 109955994902544) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416524441) (lf 900818886352863248) (lf 12416524441) (lf 12416524441)) (node (lf 65426915254295) (lf 8265042165009354391606) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577880279) (lf 10067378198) (lf 16577880279) (lf 16577880279))))) (node (node (node (node (lf 1106053) (lf 135256306680024) (lf 118758262374436) (lf 1106053)) (node (lf 4228046863) (lf 783709902542848024) (lf 4228046863) (lf 4228046863)) (node (lf 1548349) (lf 954875276826345488) (lf 1548349) (lf 1548349)) (node (lf 9076770979996205891734) (lf 8265105225299742343240) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 40134925950981) (lf 3473693) (lf 135255903092846) (lf 40134925950981)) (node (lf 12416524455) (lf 918841537642201128) (lf 12416524455) (lf 12416524455)) (node (lf 8412670170696942895236) (lf 7896125281440327368728) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15101305045) (lf 129751499767816) (lf 15101305045) (lf 15101305045))) (node (node (lf 3154239499) (lf 3211591) (lf 7969930297422576746566) (lf 3154239499)) (node (lf 131403384938639) (lf 878307492667850806) (lf 131403384938639) (lf 131403384938639)) (node (lf 5167996939) (lf 8264916056523206393896) (lf 5167996939) (lf 5167996939)) (node (lf 16443547813) (lf 107761535320076) (lf 16443547813) (lf 16443547813))) (node (node (lf 1237015) (lf 3277173) (lf 1237015) (lf 1237015)) (node (lf 93694038668630720082395158) (lf 918817891967762448) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102158438002440724053245970) (lf 7084369475098456277038) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040911023) (lf 936826796409225230) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 872488965) (lf 15973728446) (lf 135251071254566) (lf 872488965)) (node (lf 29140078370853) (lf 963859940656201752) (lf 29140078370853) (lf 29140078370853)) (node (lf 12684992669) (lf 6346436649659320827928) (lf 12684992669) (lf 12684992669)) (node (lf 12691792317210438467608) (lf 16375832692) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 900812293645844612) (lf 3211559) (lf 891802894763343908) (lf 900812293645844612)) (node (lf 1400875) (lf 864785690951942188) (lf 1400875) (lf 1400875)) (node (lf 48933166964805) (lf 6715389547731715719196) (lf 48933166964805) (lf 48933166964805)) (node (lf 123710025179345) (lf 8560036922513145774088) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 10035389073414974177288) (lf 3342675) (lf 972891877311971408) (lf 10035389073414974177288)) (node (lf 3691405331) (lf 954868679756480547) (lf 3691405331) (lf 3691405331)) (node (lf 100344827939109294114897932) (lf 7896071247040891846696) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040911047) (lf 7674674273965792755724) (lf 16040911047) (lf 16040911047))) (node (node (lf 7896026202252887867526) (lf 3383707) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653868811560468630) (lf 783718697226534928) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762974726248130400632852) (lf 7896125293534955274286) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852679219) (lf 134150351650836) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 13221601413) (lf 3514795) (lf 135253084520516) (lf 13221601413)) (node (lf 30239724216359) (lf 819744752848519196) (lf 30239724216359) (lf 30239724216359)) (node (lf 1441187619047702584) (lf 7822194189957278826520) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 119311307448473) (lf 6789041405042750504968) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 42332338626571) (lf 3277107) (lf 8707800042780114944038) (lf 42332338626571)) (node (lf 11068532865973856059428) (lf 864786790463569966) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 48933703852041) (lf 7084360458003596869660) (lf 48933703852041) (lf 48933703852041)) (node (lf 106994141370981130044981282) (lf 7674737322161552801800) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 46732801122323) (lf 3473755) (lf 46732801122323) (lf 46732801122323)) (node (lf 64325255864341) (lf 954873077803057219) (lf 64325255864341) (lf 64325255864341)) (node (lf 5436432455) (lf 8264925065921484406828) (lf 5436432455) (lf 5436432455)) (node (lf 15638241481) (lf 82472901722126) (lf 15638241481) (lf 15638241481))) (node (node (lf 10330573028832560988168) (lf 95662008287248) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 101717107974297) (lf 963864884028997648) (lf 101717107974297) (lf 101717107974297)) (node (lf 9003002018649834406084) (lf 7822338320538517733428) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443662549) (lf 90170020102166) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 10134560903) (lf 3457297) (lf 13959692368) (lf 10134560903)) (node (lf 1384489) (lf 1008892084880695324) (lf 1384489) (lf 1384489)) (node (lf 1728707) (lf 8264952076524132401176) (lf 1728707) (lf 1728707)) (node (lf 1827019) (lf 666607520231620616) (lf 1827019) (lf 1827019))) (node (node (lf 112710479093893) (lf 3506491) (lf 7969885260326791331908) (lf 112710479093893)) (node (lf 25841409253391) (lf 864790088998453300) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912455598217) (lf 8265006121918684200988) (lf 114912455598217) (lf 114912455598217)) (node (lf 1876069) (lf 1044909888931430408) (lf 1876069) (lf 1876069))) (node (node (lf 86321931657349) (lf 3260777) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702322458773) (lf 963886874261880899) (lf 134702322458773) (lf 134702322458773)) (node (lf 5436448785) (lf 8265006130714777223212) (lf 5436448785) (lf 5436448785)) (node (lf 7315497005) (lf 135249460641806) (lf 7315497005) (lf 7315497005))) (node (node (lf 972878684850667656) (lf 112155286593552) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 499755) (lf 1008905279020367888) (lf 499755) (lf 499755)) (node (lf 12617969311018801217558) (lf 8265096208204882935862) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 2023607) (lf 7674728322658879438870) (lf 2023607) (lf 2023607))))) (node (node (node (node (lf 1597573) (lf 135255501242552) (lf 134151425392676) (lf 1597573)) (node (lf 19193643022) (lf 819738699561877528) (lf 19193643022) (lf 19193643022)) (node (lf 532541) (lf 1008922871206674448) (lf 532541) (lf 532541)) (node (lf 53332287348821) (lf 8265105231896812109908) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 40134926082057) (lf 3408159) (lf 16509829238) (lf 40134926082057)) (node (lf 128105521160359) (lf 963862685005930536) (lf 128105521160359) (lf 128105521160359)) (node (lf 6912794631) (lf 6346436651858344083484) (lf 6912794631) (lf 6912794631)) (node (lf 14832803997) (lf 9127854088) (lf 14832803997) (lf 14832803997))) (node (node (lf 95667109314694) (lf 3375433) (lf 9076734941847163109446) (lf 95667109314694)) (node (lf 1433773) (lf 954863182198366262) (lf 1433773) (lf 1433773)) (node (lf 1053954476615417994) (lf 8264925063722461151272) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449944167) (lf 127552744914956) (lf 7449944167) (lf 7449944167))) (node (node (lf 47832447000599) (lf 3277175) (lf 47832447000599) (lf 47832447000599)) (node (lf 93696104730989123407757334) (lf 756690501989793808) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16309215443) (lf 7896026214343152943150) (lf 16309215443) (lf 16309215443)) (node (lf 16040960233) (lf 82473304375316) (lf 16040960233) (lf 16040960233)))) (node (node (node (lf 1409392645) (lf 3162371) (lf 114361557975096) (lf 1409392645)) (node (lf 88255274414891845003001860) (lf 1008895936929988632) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362592303) (lf 7084306412609045069848) (lf 4362592303) (lf 4362592303)) (node (lf 14564384981) (lf 76974940848136) (lf 14564384981) (lf 14564384981))) (node (node (lf 1138699) (lf 3424553) (lf 8707908128071660404772) (lf 1138699)) (node (lf 11611234443) (lf 918828892922937388) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874311) (lf 7822194192156302082076) (lf 57729796874311) (lf 57729796874311)) (node (lf 123709958095064) (lf 7305739390291907379208) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 1204243) (lf 3539285) (lf 8707908156658962727000) (lf 1204243)) (node (lf 12148170899) (lf 963875879145439267) (lf 12148170899) (lf 12148170899)) (node (lf 112713566560397) (lf 7822338313941447966760) (lf 112713566560397) (lf 112713566560397)) (node (lf 15503777959) (lf 882782501369053196) (lf 15503777959) (lf 15503777959))) (node (node (lf 13745439023113) (lf 89620398407696) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339772813337) (lf 900812289282998288) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311307530437) (lf 8265105211006091182126) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577880243) (lf 9002758786880050085908) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1105927) (lf 3227913) (lf 127556637229126) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 878307490923020316) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1441222253865320504) (lf 6715398552731947221016) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 15101272217) (lf 9076437670186895654920) (lf 15101272217) (lf 15101272217))) (node (node (lf 24740152582149) (lf 3522869) (lf 972868787567788070) (lf 24740152582149)) (node (lf 11611234469) (lf 918829986596020270) (lf 11611234469) (lf 11611234469)) (node (lf 114912455614661) (lf 7896017197248293535772) (lf 114912455614661) (lf 114912455614661)) (node (lf 1876163) (lf 9076689871766028861448) (lf 1876163) (lf 1876163))) (node (node (lf 29139004465157) (lf 3375457) (lf 29139004465157) (lf 29139004465157)) (node (lf 93091568025198314593337380) (lf 963880284506996808) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7449747471) (lf 7822230229749414133804) (lf 7449747471) (lf 7449747471)) (node (lf 15638012073) (lf 8559964868217642598414) (lf 15638012073) (lf 15638012073))) (node (node (lf 119307280507029) (lf 100059182293008) (lf 119307280507029) (lf 119307280507029)) (node (lf 12416639145) (lf 864786790262095888) (lf 12416639145) (lf 12416639145)) (node (lf 9003002017000365523092) (lf 8265105214304626065460) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443547829) (lf 108861718052886) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 11208351879) (lf 3195157) (lf 135254426697816) (lf 11208351879)) (node (lf 31338833174537) (lf 774711505823563816) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681115943860034904130) (lf 7822239225953552613400) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 999920077649821850) (lf 7674521149379438624776) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 918820095354028164) (lf 3408193) (lf 891820486949388356) (lf 918820095354028164)) (node (lf 61026049777679) (lf 900827139937992756) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107668971721) (lf 8265042150715703230492) (lf 128107668971721) (lf 128107668971721)) (node (lf 7047258149) (lf 78074720927756) (lf 7047258149) (lf 7047258149))) (node (node (lf 117108257235077) (lf 3195245) (lf 117108257235077) (lf 117108257235077)) (node (lf 9002839869819446395028) (lf 1008922877850550356) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53331750395977) (lf 8265042159511796252716) (lf 53331750395977) (lf 53331750395977)) (node (lf 130307900154029) (lf 7305649321597894688782) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1269899) (lf 116559171977232) (lf 1269899) (lf 1269899)) (node (lf 1414164371881738282) (lf 954863182198259728) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 119311441748167) (lf 7896107289032050409536) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577781943) (lf 891795198181949462) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 1597575) (lf 1711438234930348092) (lf 107763280150566) (lf 1597575)) (node (lf 319523) (lf 878307490654584856) (lf 319523) (lf 319523)) (node (lf 4094009373) (lf 6420169582758764707864) (lf 4094009373) (lf 4094009373)) (node (lf 53332287348761) (lf 10403037198) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 79791760605869319544422404) (lf 3522847) (lf 8707610890496253411364) (lf 79791760605869319544422404)) (node (lf 15637749925) (lf 783720904101576748) (lf 15637749925) (lf 15637749925)) (node (lf 127008023044231) (lf 7084306414808068325404) (lf 127008023044231) (lf 127008023044231)) (node (lf 1827031) (lf 7969732104954111623176) (lf 1827031) (lf 1827031))) (node (node (lf 11678113926) (lf 3457357) (lf 972886379753832518) (lf 11678113926)) (node (lf 1417385) (lf 1008906378532118582) (lf 1417385) (lf 1417385)) (node (lf 59928820162629) (lf 8264952085320225423400) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449927719) (lf 135249326424076) (lf 7449927719) (lf 7449927719))) (node (node (lf 100615582834835) (lf 3219847) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107859607) (lf 819740897712504848) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327135158341) (lf 7822284274044454305838) (lf 64327135158341) (lf 64327135158341)) (node (lf 1958121) (lf 91269397528596) (lf 1958121) (lf 1958121)))) (node (node (node (lf 4630683653) (lf 3260675) (lf 135252279214136) (lf 4630683653)) (node (lf 125906229502117) (lf 878294296783290396) (lf 125906229502117) (lf 125906229502117)) (node (lf 516143) (lf 7895963151853741735960) (lf 516143) (lf 516143)) (node (lf 123709622509721) (lf 7674476113383164837896) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 11476770955) (lf 3457325) (lf 8560118003799113007142) (lf 11476770955)) (node (lf 8633859947400709554314) (lf 963864889196724268) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259986953) (lf 6715398554930970476572) (lf 57729259986953) (lf 57729259986953)) (node (lf 843877) (lf 7305793433487435923464) (lf 843877) (lf 843877))) (node (node (lf 10134659219) (lf 3539287) (lf 1071975467160813656) (lf 10134659219)) (node (lf 8929043885775664726162) (lf 1008911876090232867) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121509793800333) (lf 8265096200508301541416) (lf 121509793800333) (lf 121509793800333)) (node (lf 13282128667113555558440) (lf 936825696897597452) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 48929945346057) (lf 85766403489808) (lf 48929945346057) (lf 48929945346057)) (node (lf 35737953542185) (lf 1008898681950502928) (lf 35737953542185) (lf 35737953542185)) (node (lf 121510599237829) (lf 7379562419573154644020) (lf 121510599237829) (lf 121510599237829)) (node (lf 7852679253) (lf 7674737328758622568468) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 4764803079) (lf 3358987) (lf 135253218738246) (lf 4764803079)) (node (lf 100616656707719) (lf 918823944650850332) (lf 100616656707719) (lf 100616656707719)) (node (lf 106115624304824) (lf 7822203197156533583896) (lf 106115624304824) (lf 106115624304824)) (node (lf 761931) (lf 6789068426640514777096) (lf 761931) (lf 761931))) (node (node (lf 42334217707533) (lf 3506487) (lf 7305793459875714990136) (lf 42334217707533)) (node (lf 12684992677) (lf 963865988708352046) (lf 12684992677) (lf 12684992677)) (node (lf 119311039013063) (lf 7527091322972686172188) (lf 119311039013063) (lf 119311039013063)) (node (lf 1892547) (lf 8707800026287440527368) (lf 1892547) (lf 1892547))) (node (node (lf 83418980732527781374738436) (lf 3514795) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101716973740181) (lf 954875276826345539) (lf 101716973740181) (lf 101716973740181)) (node (lf 1504262754050588742) (lf 7527091331768779194412) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 7315742763) (lf 107761669537806) (lf 7315742763) (lf 7315742763))) (node (node (lf 101715094446217) (lf 105557411520528) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416622761) (lf 963865983540641808) (lf 12416622761) (lf 12416622761)) (node (lf 65426915254355) (lf 7896071254737473241142) (lf 65426915254355) (lf 65426915254355)) (node (lf 2023543) (lf 129752439291926) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13356032135) (lf 3162391) (lf 134155988795496) (lf 13356032135)) (node (lf 57728185999397) (lf 810740302842593320) (lf 57728185999397) (lf 57728185999397)) (node (lf 97926681115943859833552900) (lf 7527136356769936703512) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 794717) (lf 90169080578056) (lf 794717) (lf 794717))) (node (node (lf 918828892453707908) (lf 3522881) (lf 9076734940747651481668) (lf 918828892453707908)) (node (lf 11142328850567594819598) (lf 954862082686738484) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8560262142083443769540) (lf 8265096193911231774748) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7852564549) (lf 7674485122781442850828) (lf 7852564549) (lf 7852564549))) (node (node (lf 117110136348821) (lf 3162479) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339772796967) (lf 702645106632753168) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709085556937) (lf 8265096202707324796972) (lf 123709085556937) (lf 123709085556937)) (node (lf 1067481769849749676) (lf 8560036925811680657422) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1279072875734867980) (lf 117660831105040) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 1548443) (lf 918839882200645648) (lf 1548443) (lf 1548443)) (node (lf 119311441649815) (lf 8265060184905422045248) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577896633) (lf 8707836062781040951318) (lf 16577896633) (lf 16577896633)))))))
set_option maxRecDepth 524288 in
private def p37880 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x406c1a98fb2a4df396c74983531cfd49b6112804d0485482e21c920aa4d70f0c1da83bf18e149a609f8182a4cf1614932c6530d75498e01080eb22ed498634480df24021dbc169925f935222fe4c188bea4bb0c6408d525b8e361d0292cc2b105f9495e388824a8b7b16f433b5255817a03d2929c4470749494609f81aaa49f21cc2948901124525ce4798972846b087401c82cb0469493609f8188a49702f408b5249817a03e2136c73504d91af608d82b7017a0baa35dc6bd0cca1aea478c3f7120223c246ec99b11b9491e234870d09221a5c2e68458a48b1a5c22c420b83e6082a921c1f703e603da920c5930f75262e4cf898aa47f02f408c523d84520adc015523b803a1bb291cc46300d6126291bc8a7131f26044c7523580a60612919c2270e621bb22fcd16910a505160a285f90b3548c604e88a3914648be4cf8854a45b45a44b5522b921a26744295229934e24d64cd8934a44f11a42798049091d48961fb88f5135e239a911c41508a54886230847aa43f2674486521d843a08d290dc06f015948665c9819b1711485e23086f5098611ea90ac34b0dee00f411b52138dea131c3a052118792483e456899d11c103fe09f818481f703ec00880fea41b15ec098520ba3fa1aa2904c69509021512903c69f0ff220b2902c43d03260852901c43f022a085a8f6c43723d94806210876f104147fe35591fd88aa47ee4ae895f11f914be34e91f88a5314a432f852ea3f3111441751f78be247d64258898831b1aa42d381fc830f061c009818c816b0894023870f06d20a8412440b3816a003c05951f180de02ca8f3c05309154766010801b023120f642a883b801a20f441d47618ec2145a8e4c0c10a6603e2455c07d1155467e3f2882d0cda1eea443c99b110d22ae23586070e6612a214bc44b1061047e3828488810f089c1cf829704d5001602e805f00b200147b0902100ae021a044c6f70469001602d805d00b2015c0028f4f1fa2021e183811e800b04a402e805900ae00140448f63010e047a044c00500ba01640438057023e1e847b54087810e3d6c185902a810f0c241838f6a800b04a4043808900ba016402b80050002467c7b19023060e089c39b830d132a09a4832839f07460a1c38b9037201a1bdc4558741208a25b441e88a3046e0d041a5834d1f4e41ac09f80530b9a06240eb8816a33f021c042808900ba016402b919f23b24724186811f1ecd47668e99026a393089c39b83071ece138414991c923e1467e043808900ba016402b91d9233e047c7ad519f80ae1cdc08f919ea3b31c5c043808900ba016417691e70f4e476481451e7860e1cdc02b919fa33e47028e4d1e704d5467e11384df09ae3d947af88ab233e47247ac85251e920a1c7b4805105c61c2c123487d87b2205a422c44910551726422887c8b7716ec2e48676861b089c396829304d1030e061830d022d47ce34a8548a3e311ac270872b094d47be0298188a3db105c22a51eba3ae238a4a2c99d12d5210642089450c5947a609f81aea3cf069c61c48e5930223928f2c469044a015401551e38b2219da8f0c4db23a1477e8ee874090ef267c43b497f933a25fa8eed1d712d9476e388805509194766378875b0e8220e64b5883912fe1e1a8ebc99f114547561d98c32a3a713848e8c72b2381473e0a0840ca39b01441b7818891571c5c37a80050002467c3a080df12e608d4424c8491155031e0fb80c6a39316948e451cb860a0c0420651c9800e000437a87170e82466c23e51c793022512062c0c50231128e23584a2a38311ac25251b988d64702428c89f0d5621444b04895a37222528e2c5612387213444d51c18e6e12928dfc22704d946f609f81a8a2af1a4c8ab51bb885e08228dcc9af12ad05de0be816b0055059e0b381770055082634b8208a36f1a542e851b588d612a28d3c1f3234d2656113873704d921964ca8864a33f1c5c8cf51b38cb2452a8d2c1f3234924964d78924a3630584483887b930221ea4bcc99512f146be348854491af214446b51ad933e24128d5c73704d524e64d789389253222c4ac484d909a24a245dc9a5117546a64d189589097212c49e51a78d324696214820aa34724244aa88a8928724144cf8942a2b31a648ac51a191aa266c446519f800e000437a847b233b1d048cdc905133e25b28ccc8d51336269a8cbc89113554656077820aa32708a4115840ca32309d480c518f80da02bc0088118a2e710d48b9518d909a21bc098518b91ee222e4d2888a90e345ec228484f909e21c28c4c8f711a72694469518788da11bc33b51858b1617c2078c0f1047a0baa8c1c1490f7a174a8c0c46b0e5e01f4252517f866a0ad615a842b081945f634681fca2f7268c47b5179885a05c422c51778416081c2168188a2eb10dc21a8d90a2e70ca41c951718d1a207a8b7c17903e145b6386848ea2d722848b4c99d1159459e0648130823b047400c811e91ff214447f48cb90a2232a4b1c83912c61b3a463c983118d230e4d788c2a2cb04fc01551638b22174a4d1c9a51345458647a915f935e225244ec95f113945761fd83a6a2b7197c2b1515983e603cc8abc42f041522464278890a2ab036c0ff91538262454644589a510d908260f98173041111660f9820888af11641f58456a29f1a0420a81fca29b10e410a514b815207c28a4c5130a85) (ReplayFast.packedGroup 6 0x96a12ac21f04a91266231849884af087c12b4901898e4c7a09ec9010279227e480889e912724044494873920221ca475c95f11d524864af895c91e7257c490484791e6211a42ec8f310b9233e4aa88ce90872554421494792aa251a489c955122521a64aa8868923f260c48f486f930621ba48cc99b123123564cd88d4916f266c45b4949934a2522474c9a511d1217e4d2885e923b269448e48ed935e23b205dc9af017523664d788d8907f260441f494d930226c24a5c981132d218e4cf8862866726741994837933a20da3d8c9870f6125264c287b08d9f25a4367492f92ce1b3a331c9530cc524b64a6866291df253c33148ed9292198a475c9510cc523a64a586628b1f24bc2c748cf925a163a1fbc8ef07ed233647583f690eb23b41fb485f91d20fda199c8cd066520fe4678332827b21d409e40bb90be02ea006c83f001920de41b800c9087210c0064847908e0032966c1f325994cc639784a0a50318cc94052b380d64aca1d6c46b07594a0e2359282a4af089492b42358dfa08d20a2c46f02891d862368760a42b09fc90a51e788d2479a08fc469023d030e03b80c2a2af07cc8ab414783ea051a15fc229057d09a6113826884cf089c133451788da145a102c1f30409081e0f98206841b07cc106424b844a092a124c225049109161128244848f08941234265844e0992245c469091512462348490894f11ac253433f84560cfa2cdc46f0b35090e1128242a2e3108c8b8448d88d21232244c4690911181e3998606810f01ec043430d80ee0c32903c449240d265603f8994a3b711a48ed532f8a7a1232996c40708060e9a995c02b0dbe09a2994c5910c1147c614891f0a423131c90842598e3a087c9168258a55704fc955532792da21dc0b0532580e2089c148830704d14c8e26e91c0a64318444a18630a6330a9c05552f180e646d2944c66307ee4c644a8528580ce087c978928525114a6e263929a814311ac050531f807e4a6a98ec183004203d298dc073128b1cbc8e048ad8e3622b44a2925aa2ff111c8bf531992be23ba98bc34103114c564ac86a6a57b01c414a92bc916b23cc45a52c784f24b1a486c6670c1122b610f8463115a243412c849906fa176c0d7530f83c20114987439b8736103223dc03b01be11ea950c04909e64a4a484d2a112114c4e379873aa6231a7c14b5211807e484c8cd929a932709e490848839326220a987c071052202c249ec663127a17c2916d22d0e814c36055930b8022046a984c83b121d0e8611383a10e6a099a135c22704d609a41cd91caa4c71a6493152bd844e4af293ec73324f924ce4d28932a537118437a929aa3570a3c8d5530780ba1d0497a9302a5ff462c22745cb88c64bfa2dec5cb0b7911f6230847ca60b087c12c52c7843e1c7496343a382460272136c07b044e0e8c13651ab844e46aa981c031038a027a980c68f0d654bfe2f28498a5fb17b497dc663127b24f44cd894ca3570e7c8d552f980f246d297bc6f324b54af639a92bc92e721744b9873ea5eb25cc42e52f3920a027a978c13903760672974c1df25d118063028600a51b01f494645b98b7219da303c46b00fa181c253528780ce4a1a977c6950ba54bb639584a588d601cc2524977933e25da975c1e125d3011405852b18e0a4ac2973c69d0d714ac62e292b091cf26bc47383f6a5cb04e40dd85a5007e0582971c42b06f14b3e2f292cea5c323cc44152cf88c64b3a96fc5a91a394b3e13b8725259e4b761c292b2a5b7078496cc04501594b5e235872b09d2129296ac22723554b4e3f1899311694b463f983aa8bb3074c05845d58baa199c2ec448f88d2123a967d2a909314b3634b8206a59719cc337860890ff267443f52c98d861afc963c38504b10c0e181840c86bf0d941af840ca58b1d6c3b852c382720672946c72b08d61394946430d860e0c32960c2ed02354aa695489128a7f14fc29b86768c03180433b52bf8fca1bb24c9c8f3133125964cf89650d9d12a6113826a814726744c940a18fe612a2000c0a10002028a95ec3a104d54aee230803508f947a60ea91e8a56311a495852b99116225a917c2bd081924169178904a56f00d430852b5843e1c8c1c68258a563014c95852b3843e1c9412c40878e5a021a958c4f1091d4abe184830ca51f079415380b2a4230e141a79211251d4ab6007801f0e1a170c24752a38e3a0e14947922d25450b962e2818485b30b9416c840ca5570dac0c452a992aa22ca953c91325434a8439d52a585ce150407c52a38de21d02950c95512e14a7e1ef83248c23118437f85a308f9183e307866d0c2146e603f91b8a53b1644306529b8b4a11f2913c70d0b86489a8b6c46922d94a6692d805f252f25c494ac09f10b7255442d529383b601bc05843ad8e6601cc25343ab875610041d652918086492290ac21d24294a3e10f9288a51b17fc253528b801e06aa944c71d00ce0962250c46b09414a1e10f813903720e1412c819d250b22c4440c98111014a0e03c84a486f71fb43f781ac86ef0dec1fd8376a5031a3c34d86b4a35701fc8d5527f82e61a5c2e9527d8bfa128293dc66524f311244165277808602ac00c80f8836306c47d081c5207106c60e181c91f5106b60d8801b035949d63f78844a4e749cc93a901104fa40ea93ac2810506401a939ce8d1d0609fc73f5271a12a)) (q (ReplayFast.packedGroup 6 0x207aa44c451290f45ec410548582f2174aa32c41d28ca207aa41c8dd113152063988266a8ff268449285628d6b1a7435a547d912624daa3dc17106e951e63de83748723093c1c854778d3618fc35b547582f20dd2a39c9ab12421a92a38c115043151be8e18562a8db11041ea845ea8d71ccc2505469833612548e28218a8cf05440fe5465a3320d62a31c69d28a951860bf8458a8bf24d42d5545d8d3618f435b545b8d264d22a2cc32911cd514e34d9452a8af513c29354558c921a3c35b54538c661adaa28c72d04cd232e465892aa88b51140e5544f923e223aa26c7330949512e3878244a893145c33b54479352247c295544591162212a21c051048551064268560a87f1a4c8d2543d80fa128aa1dc44107a6117a906c0df020a085c906943990de226aa1bc05d097a1c9404f922b093150d60e99250a86704545c254318e0e50be0238246a66b13a499a542da7c20d348f5542b83864f0c4518000a8430e0ca10516580ea4592a14c72504ad1d8e3b1840c8b8f171c8e654278dee00cc42a885323ae45a4044823726da10641589422a84b027c0028000a8471c7402e936d260a0ca421d942190be231417e541f8d3a20b2a0ec07912894bce9798610a53700c4981890525354d462d49350a8372134477430f80ee0c3aa0cc71d0e81505e1a08236a4271c74909541591ce22e41695413806213249d4499d809a091a12ac85322d2215410f93bf070a04e4363899d04a94ff638893fc8547014415153178e064c5aa08c04b08d21734015849101d6062a9d2c71100aa4e928bfc26922fe12a2a07c0510e1e0dbc124540d927617b2a05c04f09154d3626c934ca8131c4402a8490a80f1c6c25f80330dee4fe2a02c2bf08191d8e3b182bea80700d404f535f90b64d7a1d1c02f00b20e8aa00c5ff09b226929ffc29b06d209229fec055091d4fee017871702524fe64b9809ca7ef14c429c85fb8bf617dc33b487b90f608da9fac30724954fce0e48000a7e313648e053ef8b8a479a9f6c70509da25a29f5c055274d45b6029916c92d3013c4b453e98a56247c47753a7851a4e9a9e7c705279d0a8e151870727cf0d9c12453e580fe47829f0c34d27c14f8e3819220a7af1cac9eb53e18e0208da997c703265d4f7e2898764a3d747ac1e4487b90f605829eec71f04ad4f6e1d583851a454f6638f805d024e0bdc04e85f904ad4f5e2709282a7ab01ec9d353d3a7a209ac3688249048e0d7416b91cb081a0e7413253d185be0d8c12153cf89b612329e6c73704d14f2e16b840ca79301c4058521b83b6486a9e3d19d24414f1603680bd22e54f0e01f834b046d4f0627e8047054a4a4a9dfc067070a4c129dec5af277724d449653b98e1e09229dbd39112d94dde9bb80aea76b199430653b38da247029d8c1a1028d4ebe3838246a75b010438193a906964eae4858849046d4ea62d2847ca3471c0c90e91a308f94e9e3968707274b12a4134824922fe091a9d1c71104914e863888246a73f0b84123539d8376210603485e510822442984c139017200dc984539b80de0764055530988c64c240345399808e090a9cbc71d272b485437b91dea72701c414880aaa723475c11b538f80e613a4057538d80e64b5a39ed1d712da1cf243dc87b114d4e2e02484f5015d4e260b89387885a4e1634c8458a523010437b873f12da46b48eb9221243a14641609290a7071bdc3a05317808211f411b859d262d4db638e827b04ad4d6642f88db0725153602e827b2605151e2a386690a994b068b49173256600849ac5217807e4db28b9c72500d645a49608256861f0c3c8b945cba3364b3a2e0c96d235a15bc90b45b98b8216e2034c0690b9521d645f8874a7031aa49bfc8e912b14df609f91eea6f70cd41b85379857a1bb23f1c5e70fc54dde32c80aaa6eb173424853738ec602fc15f53718fb2173a9b7c6992691250e28f92168c6318c44a18478a6db169423c536b88921032951d2a31eb14da6445914ea6cf1bc439d52a3a5464d9c7ac52c780ce4b1a9b3c073201a155c8da872f20294d9602180aaa6c723b444444438886117a9b0c68f0ba14d7e4b886bea6bb1bd412c535ba35a25b4909535986fa06ba9abc1c7201d4d560b68146a6a71bcc3a052cf80764b3a9a8c6ff08f94d3e0cb8498a69b1714247534b8cde1ae29a4c42908b14cf699e900aa68f0a6403880aea68b1a6410353438ba24d0633985448e8b0a4403891768e87227c33146bf8e8a1afc3a152a3a546403299fc071052202ba99ed00f0bca3f3a99dc2791a694ce62f28e0ea2db17348b6533780e6128a99ac073133d4cce2b88bbea65f1484910531f9eb20494784519ba3364b7297bd2dd0dea00fc4b691ad08f94b7637a873ea59f148490b52c990321ecc40b52a38aaa402a94cc693085a082a930c693040d465633685d2a2ef0c248b9c73104d1455637a925a93631bc439e49af90f600324d2c737094d267e39584a6933b042c41d418d8d020632135c28f04d5266e25f9298932f07cc8bb4987883e455223dc46108f5261603592ce930709e49514981884249824b4c469265d259e021931892bf01b498c495d89764bda4aac0672591254e03592dc8113087404449518d324652119c21d046508e610e8238846f087411b447788c211da23cc46108f111fe230847e929f0ecc8b9425b843e) (q (ReplayFast.packedGroup 6 0x269603f89a4a4af015492b552f8d1654baaf0c68b25fe54baaefc459041602f40bb417d82fa0832a3cc4230d1a222c4d181fd28f245c2aeec68502a6108c0fe425d84ba494aaedc5430a8e19cc06485d7029207ea93cc69d24f1576634885830d65575e209844eabab1a1ca8755bf8d1656faae9c17f0fb2174aae8c7ef0751573e34086a8a3ef47dc10a55cd842e50e409949af817200dc4d755cb832a0852ae4c6172309571e28686830cc55706332866d290b1f64a4251678d1a07fa413c4450896366c5fe88271bf2480c44b888b22ce19e434986912b81459e222844b1b36480c44d886f104e37e434e8bfd020a0fe435c8569296e37cc8b38130ab8b1fb44095167819203741058ce6904f209c22284330896366c5fe8105042e226c43786a107f204748b385752b86161c7b155c38d32082a413c4450866112c6cd8bfd020a085c8af8957112e222c3508b271646100c1fc8ce70d0254946b3811d0aea1aac4138f630b0e1df47b48423103607fc7b680c905d61e84387882927be4afaae0cce71be6108cadfc0dd03fd459e0648df917fa15d40984827888a10cc2258d9b17fa041410b915f12ae226c43784491bb20fe4332869f104e04746fb819b2b7e459c10555bf9bee37e467386811ede3d3c35385e3287a3d82adec44b0f2220aaaddc82d105210cc3c0946f042d4afe3f592beab730fd421a95b5089d56de21a82b1089e0fdcadac37f05f156ce023829d29950ba602682e904950e5e01a86f513361c6c37a925b006a25b44b591ad243e11f430d9558872b0e5c1f88394ab631d6c3c355af80661bdc4cd536d80ba4db298bd1ad23ae4c5a9bac05326e956b627a92ecab570104381847ca6bb09e49ae55a980de04fc0e981aea55301a495493be9f1312f42698f88ab4f386c0918e1eaabb0d4c11b47098e125572ad2c641102d568e00791c0ab4348b412b559f870a09629d5c70300824eaaaa9c11517b14eae9a8835327554876020870324394f0e1469588a477007c91d44ed89da554a94ad3c303864a54454542b8e0650aa9e1c70327855676ace8b8702a62e72acec15b02aa2dfaacdc8a110fe0672accc6f52831565e37a9220ab2b135caa9559387a20f840d65589809a5622ac8c0512995563e02a94caab1b01dcac642e580a60b92ac6c1f7060e045aac5c1d30155562638582e9048d561e0c28378a9970b8ca655585920a4c0a9ffc70f27fd555e2e6955690f71c041a9887aab07291406d8a9e90af219442b48a391464852ac0d16b243948c6918921caaff0c2c08e557d8cea07cc33581f701f603d40278542aaf709cc04e45cb8e3e130c13a85ca9c5707d40fb8e2aaaf3195431f84a0aaef1bc413d873eaaeb1e6cab9c671080a20baab8c68d08462082ab7d16108a54f3603f93cca7f7134437b828127f50b960fa81f305c955b64198e32935f26bc0b0556b8fda18224c2c4bd130955a60df85e5286d553e384804909de553a8aac4b122a9559e26e941caacb301c5d180e3179138ae1128047005511e68d6883b029a11e2714ce29096638aaa7fc05129fd558e2ed9558aac327fc30b89f8aabf038c5e0555d89d614ec2e18488a80f017ca03555b80a649a2aacc05f0931555e1b7818aaaab11a42358504aaa71c24aa7555183ea17fc0d5554f8a761232aa6c4c30b95552e13b81c9013d54fea9f8234aa9303746b8554789be2512aa2c05b036e0262aa1d16b0469550625586beaa7f22a442d9424aa7b176c1be92c380b606dc961553b8e5a09a2a9cd2f525b954de21c8452aa6b065410955338e6e01fc9d2553186d20912a97c0e303fd54b63b987790dd9549e2b6867d01c607fca279526a91320cc33f9488aa571a04a3354ff86de53faa94c46908da150aa93c67d29415496340950eaa471a04a8789290d5154862ba951f8d02543ca8ec9290d55546e0838575042e22543565519826221cc4b0449b8e92126c27f551781de0832a8ac6730cde1832a89c21705ab225435442d185aa0fbc16855118c7253baa87c41f01b607faa86d0fb1dba12cc888550b895a131475b5509898a130c777510da2023b34268910caa0f162c30d85aea88f1a24a2394acaa0b05c41bb5503882653d2a80cea3216e09ec84f54ff8e1e092aa7ec7ed0ea6205aa7dc44b29f31fb434f882ca9ef05cc96654cd885a5332900c67d28e64802a7ac2b105a553ce2c588eca9e31e44a7554d38ff2534aa77c1730ba153b634e94eb889620baa74c69322f1539e48f889aa9cb1114a6c54e38f4a4ac42a154e18e6a099aa6fc0c9040953763e48358a9b70f94a5a54d9884a0f6c22f54d780ee0992a6ac0e305a5534e0d383a8a9a323541ab54cf81920b32a66c1710409532e385824691970bf44658562a8f30524a3c54c982861ed42cd54c7873e01ec8de54c5884a117aa61d4bb05f953061ee845ea97f1c2c12254bd8fde20b2a5dc89d119152e612782f8a33346641ab54b78b061a4497354538d1e514aa5ac42908bd52ce4608891040152c646182fca95f239c46854ad8ede1a2441154ab8d3a1adaa54c6892401529e46a88bca94b1e4493a54a388260b4aa50c50d0a55527e32b86b6a93b195c35d549b908624baa4cc77b0eea1bb2a4bc7bd22e1525620e87c9103d524e28688eca92319bc2a4548f8e12123aa46c35911ae24daa45c41710e2) (ReplayFast.packedGroup 6 0x55f642788fc8cd719ac33a957d0a9158d68da85028fef112c3fb87f526f158ce832900d04ea408ab18cf5b1eb209d47b3477588b21dd41055379a3264de4206562f882e0ec4b16c4392c57113cb14c8f52c43457cb04561f809a4eba7c6c4372c3d1dd602580f886d70dac3ba877d1bfe0b8c3d387a5062e0c7c6988da3020a10fc08e856f1f1a5734140900c8eeb0dac18b8da30eea480c44d886f2c42589e3a887aaac4b093c7ad56219b46042418f8d310ad2160409881331bfe032406e809119de53346424775862e368c084831f1a6210ac3c0811d087e480c44d88c705fa0bfc157824f1bc20cd42248e1f08190dae1b587750ef61e6c17187a70f4a0c5c18f9575082e0ec408e81072c4210cc224844f11ea457c4bf96239eb23d9c14082751c9258647ad5621885620ac8c988052c3a4afab0fc4351b315876234846b09fd57b60cd82109e3b57b41bc4e2f92f222924bfd2031a2d1e1eab792048d7b02ac281436b882e12ac3a8831706d61af408e908b210642447b887172bca1d6c4b5897f02121e1a35ec751062e0f441f083df07621e84a40906f210640c4b07957f04ea3dc480d812505c23c821b5c751062e0f441f083df082e0ec41b585810f561e243c68e2f10360f441ef948107c2105c21583b122b2583cabf8f1d0fae1f441b4880b24761af4201843305d6113c064896711ee555444586ed22ce29c235ec3d107be520478e87ff2c3a19c4416436b87be1d4418b83d107c2105c1d886bd2c3e1eacb07811d20f642147b4836b074240a42ae827b20b2138c747436ba10a15a41f08417076220ac41484030866199422788f711f6222c437836b101e137c2ae9058ac3f0c5c1e883e107be0ec43d08e2fa902419c814907b2c1e55fc13a8f69202604941708f188d7b206c35e84050ce220b43ff8e2e8d7b0f7c3a8831707a20f8420b83b109561af43d5811d2c1e587c2018433089e23dc47d888b10de58843ff83a120fe42347b6902d0e2e579417b95b192d625fcad856218ad20f84414866506d6203c8468f6d09be157482e436b88560da41b582eb08b203248b38135012230b2b0fc3df279620ac3ff83a1205a41fc13a9016ac1f345c6208d27086e5814b0746bd8ea20c5c3c4878d0f421af29e5c42b06ba4f2a35ec3d107be520435e957f1e3a1ffcb0f84032c393c768168f1d20d5587e1f083df08561f643eb87d106d2202c91d82eb26ca14240278490ac3b0f441ef94810856464c416869f2c3a587c8168f1da0fe3db413a8125202e0b8478e561f8fae1f44405923b0dda46d423484feac3b4194811906b04f609d41b492a31d111af61ef842b1a2e34ec2b7810920d63d8c3eb87d106d248ec35e47b58f6a1bb2b0dc61b1fb54bc628492f109fd58660388264ac2312042a1560d8902193c2ea55ffac1a57fab03c1090ade04caaefc6972bbd57fe6e38417160a2c24aff87672c32363421b87512c0e3564158961111722684af58dd30ee61de495f8811102e1ef432688230d0a3752b03c751160a2c243ba877b2c0e4afc32c8816ac331d9c5828b0908725824ade88970fca1fac48e94992a5a35646e986892c03037ca50c56f294157fe6e38417160a2c243a884392c323634b008d590562584445c88f52bae57ac6e985810f560c943c0878902120bf4464889d2bfe1fbc95f8dbd09060eec637865901521422af5c76f2bd558468af9610ac03371c21c87512c323634b038659102e1f7c3f687ef1bae36f418f8d1f049e0ee422788f511b25802b03cdc7087231bcb0d844f2c0e23d43f6915f2b96375ab0dcc6f1b8e0f1418f8d1eac331d443c89609062e1eac44d8d590ad21604083886f1ba6037c098561785724f7ab0ac7bd2bdf1934af75613a2e205243de85d4a9df193ca775611820a085ab06cdc7082e5832b07c105032608423c9c79327bd58366e383b10872581c3f78dbd0fda375cb05c44f11ea457cafb5609820e085ab03d5ff2c0b457cb01c8f5089d58060cd8394abff56f49018d8c9303105ca548981135a0fccafec8ff08a957ee15c8764abf3227cae3539f809a4e7aa30c42d28c157de0cd8214abeb19cc2a155f382f21752af8c68d2a1d57be24085d484c71bb43f88263074d57b620382ea8fe31fa43f886ecabd7037c16955e991e623023c7c42d08b11e2e3c5878f0dd9579e1dd844ea9c71ea4a71425580ce0952a34c43d28d1483621f920ca8231c34a0853d385124f4a1cbc4b1072d4aa639292a8aaef1c74abb5489882e5222a93c41f2a4d552e02e954aaa7f00e4a9f529b898e4a6a9eac28d27a94d76263935ca4c7004493155d38d2e574aaf2c71726cd5576380955ca9a71124a6955118b225442aa2c0312a8951ee216947aa8cf106ca335425805e5092909c27924251536269854ca80f0a04a03532f80724cba8d1c04123454ea601f93a8a54b013c95248cf88ce233a2c7c4670b1d0cce1118332907f088c41f49938372264aa97c41f2a5d570632895c0a2cf108c8b353f580ee4fd29f1c04127c550a60359428aaa301f4aa855318e1e54c2a4ac68529294ade26492b6a6a300fc9a854c783aa531aa1ac06f286952b621094aca8c31a5ca30534d80a64d329e8c29b27a1500603e9400a4fb11ac93e495183e62542af1c42904110ba638582e8a6eb1c349ba53a180aa4e82a18c2a52861)))) (q (q (ReplayFast.packedGroup 6 0xcc4108889711162474af8833319de37fc21686990b02082c91f807900ea3f5c7ec85531fc14a7e6d18105023a0cc24c0c17b2a2d1fde7098317190a368c0828331063e15466d18de11a62535c1de95b0866332146f081931e9e06b43f68641052f1d4440b40bb86d657fc70980ba84a70cd40f9842d02e251ec1b8870f0fee091c14b804d130102ee09d929f2bfe37846b780bb1b461e44083843d042e225c44d888b123a21bcaf8833319de37fc21681710d32160410680c901d604ac3a8865901061eac952850881772d0c59f89231bfe02ec9c48cee8177042421d82b108421a3406d89872be2222444788c311ce21bc45f82f905fa0cbc198812b05a60b3438f82530f0615443b680330176526aafcc105087e085a94fc13b06d64a7caff55c19eba535c80e55b1849e4072a81d19722e14a7e5a08b450ea2196440c88170fb21f5c3e887ed0fd64afc70194991c0a0ae43c493df0b160c5c6ff8da304db57e4901413b86d657fc09d8e1304da505254dc0db2be22526a818759917e223a136c7590ea2196440c8817064a02a48a581ef29fe09b41564825823a3d723acc107082e12ac215831f2b4a1d4432c881710321f7c3f687eb0fca1ef43ec87d70eb207cc0b8929f12921e2441291930dd925260f9842b1292464c41794990dda19bcafd4949885610042018371044a5264376876505c219a4106475984ce04747ad8f67043e1c7413c86bf12fe349c54d8ca915322a746a08d3f12d6225c1bf868d0dda162c4d1894910461d643788962ab4b04740838f5cab1f57c4672439187220fd417c558980e607b2a0ac13b2bfe0dac70984ab020e04747ae87511ece505413786bf12d645a4ac48f4f258e3d6c4ca828705223d847ac8e49037a56baac4c1ad06f65692a0acf671eba50547b788170c8206b47a7838918f60f1469354158fd60dec1338f4f1eb60e1413c8d268ef710ac3bd823f05d5423603d826885b758ec44b42d99c3e0b0421582d9081a3bdc16d82d71ed20dc4b2c8f590eb61bf401c8239114a25e43b885190a4a4dd47af416982d205ec0154e1388920cd43a8919f24ea1fbc4398817240e1e243c683a70752196491d9233005206aa4c0c665041920e64d19496903b45841084779a316115235ed16108a919c62408546880f4e842ea4381a2c2085a09dc7910896105c1b595ff0ea2467c988927529d656f421c866f0fd60c5c18c86710276115447a915f2cc626041c0865910321ef43eb881d0ece101a338c319062e56f43f5879129d619bc93a84392622112c8cf8751134226a48af891f2cc60ccc1c086592b8220643eb84070f4e58dc97884690922102c3b9952d24765972203c7ab1c2616045b443818fd649d421c875106f659841c085810f561dcc3bc952d247611a400b846b0d790cce344876f2c0104ee18b95bd0fd61e44a7586710cde199493a84392622112c8cf8751082e04ec32c95c110321ef43eb8333080e20e421681712326083470987a72c6e4bc42a084909c271eac2c08b6d08161d943764839907258dc97887ab08d212443b3952d10461a3453848398ad21604b238cfd020e261a203c44b15822b146bd964d2a5a102c3c94333a95a3604b318d7f113e0ace2c595c682770c6418b95bd0fd61e44a75866524ea10e4988844b233e1d44176841709560decb258e131032193409d82b310360ccc1c087730ef248ec25484072c9e0ff4188811900460094a9644078ef21dcc91d822b080e54b41888775804a04621c0cc911bda38541dd965286671eac2c084f9192234ec0488e8e856741fc8468fe30566208c3428c93032a385a159c7172b62579209dc319062e0bb420b84ab0a3252b43b780df0eea04ec3d382b306e610b407d856f1e250acead995892b1e564441c413ba07a42147ef907b05661c5c379873b07021ebc09d833312d51dd618c831705da12ac193833705661e9ca0a83770eea0614007804500a658d23bac40707f6082c3ba8019017a12a4188541586c256ccac4958f107338dc78b8f1b1e0a3c3c78682830e2e16a497b42b3a10a41eca0a87170de61cec15988389c271d443de87d90ffa52b4709858125e21eac23487672a5a208c3428b729c27324470a8e13032a586ab25cd811aca592c0cd8fd2acdf47b4b36c8f52cd7457c90156699a2e0ee46cc5667877637b2b32c2b12c71598e6b295f71b0159865bc95cb146d597e24192f08817101c1fe840b26f15976011822702320c42b2dc19b1929596620383fd06e5595e0b2802aacab31ec0ca8df0aca7065c7e9433986721eeab28c03103860a0c4cd564f86e60dd40288246ac9b2b0456286ecac9735941dd8c52a33f0ce43e8919eac93196440a56478d121a3467e53118fda4c42b17c33700554a7e59083b9153921ce3eb881086d757fc1b5962f10e64a7ab22c695090257d42e75639a40610fca6154a1a9622222491c2b108421a243b780df2bd6230447994a087170be41c5821090e735bc5a08b450f22248c3b387a70f4a53acade86650d3e041c4398dff0ee61de4b1c87f119de3784af8843d2c8758fc44448738d1221ca491cd6f124637fc2c087912c4d248e344876f10e7037c2b794a1020e248c4398130ac83247ca50563fa2be085ab1ec699041958ee44595f0ac7310b410585410fd620149785637a5e2003c02491b50a0d) (q (ReplayFast.packedGroup 6 0x51148be41a386c210320cfce551036394a0bac06d2619030e18f82d908560d046d18d31020a08f40d18e2b066a05d4ac680bb1bf202540614175866a2d1403882690e6a0ea40cf958d02e938ae6d181051a623784133961904ca535c396807b1c56066c70286452d1d38ae7238f5305063d5a0d1c2d9063e08f4698917f1bc20cd41d383a50346067c715833505b22d141a080bb1bf2025470c81749c57068c19a82d916822d1421581d306e208fc7159634a2ff0b6418f8d311b46093c2a8c105023a3d6a11ecda3020a34c42158c85012208f4126958d0aa20cd48bf80c3818639222a8cd311bc20ef4ae0423d990a10ac2a88335074a08f47248e19081a01d415b8116847b10ac037823d015515466988da31bc21544b1250c3903640b2850d0c31d6609f485056a39122459a8bfc42b272608f611e917eab1b563470f56a180ee01ec7a7569f866a5a763f783a6ad371d5c1565699812637e254dc44508bd030e061840c82eb10ac2068a9b02ea48f2b4bd48129c220aa442c93311095a5600c80f685b3113416c51858c364612b49c19307255a46344852310415a3ea70899504ca01ec307568d8122024c69a560f87be410216cc31705b20f4412982d9063e0ec41a08417282a583c059811d020e5a2472442d9862e0b628bfc04506e10b66129831f08565a3419a8449023a041c16c8e1f0f121e3420687ef2c16467c91d917f26595a36ad2968bad160f141dd8d26ad1731ec1dc8c40ad13024404a8c8aa46f48dc3e65687985a0eec6725685882e207ab41c7f910615a0608e967f820e3dc2b3ec3ef089d59ee3b993deacf31f640bc8376ac83590444756778cb22072283c7510a0d59d6083918cace704141c55671a57256fa81ed03d200e0b2c7865669a5fe56fab32c1071ded598eb1194511eb55986b36844eac93113caeb84151975580620a95be84a70f84129481d8eae2062178c1a5093a183a129c81d2c920bc4b00879106320cd4a3d842d02e20dc43878253002e091ab00c2f1103a0d0409d81712c0114a62bc84730a515806216841706321e44a758665041a032421c81072c12580444d915f10de23d4098844f0ae60ee469a565dac52115240ec2f1294a2072b2cc4392c11593e0c783a4903b0d0409d964905e20c6421c881d29875884444481d8872105cac7881d020e530ab1dc6670ce6152aa61d63b0ae6530ab1dcd0f195258ec69a564ba32e459aa48c6652921592618b82f0a99f533c1b8563d8cf245e2b1ac7f105721032b05c42b047e1f5c1b9438ba2be230c1c588e6a9870ee404a844f2afa04ca99dc7512c913ff603680ae9f1b105c444888b1122230c47b95b681e703ccb1e42f1868204ec17887811f1a0cd4a698439020e3ff46d58db70ae6125410b91c30ac93ff6178834102764cec7c6811d020e1e3419a94d3094211243c48ffd03e610b40b8947b081a464c1b89373057e1c3c10680250fe249ea7fecf610f421e7c7b18f67240612dca6188969f1b4cec1a0813b1f1a041cb058d4f1b5615cc10b88971136222c48e886f2be20ccc0988ccb1b6203247fe560b85e24cec0838f8d0f020d0409d960b2c9658d4322879f102d58d608384172cda113cb1a838705fe232444e9202ac97041c3ef87ed2cda58d2b05d6651ac9530e445881ca9430ac4a50533b85e21e343c08341027610ac99d83350892534c2508439020e04747b094c31b5612546db54c39c3e103415794c324054cee178811d020e0d0409d8f5d063e1e843cf94811ec63d9c7ad857326752a6e215840d06e208f491e42f1a4ea0bc216cc34105b23daa178c107068204ec1788f8d082e2a6c0b8960b1b323594158964b112e5822b25c42d1176217caf583271bda0dc434c94cf845a533c106560b82e210b47c6960b2c9620a4332820d0192593c6d582172ca715cc8c6d18d1135593e20b82171136227443788c7026256dc2b98d76ac973e341c0560b9f1a1f7cb0587ed2c9636ac6db819b0422593644d8899109a212c330564b8fda1f7cb1ac4172406226c44c889d118e213442595b71aee36040cd8661abfe125433085f4ac173e3447a915f0fda582caf68db695370bc4b1a8d991aca339454d868d130e1d9c2b496478f561d4c1925635868204ec1788f8d082e58d41c0844f1056047420083f91ede0c941c483870ea63d3c7ad8817050e075c1b85635ac6a353c6d58ccb2c771a34b1bc573130d58d6b0587eb0fda4a7c444881d082e047425092031ec2226c44e8495118e56dc6c0560ba53e23d2ac7d58f1ac957fe2b984950ac1207667b95f11aed0bc640e834102763e3420b8829020e1a7caff844f063e5804b3483b9023a3e341788995063e3d846a084951a6920767c684170fda0c7c40e81051b3236dcb34960aac37458410a529fa2be57e21c8c8d91186093c1dc8390903b1fb41a0813b1f1a105c18f929f1b3236dcb34819b103a113a94fd29f063e3e3420b95ff089e0bc4b00cde71a4e02544bfc5732b990bc620b811d12fe3dac7ad889705e20dfc42f55ff9f1a58a24bfc11d1eba0ee418f897eabf71ef4a8bc6390b2249fa94fc735063e099a7fec42d02e258f23fbc68d0846540c0fe439985f20fd41cc474f8e9e1f5c40a4331a1a23ff41c290e881770dacaff8e13027657fc1b580bb0fee35bc94f87911bc210f46428193020e) (ReplayFast.packedGroup 6 0xbfc1f982faae331d9c2a346718b0219c2b8bc27d1ef15c56b748673241152f621f94bcae271ef440957119116268c8be834f22e15c3e2428712a9bb056ca6e570d86a645c2b85c41b0d0e056c0fe5709886a114ab83c045030557de21e95f6ae0b194440953a380aa4e8ab81c0450036060aa41c19b0726520c10a5189889e46241ab5701ae0236f41df8de0ae030ed41dc8dc6adff46841ac56fd8026006c05556fb8faa1bb272cc68d084639648b356f98046005407b5643ac8640eab7bc46f08d2173ab7ac04d00960dc2b78c1531cb55a2e7978eb902463e0ab29c413059d591e0078184ab1f006400780f8a9d7009400b80f4a673010c99f436b81920244b7842538d2a152c33985d682770c6469840c38cb2142205dc13b294a030c129946129d602ec09d834107be1e44b29836b262256f405981ad0cb6200ca358e8d1d0e39c474584bb2671094e1f080ba818753ac05d83b10186094c6b28de12b1e10e4a61d18b2bad094e05d94eb04a604ec1a083df08961e44b29836b29f220ac05981ad100a200ca358e711d163a3474381930976322a129c253298553ae1ee80baa98b2224af840bba9d653141a080bb02760c64b2354c3a98633bab23d68b0166591c74154eba98a094c09d8791298633bc8bc866529d5530e6f080c3298635baa62c13b08965312b45d68b1bc232141de8d30ade70ef47e956f1826a155c09556ef886a113ab76c88711315bae31a85912dd312048db56e7a9060e3a283c6590a0d098e19a87d70fa2098ab72c5910c6a5b8e34a84810b9d530ea6195f0adbf10f4b0456dd8d2a5b428f1c69523c55a367468e8104ea39fab44c73d046d599e007811aaca70dacb23d6892d1a310209dc13b2c8e0f7c0618324ac8f0f7409d49818d3210b44c055a588261152a5ed15f1186084417c818f049a0e92a1cc899282b221c0e64b6996d22db40154ea98fb21a5cb6f499d9d5226741b8524f889252f2754c3710e1e0dd209dd6dd2ca63aa4216813b0d32082c0649415249e030c08384392dc65822a0ad6dd2ca6094c083843901860d04a0a413b9d525b74b29924f018610e4a1c8253068204ecb23811d020e56942c3879b1ec649d42b796671921591e15881070b0e591c3c09638a873094c061834118a635ec09d81051aee024c2bc95cca49f094ca308439018610b41a08d4f1b6a318c09d8dab0126493c6d8869904160324a1c524f81be1dbc2bc8473249e04d2b29d6dd018635bc6d18ea9068202ec08489231bf237fc34c842d0416368c064965324055b8e1588897113622ec43788c702620bf42b487812c8e1d9c21082d2adc3186cb5156df82fe5b42b6ecea9085a2a6ab6dc89d07ed5a6606491a6ad0f037c3b782d0ace716043d556498562497aa1cc1072c123e36a1c812a9d533aa47c68cef04a6030cb4c8ccb19de32ec21096490fde49d43cf8810ac9310dc65d82b119ca5a1cb3988f52c915b6612683a6adaf457cb2c56d580ea06a2b69c2b105995b4631b9162ad9f01b405556cdabe25b2694f8888ad8f19643a88818ad731d4c9d756999f1a3aa41a08cef04a630b405d8cf7020e1f6467f86272d3253e408e865b1ec95a6622496872b4958de8bd84549f1b3aa4b1b96c7020e5b2415880db0186041c1a095f10176394c44488c32d3210dc7c682fd2d725b2e3c09274ad335a6464252559e1a3d74925800f24a95b2606183411ade10dca0ad41518a635dc4bfc09312fd5b1eb1b80c30682368c6318d4f282a036c6d580932b815b168bd9170ac6f030c1a082531b4635bc34680bb1bf20424b1b56c38a3e4f8ab60c6950a85497e21094ad24be57aab5fc37f11cd20f641e809eaa07540caf856bd8eb20b32adac8971136217c46395b4ad77191440b4e5991263962757c0db1ca53aa62128a9a9d333aa474c827f1d5d59ee3c4967aad73563c44496b7887e58fa39ac7351d06407413d903aad6b07c40f3864503655ace2b796aead63462c22956af821204c2a61c43d29855ab68a88134acc71a1cb315695a6ca010cb4a56a9887a5732b31c15303f9590e13a901c9caf005c014818481870c5c06142d9884656fa061ce5707be030c22283411cae0dac16c8da3020a11246f08d312cc6093cb2180b31d02535c724564387c2395e16c80c3088a368c08284491bc2100421583412d52395c11d83712c8632140c996a1237a04747a74e579bc234c4a7094d704ca5864b318e571c9e01ec1c48e46ad530c7cb56564385b2030c2228da3020a10ccb2196a8ad5b0b6406184451b4611246f08d31049e0d04b31810501763a0472a8f5aad57065473856a9829205c467796a7884645f2b52c5970fce1f4419c5625820a5892b51c58b23ed030e18b80c2ad1f40c41c39040acc7025405d8df8ac6b457c10855c1820e394aac6c6450c1d51162588ecea61b0324b514e59935a208a0cfc19f1cb14c2e0848f6ea2ff010c05640c3818645fc16c83dd07a20a3c6988da3049a535c082958d2796598a8bfc0c307a24c2c8bf80c305b20f746d18de1049e0f8464280911d024c340828f5aa61b01b408b801112bd4c2e1ef80c2a2ff030c16c83dd1a613d5e7258e4f04fe394272ac06d261602ba729d16722a204aa715ce2b04fa09dc8024e2b9d0209c473f47358e6a09e413b8e8c8e6b409c1418e8081870c84061423d8846))) (q (ReplayFast.packedGroup 6 0x48e63929238b03344042579118b02f1f3436293bea03b401c80e82731d0560561658e8eb0270ee41dd8c38b0231de48a7580f8d2252aac06d11f0c0e4b54800838521ad602e34785ce9d4b08bc753881b1d49429633986690b9d427e84f8ea31d7a09c4758509fa14a09f413b909ea14b429413990c0b0131a542e750e9a01a44d41a690e8b00f26943f992d4a643168c99056478036591aa6cd7cd29b160160c9843d05a9458e347863322c53c76215823b1e39600e34686a5235245c2c00c3e52d8d5c664ac888b1346459cab880c92e315ffeb5392b904295ff6a3392b92b9551d619a83cf28e95fee225882aaff31cac25057f7822a51babfac41b03f93e1603b953a9eaf3d5c7c2569f87a25a7ab3bc3e72ced384e1e88e12a9df1a5ca7755af850256ba931c1f324c557b621e95ec8f270af43c9555d807a5572a95c41b2a5556de019900ca84709eca1148c9919256daa13c27b284d22b603588ac88f3118423c52c180ea4b02984c065261133e667d861719f14ec620a93b0afe734a430e8d2eafe33b0c2618ee6afdf0dcc8b68370afdb108440f57eb883e07fa203c1790fb2101cb3c57e7afce2d5c30b8b50afd3196432284a6acf30f84b3c57e78c3a188c5b8532b844e4caabf2d52f1ab54ec6b5881fe82cb05949d857e38e1a1242bf0c1052f2d465e8cb94a8afbf10e4ae552238872488abeec019001e03d2bedd0a30d555f66027848cafaf13445db5795af2a2e3430f8c0aafab0a0413990ccafa71f5c11f8712afa319cc33485d2af9f107c0fe4f3d8ede3cf2be6c40107f20dcabe5c021002603e2be4c5251e255f1e3ec85d6af8b050c0c257c38a0611a424186ecaf2b18a4bca57c18a4a2d2a19bc595066d5efe0e48c3882d305a422c57bd85023aaabdcc41503fd446ebdc91030966446abddd7b91d8612c476857b9897e132c87757958c3a2e4a9d8c59927613ab67569795176d5ede382848eaf6b4584ad257b3af66320430f8e00af67189430b8c82abc3107caf0417b885a05ec0278204af63089411382acaf5f21441095355891a00543764337866e4d52bd6c43f1a215eae36c86e50efd4ec619b93b0af5310e422a57a797aa57dc5ef5643ac86401abd2c43f1b39595e02296570161434e1d88452a17f3d7481b81251e19427684e90bf21a63c4a9b5c19b05a9434e0918e88a17f04940938e36a16301cc02380aea147225410a509d9ec63bdc0948e4885ab0b5410a509b866a4daa750c0672b3d3a66750909d213609d41408e98a13b3a8414182791d31426e74d827b21313a86750909b04e209f474c509ba17e09cc75d4ea1a146427413b8ea09d5b15f42bb8bb89d3f42c474f827505023ab274fce9f04f6426a858d0b11dce09cc86957a3886e58dabd0c6dd0b355e7e21681f32c5f464cb17840caf3b1ef4b1bc4172c6e5a12bcdc4392f331aac44a8216af2f10fca8952878e3e4a1abcac57b1a65051e3338146af2710e4a895791927217b2a23c76f0842511abc7cc49295231fabc6d70b2f174ae4afb42ef887e0bbab7dc7cf2df55e261fc882caf0f4e84a5f926d0a8d0bbe8af88d911ce0844177838eac5358a4aeb5655a4da510c10254a7a94e0d523b1c7632ca95d6621e9758aa231a5ca885295806a4a52bc2c69704155c5e2148a9aadab5d2cb8b86ecacb75df4b6a47638326596a19dc02106761d8ab80d7011a4e347c1d98d30af071a5c2e8578181da05bc10256678022599abbfc011001e0462bbec0210036045a3dad1870f6a19dab8bd23b004a045a7abcf5705065c5a7c2cf751f0a0a047ab43af8456009c00e81ab075d5dee21f95cca90710f41da832929051ede3db833eaef31fbcb6c83a9031e0862bbbc3292eeb10f4a4155c181b60244ae05773845e34c2b8ec3db02e25334a6c8401133921d6b8e8875040103ce21780f28397072cb76821082fb1a5c21780ed02f95dc613a8edcae7b0544b9e576fa3865cdaad8c3b52b615db6a2594bf24da495cbb5d44304a55da6117901aaecf3c349369006adff0ca4b7f576591ea56921fec3fd04195d8e20884131ab15d866c683b31b315d7e20b8820aebb1f9c2cb8608aeb70554a83575991322374b4957578562106442f569386520edcb49575589f24b6aba9c41d10455d4644b88d306b15d3e1db8358ae9b22ec42f8347059d5b6644b889b10be231c19396d905f159c6b389608ae1b0eccb02517dae1a45f2b87c7d52e1d5bfe20d96ff2e155d2e011801d022d5cce3f69732ae930edc1c9545988765162a6ec88f10de5aca8d0c41b2e164684a6e47b98f72166419f5747867a0e9a1abc32906ad5d1678d8f110aa63c4aba1c7dd102151963e4868502aa5192ba0c3b706a95cfe3b387bd10455c868be917102925c828c4c32907664622b9ec15519fd5ceeb85919729295ce61e096b128cd5cde286856f0ac55bfe0ad96feae6b010c07b57338c6e4a72b98c1950399534616388e6919b5344466572f820e54d2b96c65103d55cae8d081faae53047477b568388925a0ab93c3fb075121d61a5834510ea0b32b8ec4192e395c968b095f6ae4723d4aeb57218f7a5b42a0ad41511194c76025931cae23108cb88571f886a575ab8ec889111e239c45f971b87ea0d0c16657058296055c423532d8e0e0922920c33d0f9e4902180c30126590bfe3de970485f7) (q (ReplayFast.packedGroup 6 0x55c434a97c0b0733cdcae78b5ab0633cdc5ad8e1d0d1a11a4c189047306a60de4ac86a8b06b222c4d196a70b5245c2c18c469304e414279fc46908de1a3c79f980bae32174279bcf3716961a442c1982cae331ef40a487f69e6f27b470e842303f2005c23480250a320374adf80f7112626b48b887bd1e7e2d4479b98271e853cfe234846f3015387621181f9002e009430a9719169627b407b80dd2b7e222c4498959135a573cab88b5b08d23cdc70e851f30623cfac19c69d230d60be234846f1116268cb53917102921ef42eb58039c6660c2b8cc68d2e3215a4b608e3330622d6c3549803305e256434a888b16a216a4b5358318d5e1ac48c3582f8d1a11a423786a9300625643de888b2d4e05242d485d716a15c663468469305a1a445ad97190d5160b623684692a5215143b398298192592eb259570b04f168c2d287f6ad8311a48284e5988da11a423786950b9e5b042a287bd0ece032472c58259346222c23491712d4e1ef40a485a70baa2d42c0dc46b08d2133c25e90ecac3b11ac23485810a0134762c0961c931748ec08d493d8b5211fa484c4cb0dea24f21ced2cf098624221cdc39d07351b264b6897713161dc436487cc994b05540a88ca49867347464d815318654ba603892e8b033048c04c581780b2049c268809ca363016c8d8534fa2d2487c9a79304a463017c0199230a36300cc0de827d013d0d3e2d49351069e46c201dc6fb0075555eaab907120c612dc82a580d9fb63f643518fe6b00f3d947b186a31ee15e6ebcd8fd70bce417abcdc5e50bc63f92ad4d5a91f46168c7d755a98b4e169482655a18aaa3dbaac5c6510ba9555eaab90650976414aaabc4cd096a415a438c42310e255c2a01d11f25dd3bd677a91ad12da4d9a9f3c06f2b154d6e13d805d11c54d06176936c8c234d6c30852f589c642c2907c909007540063a884fe807700ec80051418b164eeca83513f8ea2587289ac1c1108144be1be85db2b5124f64b6896b12e246b490f885b0e3600d495d91012ab248842c5850d0d0624f2894c05f0062070c04f5125adfa062288fc05127cd263627c886583c202ca004c989131a258c432800901cd442603f9546a203016c0de8fcaa1ef1afc97a8fcaa1d300d44a142e986de0ba286bc6f509964aea868c04d05c24922864c6f1133542d602a9556a15f00bc094809c89331c7402e896b12e245a490f885b256612640cb8fcaa1431c749a950018a4a48827fbc65127f93f2e26594029f8717fca1e4f8b838e18b277ac6f90b46147c23b4ef380e2011c14580ae9dd71ac42fd4ecd8e1a458a759c3dd08853a9e21482049cfb1c1c14f82e304892a0e3ad82cb0ee1255634a93410bad238e38e95a091c35a34140827b20090bbe21c84110652113c17788f48fe3054ca0a96628fcf10e48ff4729820e15d4bcd46c591ee23f444589a3124218160c691708bb311144164541832648141db943888fb00d437d847c894b09c4954440780de01142ec43c9870a0f24470840722d22552203c8e311c2262c8b4981684671d4c11943318c0a51aa15ec6c50f9908ce255874b0ff61ca44008233002e003c00a833100a60124203980704d212a42a087f10f461e7415e93df0eca5f4408f44079002606c119833100a601243fd880300aa003c39484070f5212941bb84ab0a82124c30384a703da1fcc6198c3521d260342678ef5069a3a9a2a0c5410fce447c25c912e8fcf12f426791188a833bac77284b51db112962528eeb038e39ba252c1c903863f2a203d0a104ee09c475343318466003c39484ab10021ea48e084a5223243dc260911e8467200411983310f52101c7668eeb09823b92203c407099e13248804407a2121314897433190021fec3a5981b0466101c255848f091a1a542a08eeb2282447c9f2860721ae400413b81bd070a1e9419885690fce607485a8033285915062558801303608cc2038541099e0724198c74b091e123434a981b10061fec3d487a5223244d43f3860727ca607419890d12b6e403413b942c8a831d2c247848d0d2a606c3fd8ef51db24f943038eb31cfa070403383850f521e943cf87e71de6607438f8ea7069a09c41e4920f2609101e20384b5097a1ea477244079dd612e4c144233900208cc20387a9094b129488484ad225d129624984b53031101e1198801080e43dc88f84c10f526062203c72909561292119c4ab227e08cc3a5848d091e606c3fd938f268e4e2c0598ffd21923e2c8948f3900ae01bc0da8ff7070a101ca1890af007209c4a164407b0360e1410f8f390d2a1d2c3fd88010efa101c13890af265a1ea4c124407836a44a42038249215e00e4a164407836a16741a0842b02f251d47e18a83027226ba119d13f046660748574233895644fcc13874b091a1504c0d87fb080e0b049c79347271602cc8649129224a01bc0da86f9069a3fdc119838523d5101e255913f304e4fb43a5848f30361fec400938f016644a488c8407069a15cc5d8582b95022a141d98a7eb04f609cc0d50afab5a42bac13d38f268e4324138981d215d44fe40098270f5244bc3cf8553227d60a63d4912eb04f12d43d4906eb04b15243399484b04701b40565821855602cac0fc75327151f9e3a587290a9251ac8e885130fce48eab0fc29f2c3d55ee019957ab03b0b849d0561f85c2587ac0dc8032081) (ReplayFast.packedGroup 6 0x3b443f78321152a185c58d8ae302125aa254acb6115ba483455e45259e3614941a0947b10665f02292c5251d862bdc78d8b09106619fc20b846b08d21d4427f85690fcd149678d86d708d61b9c234846f1f22149454a94ef10661f745bb96c70f921d44282916b83be56a483a45259f223c6c23584690a4a20cc53a87510a0a13fc68e8a05010615a48b58b6ca0030374b5645259f221d5c20b8525200254a451f4f919e363b0c234846f16b620cc2928ed114ba3e4433f961316a239664ac89a329292a5620b947b20025a7c33f8ed108d211bc3ab94ef2d822a54a4a91a91cb15b061df8456ad3f3c6c7618b5b16121d5c54e9529877e54da800d47b1e363b0c234846f11ee268c800952916b62c24a77949516ed54a680088fd124223dc4d18ed108de19fcb4287bd24fe39663548e590d55400647e89210a4a3c6c761846b08d2297453a867f20021aaaa3dced10a4a3c6c234947b14ea29b433f952911ee23f44d189212d0a1aa43de86172be6299aa3dc3e11da200a400f81712d3e5a3c3de947b066a06cc0f54e599cb25f9a800c56920015a7e1a08f1b2f815a3e33f9685135a23fca945613afce1aa2a94c4172f514976224969ea487185c9055197831e453233ccf1b168a465c52b8699165a27942bd8f1b168a465c52b8697166a19e430b8ed1167919e68cb8a570d2e1a645968f1b168a143459a86790d4e255c4768ed10b162cf28cbcec3164e11ac23487510a0a13fc68e80830ad22cb44f2916b81ba5ab416c5139854a09223bac01f0ee93c6e76186bb0b0616145a589ed22723c6c06e80df14ba455c55a4f1b8d763b0c2c289ed0b062d2c2b4846b0f4245ac55a8f1b14ba446e0f9911a9e371a2c4c38f110aba3c6a8b5c9ed003e009418b811b15aa042477b51398d76160c00b8025248603dc88dc6933065441e3ee8818a1f3041c7a7460b8d36182a7c8c1732f053e1e18f80f89d873e1c76187a91f2211ac87c84c720ad43e6235846920853e4623484af097641227c3cec31f0e11ac25784c120a53e1e23584691d86411425a90429d8711a488d8f8721f21d4c7614f879d861d4c7c3916b1f22446c3d091389f0f446c258846922d63e1c3d0855d220d44e62ae9138a2d7007c761802524b9446e2359054a2075e444ab4ec3802e007c25580af1d8543e688190f9096244aa881c4b7095a440a887d11b097a134c26490f0a1df1a7c33b4f378fda2cf2768c69f1e6d3b0e2348ec31da212f4257919709761ea47624ed19d86465c768846b08d2134c26487a921e13b4623584691d86465c75f84c70f523b4a761cec31da211a423587a922353b9e823905509663a2a768c46b08d25eec77387a91d8711ac23490ef1d863b442568edaa1df11ac234910f09721314877510f88d611a487c84b3221d425621e97daa03f06547cb4e1d8aa6423a356c6912a51149629286ad2d8211ac8309613095e387483c46ad8a4a12ac235801f002e11a484a916b2086412425f8e85015e11a48b5846b20861494c019095209212ecb4786ad12b2222cb5384bf1d0a411c25589a322e2602c0f2903303b63f544c98291203d602e00f801701595a3ebe0916b08d211ac8218525212a412425d9047097e3a140fc83412e762ddcc05968f1f45602e014801703c2060ab47c1510ca228ea8b5c52522d612c484a9082a2d711ac830509588d64184b6084ab003e005c25984af20f23a5c1198807101a425c84a80af208209bc1528299203640c4b478041256645ac9f05803ac261492b7bc46b08d25bdc82184b720915bde25684c320ad584e235846920a212b48305197a32e11ac2349612a88b132ca225613ac263afc25a8ec0ac2713042578ecea32f1324c0d4f43a32e54ba79fd45705b13ce64ea82d915f52da6110822310bd15fe2128eb28a4b14945b4857f16ee5cecbe0457fac2615fc70ed80320dd15fe70e857f16d25b04b0981f9002e009407b9079304e2d844fc80dd0b0a3c4a5b4ce1d16d2191c79f4b699c3a19342928f390cca2da479b8b7c9e7311a4237980a96d33ce42928b689e7311a423791b72e325bda5b4ca050d1a07e42358029003e005c0128b6901ee0b6406e850d11123d0c79c85dd11d93cde235846f2ad51496b09868d0d56149479b8e1d08d2256444589a322ce55c406487670b02151a292d6c1304a256444589a322ce1494ab85825ac261a343554f37ac261a3435596c11c3a11a44ac98351e6e2d82a2bc0dd28ad5bde34a96f68eaf11ac23487570152141279bc64d1e6d592e0a496a68aff15fcc1256139c3a108c3468e592c96584c30a86410ca619643268b7d14762ddc2c5966302a6223449a85acac27396430a868d305a584cc1b582d9cb2185434698370ad211a444591670192268cab887670a8e3964c1d95dd0cb228a2b25ce1d1cb2592c2b4982f306260b4346983912b2268cab884691116459c06487670a8e60ee3268b60b073185435458319cb215a4323982516c160b65bb8b6d0d2a60b2c17ce1d1cb21854346973b306a2564c1786a92f8160be3298e58b04b1a44c1657c1940a02ec58456138846222c4d1969122cd3cde44589a32c265a9a72cc569227d387679b8b5b1c3a1a34c188b512f8260944ac86ab0ad239642b68b4ab017602c2e7564b8a42147cb2557c19c3a11a4823983912b2222c4d1982f22ce))))) (q (q (q (ReplayFast.packedGroup 6 0x20c06f961d16592776083846b08d2480c21f915f2b9a255c0418091012a287c59389dd2aaa1ea428049dd8c2a193c353867b166915160d78a3b06460c6418f8ad11562042423684692406483444b889b165a222c43795250262295c06486990a8927560849736849705542a041af94762794191824b137629d422294f913fe1a84235801f002e02ac4e281af0b0e27b424a80971d9d06be00f801701562bec22294f9137600a43a8864d13f22c841ee83d5101627540c489dd035e05543e481931f352c864e286df0dae007c00b83210636091c1348e9895f73b0c57489ec84971114a7c89ff064627141258ea513d929d622294f913fe11ac2348a750646271412589ed0b021d4432c84fe84970f9476184950ca2092c22f46e7912a1a9a125c9f90dae11ac00b86e7084e109412589cb13aa1f7411787c9215929d637586e30dbe11ac00f80170dce29d42c0875115f65f0a53ac9bb088a53e44ff846b0052007c00b80ad13da125419189c5012e06ac0ca8e7494771bac37186df08d6007c00b86e708d215a451d8a750aea15c44f6875109fe5f0c32c8afb864602aa54ec43f2ff929d62ba89e4947715b42ba89f4940b480c28681150ada51ba47cc7d90ca257ca292c437089d0cfeb85947d0b5d0776be08525140a29d454e8a3b0122007c00b80ab067e2d14be083bf082e077421c844f11f2221c0e886151d862d6c574c7512aa929d6be0831f14e911be2358029003e11bc903869f0fda06a43094ac58f923eba292c341067e2d140ee86d70dce14947528f370c8a2d6c5bb87dd16fa1f247d781d715f529d65628341067e2d1436b86e706322814574843705622d8453a8b6d2bae0ec41e083b314762c843a98f370fde5d0a5b6c2b1067e2d1420b846d08d223dc47d88bb10de57ac5b686991e7203242a2c54b0f4e151279cc2b108da11a4a5187670a8615a4b574b61882e1a34af880db111621d447b95d696130ac43c7c1152c710cfe3c78f3916122d8453a842903e61b8c36b8029003e005c373802506360c8422d8323140a0afc562824b153a08bc206833f287628ec05580911cfd3ce63c78b0903ba1b5c014801f002e009418d832106464cac562824b153a08bc8038f9d078638ac51d81e10cf13cde32885249d671d9c2a54ea58cb219e268ed4af06a92d861908ac516c2036c5024b6186362ba4158868d0f1e2c2420d81dd0402223c45f82cd045e0c8c54e478f86825f020eecea503ba28ec3c786971a391e3e0ee8a3b02921e3c0a49349168a077451d8029003e11a4237802516c2175c759863710161ff45848b7d078206acade819515d2048408a8f529d6711a423786972f8d3a967528a748f1f2ddc0aa878e9d4b077451d81512f8134765bb81552f812d86234846f2f051e3e3c78b0895ab109456a41e7866a1124ae841dd8cf2079c5b0834103ba1b5c00b84690c8a1964328880b07ce2df45ad8b7715f609242d4835320112d861f08b0883cf19e40f381db2f8219e43288b770cb22d6c3228b7d0dae1b9c1a087dd0f922bee23584691fc6413482e84b10bd641fc400909283cf19e43228b7d0ca22ddc2c5865916b6281457d8b450c2a052436b86e708d2079c0c784392f8202ec10a8899109617bc3ee87c91d2612cc8264afb8cf219645ad83e50dbe1b5c00f801706360c841918a05158a2a7413480af048e025474c88070f4a536484f8ea516112b5619a83cd06e92ad62b6920084770f7c11d8376949b29745a580e31569290e5b0815314511d5e74b8273206119e676185250eae2c9c33c846b08d211bc01287510a0a34744f28b2d148653bc2e88a572e6a077c0e980dd102e3c1c7888f150bca3cda521c46b1d8614943ab8b2708d21d442828a4d06821b5c3738b350fba1f248b596c68eaf1d5c36b8a4d06822b5478d846b0dce11a43a8980109fe347450287bd0fba15a45b695e30a1a29d406e944706422b123abc6d7002e29341a08ad50eae09241f2844508be109c5218a790ea20c6c40b8afb0eea2a843f781092c45290e5268ad50eae290c75987511a3a2af45474eb3949a2b543ab844529b60f9422f842714861b5c00b8341049208bc57d80db29d63c22521c3e5088a117c21394db0dae005c1a08249003e009451f8a43063608bc4e08a49023604247ac4afb9da227144ff8751102e1f7c3f7948313b92bde3de980095ab29341a08f1b1d861b5c3738b5b15aa578c5a887dd0f9241d476897e695ab3c6c7618b5b0cfe0f9452683410dae005c52e8ad5084e092c36f801f002e0c6c1918a8b015e09a45784ad588862b52526c5251e363b0c5268b5b164e2bdc33f842515f629747598ad586422b544f68ab502122cf62ba898695f73b0c2928a4d164e2bdc21283e50dae05c4a6694db08020c8c9cf837095e338ac80e4a4d8a4a3c6c235846908de5f0433f875109fe34742b48a4d0cf22cb457893710a1a3b4459a8b3d0b16185c54ad37f0d4d293678d97c108d211ac3a884ff0ad214140418d1d07ca600440b8a9515f629342218ad9154d2936214842514992beeb8b89c095b30414bbd4aa7ae2e292254ac3e5154e110c54a895712b2457c4458add05b2480c56c4adda406274254ac67f152a1a9c4ea87d91da25582553c427084a2a9c57d8abd8ede549a54ac67f0d4e2a5479c900115f52a562128eb30fb2) (ReplayFast.packedGroup 6 0x4164743905d20be0ce401781290df21eb437687150e4e1cb482d902100131d6c10f80090f992d6e00b91db0a264e8c38882250e561bb4b5284a0938b3d843cf89c496af52140584b5180e640d405a9402969701cc99142bd8de60af49a94b4583ae17fc03e9250966b01449d34b2d850e54ca593c29d25e92c56023913895d35614a094ae395c63a1c2578e8495c7132425e904295bb17140eb937c956317148f74aa78092122a545c03300b6027a53ac13f03a6011498b4a6d8e2e47744d84a678de2238a530c6f711c529761d9970886270c4c057429980e20a649754a4d837231940cd8c6c920b4cbc48290ae94930174abd48e385ee018c4714a43aeae23da511c107178128462ba86aa8ef310e420a86810ef207fa4fac3c1156127b62c886330b9d0b4611782d093a33f4c74181b71f41272e6528c328f6b1ed44e58d3f0c3e34f24e5c6250c3635023dacc3d1882185c61f44a9af6612a2375c013251512a67018e050c36321200bc01709511b8e3329178843b0874381804129351b7e24a8f60802f2d1400b46d7a2be5f7a236d36912b1077620883c108a506be2aa9126822f105c90540178952005c76181170dd61b8c36f86d708da1a744178829080a1ed440086b1154d005e00b8117035e077478d86530c7a192430a8b2714462d5c5a8858b087206548fb87df13831a7441447758aa641b23abc27d25291ab6224882e8cf340bc84782f71edd005e00b84a9835e0772234c0912b990d7e3ab901a80533c4480582cb20b100961ed9504803f1114415401786460d7c78d86570ca6602c31e86b10d261a4434786df003e005c0128029101a0f54254811901ee27d484e8321138100a678d835f0d5a195c329980b0d2600a431e86b10d221a3c00f801708d2009433c832106361e9407e812115d24274571856b13d91ab678d86b10d261a445218a608cf33c6c1af86b10d22045c37186d71536109c3bf87aa88d712dc2688ebe86bf3c6c23586af06be009400b858301ee0c842c285690cae602c5968679149911ae3ba86ad022e11ac8298f61138b155c82d46ad822e1ab42aa85531ed51ab67b181170aba41a233cca11230d00a678d8029002e195c324818486bf0c8478d81f3230e1abca1f8017004a03e435686e306360afc00f842908b200a423683232996538c995835f08b63c6c00f80170ca64ddc74c89c5151615cc33c435f802e07cc78d8029296a078c1af86490311045e0d781dd2236045c0d781dd0b061e6c35649c1802e1b5c12386e30efe009407e84691382272c4e2876f13a1290e78d846b08d2194c31e864914ba29b45338473092a15ac8764a29a5f646124face5708d629845b38b4b148612547d249d193a227d413a90a90a423c9a4fad10b0a423d124e8d0c50a423cb208bc1af03ba1e0400b802501ee045c5968791145227d44e88add0a1a5fda514c1af03ba009400f879102361a7478d878100522924927865703522c54514819314e9292606e8a49022a5dbc9014117966a15a4012801701ee06bc0ee8f1b003e2d6c3c88653022e02b484e4b5b835e07745a2c6571e352cd60d781dd1e3627d42b5865313d92cb678d8f130d621abc70d918693832704012801701ee27d437186d713961dfc0718f3c9643093c7e84b1bac0a5f7a587c81b1cd92bee290851f1e312ba6014801f0356290c514901f16cd2b8e82297c920cd2b46a84910c942311ac2348a109597463410b4ab1afbe4584a9b4aa7adee11ac234904520a612c48324aa18cba47da547c8330e512a1e34084150fcd29e633f8a33882e1f9a50cc19b2d4527fe22294da8cf311ac2348a332a1a12c4237c4bf1d8106be0d7846f14f219e44ff8575020e10e410b915f12ae286430a86510d4e19ec5b84a1988723b0c5ab8a8f15d119e623781af0cf211ac24a8a188cf32a1c33c4a8f81065732543c4390c2a19644f688332a3528ce235846921da51148884a19906641824ddc7a11ec511be5198025003e04642378029035611ac53a8195033626ec50c81070fde3d842f58f6e94eb11ac7eb8f4f0aba041c08a8fe10f222742519ca750c2a009400f8119035e11bc01481ab146627fc2ba810708723d3c10b81931136457c58d884d12ae49d4353878122b529d62378ec3150e2a3c53a8b56951f11bc5438ec30052007c0d5802502322a3c30f8a2314eb160453a4a8f9fb63d940ca810713752a1e761801f004a0464c03913f020e27b253ec54f11d129e63228ed094eb19fc0d78a750ada105c41987e694eb10e433f8b671452187c0ca883305a9295e33f88332d0928fe8fd8452947715b43554a119c5238624eec9570a8b457cafb42698dce480a0d7ca3b035e151413489dc93f31a044c34269804a007c08c86df0dae005c190831b048e09a44fc8a7d14f2041c901920d112e226c547888b10de54940989699147d27e618d8321020e27e409996a92b9a21ac436843f22be222c5508acb2a4a481c52b8a112a6a2b8a52bc3d3154d27e64fc8f5a943f1ea474c49f984e609ec80687a91ef12796139900c93bb009400f81190a8a06bc51d8a87020e277456889e50c2a2a1c00f8017062e2ac44fc8b2d143e02bc59380951c91287e2c08f6293f319f406f95190d4d279651d8a8713ba2b443c88107062e2ac44f2886b22be5b7c93a8b0e93cb3b0c59381330262)) (q (ReplayFast.packedGroup 6 0x414158885f068a3d2294ac3b1247b089c115908788920e92835c66b16ba48cc112822707620ab483582cb210e42fe3d28e8ea10f04a43d287a920cd41ae00e8225004642fa5aec3b10cd641ac06494f7299a0ec40da80d701be0074112802306fa50b45ae9087217f39fc09181191eb12d7657c87c916b9421e113822b0d324d1410581d307f20e92835c0c9299a1b6437494f70fba1b94113822b044a405c16590870efe1a649a287a7041641ac1fc8129074a074c749466ba47a19aa4f2c4410852464a335d295217e036c06f826f0192089c11292f5079e0f4c19284470cd64afc09489e50f521e9c470907b059640424f2c227044a2794811466b84de0054114801d045602bc0ef81e525f6160497b840d2aea19aa97dc6d9002a1ba41128a5f15f253dc11787dd16ba1244ad4900ea5ef4d1421852f584de005400e80ab01be089c11292bf025202540488a21144a16043a89632a57f089c112968d1cfe1e94c0a5295a17e49269248a0d01224a52950c45d23254a56113822504de005400e80ab2d1a4a2e3cf9274a4930f3c1e98aa3155a10e4208962aa47b09bc00a801d044a089c71580af0192008c91e826f002a007411282271c5602bc011827104fe409c27d9023024a04647ad523da00a09e480884fb201a046498f50bf84de03241138015003a08940119643203a02bc27d8119217d48ce53b80db147947ee50380db141947de1949748a3df0eccbbb4feb87665bfa7dcc3bf089d20c63c888309f333ee473b8feb03863e627dcd1ef1cca06f47dc51ef837206dc75c51e5817630328eec0bb177d03de00c800f01ed461eab78214a30723e48ed967886eb0cd41e78374a2df1a2c06e93b0a2d71a14474516588721af4afc515b8ae612542b25151acd6222289fd6090aea59d289cc1950c3e0b52893c56d0fcd446e33e843910661dbc84f47958fd61e54bfd51118cae1a1a862c61f0d5142b63c0852ea153187cae750a3ae9a5d4a84fc417290e115283ed5071e32572a831c3e103d5416e24a85eea0571a742ec50019116268cb904ff78292222cb5345cf8ba6556c2e74f91a2be453279ec69f10513ce6a1c82149e6f1a4ca2e4f2d9116268cb539183103d3c9ebfb92028d0f1a4ca55433f8d0e056c19f4f1b832a5b8278cc93511313b4626289049d870e7cb0c4ebf806609cc02e95812609293695994212851029e1a58a4c814b029c052802a9d4b1fcc0d3958c9d0302f402580169caf13249f94e2980da4b6a69ec7ef24f1329601e873f25ee25b40aa939098db01e42514c3380b200bcc0c4b81a0da3dbc0938e9496fb04ac8a881fe96ef1d44407487d8fde21f25b8c67b0d512db64d089ab22be224410b89afad4e26bc8b34b678b1617ba5b0c69b26512d6ea2a864923292d5e85186a696a31cc4184839b04cd005e00b9164938b005c9aa4169802e05a24c1c0172c5d25f600b979e90d3005cb7d4263802e098a433c01726f1102e00b840a8fa7005caef478b802e4afa39ac01729311cbe00b878a82cf005c0b34727802e54b20bbc01702ed1bb600b923c8d97005c9194675802e1bb2015c017005514de26296c28a6b1c7402e86f704fa00cc29a93050a6e027c1db93b7283114de37b89728a6b1c7437b827d24590b9e1739248893f470436d8516866f474c00793ce82db0174a138a4882cb1a7c3f688288013476c28a85310a6a14dc28c93a105824ff49d181650b86171400492a1066e479402b807100e601b481090531e22416482e8fa51fae3d8410f86f9006e04e405c812501ce2184434883712fa1b2c3b8400982ca00248ed85310a6e1c9c0b6849f20a63c44743905702525f5a24fc01727fa170c8ed85130a2a14c429b867327461c44112927d1f860ce419b86ed23ca127c03c909d17022edc5de81951fb239c42688fdc82db3fdc0b2c67323b64ff49d1816502da45bc0bc836925dd05b6388816d16b641540b28e870cea476c29b8f110a62414c09484cf171919d60e281c91f4a447c81a416d82ca476c28a85310a6e19d402a93fd27424e8c388872f223e05e40b691e50e6a4154743955716c25efc81a47358cde4ff48ed8531260214dc33a953300f21cd484e8b81176e2efc314933320c51cbe9fe91db0ce64e8c3ec92ee82cb005c8ed85130a2a14c429a85370ce64ff42ce93a30682015438882250e5e219c058802b2cae06d409b833702ca4bbca1e87d31e224164aab90571f4a1bb401b8715264e4d9a433c07100de2d4403990211fae4164aab898320ad1cbe8ed867327fa1a5402a93a316ae56b4298905300da2712004d1db0a2a14c429a85370a324ff42ce93a105824e8c1a085c30b8a0024950833723ca015c038807300da40848298f1120b241747d28fd71ec2087c37c8037027202e409280e710c2219c41b898f0d9a1f32004c01727fa17142e191db0a26145429885350a6e19d433985190b3a4e8416093a30682015438882250e4e2d8493e95331f860ce419b86ed23ca1c543978079213a2d9c7468e371d1e396c7498e951d023a4437880370f5a00225b3cb6704f641f47b3855720c92d9e81590230aae3d6a5b0d0531e223a1c82b8283025209ec268903520424f4c9e58077060a554c7b04727802e4ff42e191db0a2614c429a85370ce614642ce93a105824e8c1a08711044a2d6c40090531e22) (q (ReplayFast.packedGroup 6 0x2a364e98a4b01265bc2533ca67151a3efc2628fba951b12cc25c8fbc94cf398c73084ad1cc92986bcd905520ee17ac7ed49e5834e4b424bec227045657dc10a964f15d5219e28693e88cd7064c7e9460788365ce2156c227044a3a641568a3c874b1a7cb9940c5818a0edc1d98a1a818b284c1dd8aec80c70054013822b044a0dcc1b887d9030900a6062844900c6020c014822704560e940c781071f1a084a031c0c500c60894113875305590ebe7858f0d1e2a3c447838f171e1e131c9544311802a008c07a938501f1076e1a59215038e47aa062c3d700c700a403180c50762492453b40c594ee089c00a8229003a0894011808501ea03e434c81db2c86407433587a927161e941928543088e1e7c062831083b7005401180f501f229dc113801d044a38ac1d79365155a4e241df8aa280c7089c115806303b6181c542877f88825a72303c063044e08ac22686068cd707cc4f24607864a111cb4e43af888252d20edc06300520054011808501ea07cc4f28015004603e4113801d04560894192844724a6076c8038e2b26ca02bc0d3858102324a8a0edc015004603d4113801d044a08bc0ed8e2b04e209fc0578751204d076e11380150452007411280232c8640744be87a926ca076c81b86bb208240e43518b04810b089c1128f091e1609c478640638052089c00a822500c63c24785808504ea09cc78b8e37271e1ea43cf974484631a74a78408587a2089c01480631e1608947848015003a0df453f823107b202ac5058e370126021454482590ea23c5a031c063002a008c07a860707f2080c216866b14f629fc3bf823107b229fc00a801d044a02ac1d7926f0ffe56f21d7ca0b044e0df4049808515120ebc43381c51f3e09643a88faa90cf409412c875120e10ebe1138641100a0eba3bfca7f002a00741128f9d07b202ac5058e7f02aa024c0e28a9115121934807466b803a089433588670efe39fa433c225044e401413d90110f4a2024809901b1036405a335c22710ce19ac13990270f4a202481490c32061219e113801d044a1ce4470877f87b2259a335c015003a0f64055928b1d19181e00a802301ea0f540f986e10db21ba41158325088e219a031c3d505da0c92014c66b00c6037ca52802924662a3421483248053529403180db00520324224860723261dfc5228429159a262e21c96288eff00a4a528063044a5d2c05081090192097415390148c0f5d2c71395a7054e386223dce2523250eb60ca8f4e84bb3d641658f6880c719ac53b83d70052018c54f974b014304147ae40638cd60c6453b40298cd600a453b831900522a7c082974b00c628340508aad078241ac55140a1941a387c00a80270882464c21484251482060c55181511e91018e0148a9f020a5d2c031866b14ee0ec406480a10fe61e9c3cd8f63213a3dac05483ad0aa63d82050c22704560282031c3b1044e08ac03180a188920e9a031c0290762089c031866b14ee089405080a92d35028601482270fe62afc370801d1566129c05084952041028608383b1045619ac0148a7706fa007437087f3094e028412e818f15662afc3ef964d042502861128a9f2e9604147b48f611eb2550c9594063805228343358a77044e0c8c55683c124ba2a8a014c3b10cd6032411380150452009c115822501be036c5ae8a67074e0e94031877f0052181c165840d0142160480685470252120473f847b030a13cc8fd93571f39181e06480150452009c115840d01421604833854702521204747847b030a13cc8fd8fad038e41ca014c2250192005400e80ad0c0e00a44c582cb1d1e04a483387a914c1262e1128e7f025240343d497b113164042530d7b120f6262e25f8a888eff38941658e2c88f700540138699132d028652f8a25085a10a457c83c11651018e1be866b16ba018c0508015003a02ac05686e50dc21b64374822500461d5418c877f08f6262c7ac477f803a008c08d8f6688f712ac06b86f70d7e25b48d691d708f608dc9f0921506821b9436c8015004e1ba43bf8a6103121f747d74a61803a008c240811b1ebd02863358b5d0762299c113822b074a298409483a70dc200743cd8e910aa602847434a618762089c1128a6120d21e9c811900d0f4a5ec48328a0b012614d2834c7a71d11298606b80df002a007405680ab0956089c00e8027044a1d543d39023201a419437b871d278e411445684dd20a5018e0648015003a089408081250246018c3b39015015a02ac53087a7201940563d3909c80c7005400e822500c602acc0a8e7e80c7089c00a801d044a405416590051cfe403403180ad055613e42779011201e4d748045015844e005400e8e8f2052419c05682ab00c613e4277907b20e64d748254a6781be19ac1fc9295024a048c5468227002a00741129069200a39fc80682ab015a1e9c3d090110956404c5339014a0d30b2c8344a8d819248ccae18a8ca0d3089c00a801d044a298405690bf0559298611384ab0eaa2984814907b20ce1bdc47187a1210929863d3879b204641945309068a52b111cba58441044e005400e82251eb23d6c1658f69064a4a543d3879b2f623d9c7b18f6b015a172c2a98f5f09ba3d825aed06b16b94a56223974b0f4a3da2835c22724b92d765ae80db0762089c1158a4b20d64a540e9969d252a063c20c8433088e0854ba58a45112e) (ReplayFast.packedGroup 6 0x1b644e283f90462009c00e869d249e06cc21c844d136e1a3420a8227002a08ac11283e12f9a29041b881ef0f7a20a40a480af0ff65a9c137831f11260ebc4d689fb10464cf416589c72ce22ada3fec69d089a26dc416882f0ffa29024fdcabf13f62b7cb248b6294831e8435d47fd802a009c11286570c9206143fe4a0780c60054013822b044a19244059586937b0de440583708ffb20143fe83768f0f0ee4b0244518f7a23dc7fb8376870f10d4a6195f085870eec3c342ad8cfe284207ec0fd05860ab400a801d26320e1c156926714e20ec4419845711ee268c52b87bd044e0054013822511c228f41ef8a4b030649c21c3c2ad140e26f400a801d14b202b404983b1089a089c00a82250046238473f8a3d06320c7c1ef8a45148203d44db84371c6e29c41659488858703f41568a07137a005400e880d0ea21d4c52c80ad147a025c7458ab30c5229c2156c227002a007411282ad0ea21d4c0568af114790ab650389bd002a00741128023055a02ac18c8a45063e10dc52080f5058629c433f88330052427c5278767077640f2161c015003a0ab493380ac81fb113436c80150586293c1c3845101fa20cc5388657136e1a7411883e1137a57645228a5f09225be453182ad10321ef45348a3d063e59245204a69844e005400e826f0772093c0578f292176161429090bc94c708ac11287fb0ea60dcc215832481fb26f45348a71089a26dc1f082c3149e0e1c2288a630d0a10d411582252c6e1ef41b9842b01f929a61618a4f070e11445318685086a105c46cca1508a911463ef8435082e11341129679136e292c53883b3065220cc22888f511b20e4c3f6819b14d10e1e1618a4f070e11341129679136e29c44198417086a292c1d984510cfe23f44908a1113792c2e1d986bd886a522a1c3ca630d0a0b0c5278435044a0e1c3de87c914960f84be686bd102653e430a865714d24dac538438794c61a1436c86e9070e1f741f08b0b106629c432b869d102e1e7c4144b0b8586293c21a8417103e26b447f948b0586293c21a83b9147a0c7cad28a40870f0b0c5278435089a0e1c1d883e1136e29c4419948a870f0e1c35ec8331026195c53843878586293c21a8227291643741c3914685870f641618417247a063c21c86bd04290b0e4198d3d14e103f65208417149e10d407e8a3d0772114447b89a30cae2c2a07ec3e7149e10d453186851482105c1138015044a008c32b8b4708a238ac4d094ab0d2203f4bd58a5f0ede3d1c86d90b905865afa715ca412fda1ef45a6c75310312d1e47b89a3161752a4c078a5e8c7718ec35d4ad38cfe285254fce5d07e25192548d6c508a5289652f8a252a562be2546c0db03f5299e3128b70945719fcb1b4a1591fa248450840c5818a2852506caad141a0eec5544a1595d62c2c1e08a14943f1604b084a0b89864f1a40ec58b067d0f8e36c8015004e1ba450f89b728c61f740c483e324ce0c8c2478a0b28b628ac40e8a8d15e528ae4db8015004e287ca31818928b61b6437487dd07c6499c1918a0b091e2bf45488b4d14c6025c0a892671cda39bc515881b0c2a39ac3d386ba903b055440e86271456024c04b89c294571b8400e82251cce18f42538a9e903b089c1128a890f9220747364a0b8db20054247802703121ba43ee8227044a284c5158a2114161f245338a2508e63b2486382732155299e51086e1003a1a442c193492382299c0ad8a06903b3ed41398fb687c7005400e80ab002a00741f180ad0ca62072562c48d0ba126de00a8027143e518c0c486d90dd21f745698ac5136e27dc0aa8e2a95a72b144e94acd803a009c0d54ac5a4ce1b6400a8a1f15661924247802703121ba43ee801d015a2b145698093159a1a747854ad3844a3a1472d926f1d2616a457e4ac5802a009c0c486d90dd21f745108af3169a05545624ab3802a007493380ad0dca1b8436c82270dd2089435d85831cc227145718b4715663c3c5444ab3803a008c18f87a706322acc08d8ad30ede04247b44ae395c63b9a785c69328ba07cc50f8015004e1ba4a2a86b90312265c2cd8459085e472433b4acd943e2b345154a1f8cae1aec50f8f0b002a007493380af0f52089c11288e09e1f1ea4470c8e12d1a409c139901094ff089c112901b206209d43d49082943f3c2c32b8a1f0d0e28f250fcf0b14fe2a140fc86570d76287c36c8015003a008c93383210b0639843d480af151203d4919848d221e38da53fcf0b14fe113434e8d3d28aa2a04c158e5f15213c2e1f386570db21ba43a988191e6e1f7250fcf0b143e278419189c2943f005400e826f143e499c0574a1f9e162784a4e83e5044e089450f4f0b9e1e274c78589d3076634f44ec4f0f91ea457c78783b10872089c11589d30766276410a818f210d3c3e32b8f0f20721b6400a86bb0b0639842c2903513d2123425790329e6f1a3ca554f0f87b223dc47a915f13a62764afb89fb1e1e3cdc4de4f0f91165c2ca2989f69e1710e4784c41d089d3a464d1888b083a3a4274cce610d653a46b88917d214d3986370801d0b0a470272fc329234138ae3e48e2a9cbb52548bd81dc9c5706d400e80270d3a34f4a7881a92e963e6c7a5819313b204145644b5d8d1e19243594aed8872113a566ca13140e286c3e48feb1a7a285254fce631cc239742588e69101a201c72f834d1cd9)))) (q (q (ReplayFast.packedGroup 6 0x45a4044823705920b14a11855320be01e4925416d82022a0c74a805d09a204a49fd816c950709d438e86f700da0124541905f096e404c27990771d42257c81f84a5272a3f947d8813f11593a8683b827520be12dc2b480a91d4240fc0ec860f2f36425c35d86a31a81404e02480af015a0a9c81f8ea120ee489c90d92db200b424c7f289931f613a8613a871d094a4e548084a83809201b413a871d0dee559c26e908f015e02b454182a7211240fca47900520ee13349ca8ea120233ec40e98fe4a00b137431c8c6c9fef13247f5c80d20ed3ef640390929f771e5c8444a75a7564eb4849880720ed01ae392806b14ea22bc4879305225e48e27dbc2831d293b0e3a2908f207e3b0c77ac4e709f21dd482f4ec384fe4064ad9908909561d148478291108213bcc0e93a12bca41b478f82c112da148c4bb8b6c908341dc13784ab209e3bd482f871b1f6a40bc3a2908f108240fc13f90192b664224af2896d12d646b490f890100d23ec45b08fe490831d14847871b108201147d889011206487c034855d1fca3dbc1838ec290834e4c9cd81b503be3f9442085a51f613ed638d826f04ea09e480c903f008e56cc05a939b2112424c7f285a300d2210448781bb235a3ec401d83671e3e0b849cc4ef58956138c8368fb5205e1c7413a8279203240fcad980b521123bd48494fb58e8a1cdc84793251f5f155c7b74f8d9f1a3e7e38d9155242225ac7d8921f1f372d840348fe49f1b1bd4153829d052240fc80c902f15be4eb49098fe51f6229d44b64f6b920a1d5c78f8f4b9d023ec27a3c07500f25e6a794c1c5037e3ec47408fe49e1f1fa419e83a88ec31a2428686628a67003c25140c1818214cc3b04f0b83e61a7c2c8853f2a2108ce409823310313b9e246848f0a7214c4764c5b70ced0da61b493b89d3319dc2fd86af0cb53a4e01a84c925e538be02393c89507148c37e82351c5e2a0a736c78d24e9399e3ec96c723053976328927507b21fbc3c4878d10d2204a715c41511ea23dc8af888b229a06ec0fe4af388222bca56fc06715bd098e1e88262872310ec1c849c58aea271250fc695143d2d9e30b8b6693eb10444fa493d807e24f25bcc28322012db637892c496c7130ca2249b18e2e26c24f2c3d913c92d8602293e6962b18cc5b04831889620c24f6c68f13d90a6627e829883cf0f440f34295852a4ba2205c40308151c1e3838b148eef1ddcb0b4b4789c64c6a43ac41f10e92c0621d95b4871710ec1c548c991fa232257ec6952bb52be602e9426873310ec1cc43ed87da56e223cc03f08f10cee0fa833a95e710d48c44ae3883645f256fc2792b3d098e223826282d310b40b44abf87da5c6a55bc4212bd52a4613e942a950f10f4b494a7192ae457cb974a69867a1eea531c17301e524ae21c95a49197104cb2e465f888a53e22b1c4370cbe158c465892b07de57f252fd679274223e251fca3f0d51296621c97ac949f59ac4ab440d845208ac222840c9497066c7f34a458336185cb514a4188725c34afb4a378fbe47ba512d191205d0e062ba843523fd049620a8439150e11540928380942710540ad981093f715d4b5749c5821227e24dbca4f01b62aa24d9c41b2b7d25f62cd94488a37116c7ae43afabf204148c64253871a3d6a10dc41508aa23d447b915f111607fc3408ae52bf228020d4c4150d1607f20ccc4230cfe60441a99636818b062c2ce806301fa2c1406281a912ae25648af888b1346453c52b81490f7a0ebc58081992fbe284a0ccc9b3043606d421c8217229a01840cc89ae83530314419859d0a3606a43de87f704a6295a28dc227002a009c0a48183229e0f6444489e522be2c0421c844912f906a606288330d0210540d481ff1112224c8af89ad075e55c458095cf21521aac30e8a1315e6583457c914d0a36178447641a9818a20cc20a81a91112224c8af89ad075e2c0485489b714250ebe2c886372da21fcc33291970c1906a606288330b3a10548a78253035255c2129c9b3044e086c4d0915f04a606d41ec89e5160210e410b914d00c206645b642539342457c4d68833142627140dc914c83531a041d78a1321522c04b90869503522892062c8330d0210542268aeb086a094c062963708aa427cc0887bd11ee23f40a4888b134624848b383af875e26dc5804253886a20cc340841515225c2443893b10f7a23dc47e87670192222c490914f029227ec57c869504a612048008af31602281e30e95ce93f710d48b789d2936f1a04ae7861d0d562bccb48960d15f10ebe34097210d2a2be40d4c5230d55062e0d486d90dd21f7407e83af03162bf420a84390ffb1b1422a418b804e00540c5822524e10ebe0d4806301fa2c14b9d8b7283531b6437487dd00c603f40d4883316f22c145b987c90b163fac19f8b1d0c2a186c3f7881307b228da0d4c83300c603f45828b730f92481c7f58b1c80c70ebc31e844d136e06a44fd806307f21ff20d4ca0713f60ebc22689b707a21a6c00e80270352183430786671d31281e3f683ae88a31a3420a845508a258da4fdc3af0c7e1a6c35d86b71cc2199cab549e98f4e0baa4e2c41511fe54da3fdc22b044a4b8a1d7c44d136e1ff41fc83af0cae281a1d7d80f2df203f43fe801d0dc246d493386e1301e1ba437286d9138a005400e83af015a2acc57189e8875f1b84c0786e90dca) (q (ReplayFast.packedGroup 6 0x1c248444037806238c4aca9089006e0b041658f1f12d214f4368940b2b1e47242df85fb094d00deaca90890132420413a8fb1007a093404488a1114a45a44bc82570f42423c33c8b6d20221464368848c801300c404c90811f6238c402a871105364e7c1238f1f058200dc0ed84ab27fa476c2df851914da3a5413d84bf20be00242fd8c6d1ede3f0c09180b91fca551442b80e694db12ac1e54a4d80e641b425b905e83b70a6c01880992102076c13d8e9509e60f2e0f280b283b70154388829b273e3c7c9ff9093006202648408fb103b63a54187c4f3251d076e379805d006e1d0412c896b12e20df48b4885b04ae027c1d182ed036a06dc7b7965b1fc900c604c90811f6238c483b830f1d2a134c1e5905f03b640fc3af8031203201549ff8b2d212640bc379827b260d00c604c90810796417c0ed903f0ebe41dc1878e9509a63ec437b828100624c1c8174031813242041878e9505021bdc1e5905f03b640fc3af8fb120ee0714269803123560a3c7f281e918724f3402d84d7060e266e5c093f88ebf1c7438b902f211e01fc2a6c28f22ed076e1e5905f0132420483b830f1d2a134c7d882830a9a406429a939503b640bc38b837d211e0c244ca454d8132420483b830f1d2a0a0c1e5905f09a63ec47188b2d205e4d7c2a643cb9f6241dc1878e950132420426983cb207e1bc6141935f22510f2e04c90810e363ec483b830f1d2a071426980311c620f2c80c805527fe424c37985a713364e7413d8fe5205e01ec9e943cb838a56ba187d077061e4064378905f0132420438d83cb0dee3ec43af8977207e4a9c04c90810e360124034939b1fc925de13f93948ebf09bc1539395207d1bc683b830f20320f2c04c90811f621bc41378291054e40bc9cb903e8de3012426e8073015d1b268dc902e8797012404c90811f6212ac25d84cd20be41b4039954f168e4224057908f04de0a9c81f8a6d24290c3e83b809921020c3c25d84cd20be2c9c836430fa0ee0c3c82f8b2709ba4072187d5b321121c4414e939f1e3e405402482490682091c160809921021bc47d8871b202e41b4187903f016a424c2d386c926250c3e38d86f1038e1cec4b6896b12de25dc8b488e50ee24b142aa875f211e3dbc187902f04f24acc1e5837f082e293280ed5b300921c4414e8249273e4ff48ed86950a921f64be850178132420438d8711053a4e7c78f80491f6213bc7fe8ef3015e3dbc817806f043e4c247f250158a32148c8ed84ef20d9404e1878e1ca023135c94150058b864ff243cd1b920bd026604c90970f4a201c844881b212504862aa905e813304847b7809910f23a52541cf6f10f356b443c4099824202643d48f6f20da1554541409982423dbc04c8fe500fa21e27a3c29f1c531e7412ac55d211d02667d89077038a00c40908f6f00b2020c0c781e91c5209bc1548293207e40bc12a8c3301323c7c9f68b809c53020c83b8161203238a4817808104e6136c61c87a9099e41b2714cf6f00fe21e63d4830ba0be0a7e2aa906c82c3003c83b8f6f2c3e3c7c09181610c1e5e6c5c94161ac3e532c24984db279e1ea49fe800923e504867d8812100ea01b403c80771fca3a5482f902f036e04e4018834b2032058483b8f47097a4014915923882c3003c14f932d06824ebc16094cb211213c495693fd23b61e7c849859d0a32423c37c8161258a25e443c41219c52406402a812120ee13c49fe85c321260a7ca6582a5a112206c84b41219c6238a480c91e120be4fac81780551f620a9474a8031038a12f414f94cb2c3e4ebc8448f1f0582401442a88630f5241b409485530a46423c073830b016e0482802d61f1e3e01747f5c09b0252267a152c61500aa0a9427a80b10e0e4ff41f087d9102538a6714830d205d3eee404903e9c530b244cfc7a920d922d67f5903e869705b474a827300661c14007807500f23f9482f956920ee13c495892ad091e3ec4849859d036e04e443d42c9820242040b68e9504e60b24154903f069612ac25c84cf20be41dc4cf941d256217fc2ed908f1f624a1c7f2434b820242040b68e9505920aa481f88b504e600cc02e809f10aa214c8eb93e121260d2c7d8916d09b6417c8b980bd1c510d2e080908105920aa481f816d1d2a00cc02e8273116a027c42a91d7069608dc37e8a898f4a4222541d1e120bd22d60e481c320ee4ac47d842c9820242040b68e9504e601741648a8309b6417c54485db2472245445a885d285242bc1768ea1a4963c7a544c101210205b474a827300662a0c26d905f09e241dcab48fe505922a247d8805d1d42214c04f81b524a13a86080908102da3a5413980331506136c82f84f120ee55a47f282c922e64b0405e81b51c53154c78f908f2a7e3eea544c101210205b474a8273006641dcab48fe500ba052498181c510aa214ca1b91d70bb655749609093101207c2541c101210205b474a827305922edc54481291e3e013c05e91d900550b2625584b9099e417c83b941d133e4a34958880d211e176c7f28fb1250e40fa0b6c06d303d04060b68f1f009e040474a806d059212ac26680af20ee0a9c913921b1c52401481f42c980da013c13a871d0dee1cfc4b6896b23ae45a49e2905f09ba02bc05682a7207e48549df9010820305b478f80bd254a422413a86f7020200cc268957726b625b44b582ed23ae) (ReplayFast.packedGroup 6 0xa2488f41e38012014c71881e305060a0481f93d32031078e01c905f00620924847830922ee1534143903f2032078c83b84eb20da15547b7940702523a82124c03920be1c6c01884ab0012014c718824920ee078c81f93d3203209647f281bf00d248ac5454259a98e0022124c03109d61dd20f1c009039256bc80c8711050e4e7cac88f1f211200bc8644039844e00c425580091c62136426b907720da00e48478717165a40641408033270625c442d98171ede0c1c9e6828f207e07248d894251fca05e67408f1e807300e41379176807300e42a6903e807300c426c9077044e12ac0048e3103922cb41849019132a1bdc019837d285a424c3cd90892a7e1afc78f896d12e2475c42d823723620d047f2813f282100c6004805322da424c379803103c6096401c8e9502f2406401993e123ae25b4124948f211226c484782bd24b6417c03f8944857b134c25f84d120ee417c884906c849305e480c81e3001245b4849803100723a5401993e123ae25b4453898f069a16742e282bd09a641da0bcc00922da078c1d8873927fa171440a403984b2002402980710072406438893fd051609240bc80b080730b7c83b825903c600c4004916d21260c3c004916d21264f8401c93391e3d0c3e8eb896d12ba21e216fc259261e002212cc00922da424c0f186f3205e0b7c2e293fd20320c3c56f85351fca3a540e98258861f002416f85c527fa406481781e3006245b4849830f1d2a12fc019905f27c22d144508fe522d24b1a187d02f00120b7c2e281e303c209647f292c7115e475c187425980a6123c36c813f00de0964015430f80120b7c0f085c527fa4064029948f2112479c01882351e3e02b429e8a4c85bf078c1d88739001245b440a41e3801240fc0f19019049b0a6c04c41e3a07e09340f1828f205d096602991e724c603fa0f1d03f05be0934018800922da424c379871d054e3a54019805d03c641dca0c825912da25ac4b891d722d2216c044823704ae027c1a3835108760ac40df935883c709341538e9500ba1c7416f80310012014c71881e30b8a479ca47908906ca0c3c29e85310a72050c09f8f1f1d323f9411a953f20be4d3c45042df849a002471882a71d2a134c25f84d120ee417c83681e30b8a0c3c8f381430a6214e474c424d85be40bc1268e95001245b484980530b860c4c2e2948f05490c4e018800920ee0c4ca638fe48b8706d4ad783d925aa417a16fc24d1d2a00cc018800922da424c379805d05be06d40f1907709a64a5ca0c42df801245b439c880f05be093474a800900a638c42e291e7091e1b442e184bf09a2417c83693f7094d170e00480530b8a523c84491e7049a3a5402e871d006238c461c8365061e14f4298853902863c7c74c823520be22849a7813f1fc90d9674a805d0e3a00cc018800922da424c379906d0202266a16fc24d1d2a00c4004801b05be417c03c807d1fca0c4c83b830f20da2e04beb431389a606fc61c430f80a6171455891e7030a0d9429e853904150b7e00d805d0e3a00cc018800922da424c37984bf18720c3c83682df1ede01d47f281bf269e41dc450941715610b7e2ae87a1211d093600481df016500c6004826f006240fc04c9019050209d474a8295205d0266388911e806309bc0048053050609fc13c8e95203240bc717871127fa05e41244009813242040188009207e1bc4126826f050609fc13c8e95203240bc02492271c5e1c449fe8247049201c416f831328ea5862126c24d20be1bc42fd8fe50e12002481f809921023ec42e190932ca2264c74a902f00924cfa2e1c6f1049a417c004903f006202648408fb1244e170c74a93fd097e44a445190188de3093482f8009207e00c404c90811f6212ac27986f11d2917ee2fd87098062026484086f70de6406480290928bf7002481f809921023ec4126905f0062594474a804924350936004903f006202648408fb11c6213641269019165a4ff481785c32126264c2dfcfc31fc909361268009207e02648408fb10dee485413f873c849b002481f8031013242047d88e310e361c7438b905f205e423c26c8b2d280226943a2830920323f942ed8e95132a485402d81b702720df4acd40098132420400480378e361d7c82f40099c620024817828f006e406402a871127a22cb49e9824720be01dc16b8f6f02372d4412a4037801240bc147803102363a5404c9081050200da08dc04909e607949e44037806200dc4059092806f0024817828f006202648408fb12aba228443f8037023629b474a411b89560a3c25f905f23564b544d2953d1fc900de7d8955d23ae25b404c93832101002604c90811f62002480c8275006e093474a805d0b7e0044007804f1e3e17ec849955d114222a48b4885b04ae0e8c176811b1edd17ee40580308b7f002480c8099210209d401b824d1d2a017401885bf1e3e17ec849870d0b86123c26c84eb20be41b42a9855515f242ba2fdc099210209d437b85fb1f6116fe00490190132420413a80370dee3ec42df90930bf7477caae45bf81324204018870d0b861244247853d09b241b482f830f82025682126c30f006100de0049019006200dc74a81db854e29b201bc4ab0132420413a824d0062017425f84d120be41b401b8011001e013caa38f1f03b622848b4825705da046c33c41db80623ec4aae82352126))) (q (ReplayFast.packedGroup 6 0x417c3d4906d17023dac00a8acd262e176c487923880eb002481782770002413c01a84b30992417c83b928d1fca201c0de8385285a424a004c2930f5200247d88001209e01d474a906d098a0404043903f1522406407f803f061a587c7b78f1f00b202e4290809b10aa46b4431922101ca1b0c23c4101861a2e02043c0751d2a021c7f2805b0002413c26280ff00123ec401f809b10aa46b49a8816081ff01d474a80091f62070c0db903f010e3f9203ac30d1ede01c403a92d720bd01d62ae80318e8a423a004c0090bb600c474a8299266a41dca1a979a806304048368001209e38c40418035098a01d47f2805b006240641518b35281e40fc03b9093037a2e0437f809b10aa46b4910851f0a4242249e18f1e806301d47f2810120da00c4090903e8063000482784c5236221548d6853721121e5c8478557006101d600485db0e5a01ec03a91b520bd01d6718807b166a4064043903f0e5a423407f813f0002413c080906d098a00d404182270926017c7688f6b1e3e3dbc5c0804b00ea0274280885503ae4c5a080c009020213dc270907720be5e6c03d830d255e048e12a8f6e8203040483b880721261e8c152410182463a54000904f0012176c4d2905f09661cb43d19089044e38c4bcd808700f6423481f8b35020203fc0e490191ede54fc0bc41238012176c14c84fb266a41dc203979a80130024091816d1d2a13ec14a416d8002413c0438fe502da241c8e3880d101241dc84984c9037e168c316416d8002413c406880920ee4adc8494123a0da00240918e95052a13a482f90132b410586404909282470024151901920da0486000904f098a01040438fe5101a425c40490770d46424c0df932080eb41b40938001209e13145db40098002413c81f80091d2a01d41868f6f024641b45c084c5024203fc5db4121a79a0482091c30d1ede01d4080ce2910f101d60048e95207e12ac03a905f09ca13849e6907701fe0c34000904f1d2a07248368b811cae21648e390970d4618ba03ac0091d2a40fc396849300ea3e148468f6f1fca06f414f84f703de183c08a8c6080eb0c3403a8f6e81ff38c413e901900a24ebc996830506c20ad203ac55d0612423a01cd06d2b42417a004c00909f613a483680ff20bd00c61868f6e801301149a34001801242040008e9502da2a0a004c0310072417c03a90190012244c4b886f709561c6c39d40098202000474a803109e641dc255803920be1c6c7cd8008820301d480c80011d2a00c4277906d0072417c2aa8f6f02020a4481740758062000474a800900ea424c2e6937529fe0dbca0791590152061a03ac031095600e482f871b00023a54279907700ea3f94034891312e24c4a03ac0011d2a00c4277906d0072417c718806f00ea40bc14593a50e62387203ac0011d2a00c4004813f03a601d484986f300de12ac01c905f115a09bc13c8099207d01d62e691cc8073000474a95ad09ba00c48404001800242040918fe50072417c03e91e080730024000908100724064151903f1c62014c0918fe527aa40bc13b813f256241dc0e48225097a05847b780751d023c7c0179425286e214c2ed916925660df40d9416180023d1c84041238012000484092b120ee00e480c82a3207e07240418e31031e07bc091905f130a40bc59a828d00ee0582091c00900024204958803920320a8c041818f03de41dc81f81c90e0a014c26d91e127ca4f3c8b6848f003640bc849859d04ee0f241a0925722b2060a01cc001210200e482f84db27ca40bc091834b23a1048e7b780012102267c0048001210200e482f93e5205e09cc01992b120ee133c9ec879f211d00e60009081007209cc09140398002420401c8123a05e0c347a38f6e81ff0c34ad040398012000484092b120ee12f401980532ad21c947f2803920da4fb42768f1f21121bf411a82cb2a7e228475f9231036a45a41be812328523dbc176965a807300cc004800121024ac483b95691fca15547b7807505910006004803109560004817803920be1c6c07f937521260614275907703c6406414095af12ba07240df896b207e3f9490f807b073e558c8f441e3801203fc018818509d641dc000902f0072417c38d84ab0e22078c124940900f640fc2ce91351fc90616126906c81ff0004817803920be03fc0c2906c849b0004817803920be06162aa8f6f00ee078a07fc03109560024275853d0a7641dc78f9089030a4064140953f036a06fc07f8fe4830b14e429e803109d6120c2408001205e020c004805303c6092400d807b03de265c0c2400180620a1c24180010012093412c9018849b093442d897104f61c7401884ab27050a1e126885b12e209ec01884ab00124dd48509092849b017413d80310956020c004824d20321bdc0198a49013e06d414384eb09ae41dc82f81bf1fca04fc07f9375212625744b588ad22d201d4985936c81ff04fc02984810a7a14e44cb80fe850f41b40808b80849b0004126800884b30a6c88f400184f600c42558009207e14d480c8225050e096478f82e124ae53fc84986f315be3f9474080010a7a5024a3080fa80033dbc255808320da2e042aa800120be072426c9076850f1c7401884ab0012214c42d916912e24b1c9a98fe5212604fc9ba94ff22b242d212cc02f00ba12ac857954b04b100e603f803884b341b427590768493) (q (ReplayFast.packedGroup 6 0x4204000904f006a25b48d695970a3202c478f897110b6021c0348fcb016e25ac8b487a12372039205bce3100f24a0c05e86e10946161c24f8f291dd641da058c00921020004827896d235a00ec96790890f4e41b204dc0870002413c00b8e95006a0024840805f072e455483b897110b602742e0906d1016425c849881b0f4e4222043d03f0002413c00b8e95001242040448971010e417c42d8b791fca3f0c40b40898002413c00490810dea496c3a0806b20bd021e1cb890880d70024840871d0d9101a602e805b205e46ac7f24037801200dc840401780d201ac82f8017205e0a440439077001242040008f9f209d021e0049081002e40bc035905f1de64064148871b00e24bac7d8808712ee40fa043c017205e0a441e54069801242041378087203209fc81f8069079641da034c017205e00248408087203209fc81f82951f6201ac82f871b0002413c4808903243e01a47f281d923e1021e00b8ef3205d01ae3648017802e4064004908100d609e481f826f0002413c858928f20be3ed483b406b80d6422400b8075ab664062035c017203201ac82f829d216101ae000904f0012420438e86f50e7e25b48d6803b1e3e25ac8b48017203250a49e28f6f02120a745db40178012420413a806b12da005a035c009210209d4000904f0082475c04491ad2b2e01ac3b7908880d7002484082750e3a000482786f50f361e9c847906d0b96238c78f92911edd005e0009599209d002600b8e95010e02c47d8800903be02cc00b8e9501623ec4022800903be257c7b784fb09d20c2a004c0b11f62026c80c8075002e3a54004902f0002413c81f827101fe41dc05b84e920be12940358fe4816f026c80c8009205e40fc13880b11f6201d404380171d2a101c05b40ff81364064004902f207e09c400b8e9501623ec40228075010e13f494980b7a7b63f92058c009205e026c80c80750002413c058903f04e229d2058c809212e424c40d8a888137026c83b880d002e3a5404d907727823f940588fb102720004827803f00ea40fc0dc834f1f7902c600b8e95013641dc27e808710c9026e00b8e95010e4e3482f804700ea00248178001209e026c15180b51f62424c9a88903243e48e49cd979a8137026c30a80171d2a021c9c6905f00ea00248178001209e40fc05885db0c1e48e448891c7016e2d847d840b78b4a3e2a058c0171d2a13ec0588fb1207e071c8368001209e169401f80171d2a01d4b0f95b315f618c43519096816340fc004902f002e3a54043938d20be1c9403a8001209e503c84985a3226a50d47f2409b8c2a002481780171d2a4e3482f87250e0e0d0403a8001209e026c0378fe52f36183c034890f10ee4b947d882a3207e0eac1c28de48137005c74a8047010e02ba03ac087002e3a54000904f095601d483b84af25da417a043c01705563a5203ac4ab002e3a5403a9019008e021c82f80730e565fa40584087802e3a5403a9019008e12ac000904f095a41b43ce8ffd024501d6406903f0956005c74a8009205e0004827822d04e201d482f84ad20da201c059898d21260ddc3288fb1069a4b7a03ac001209e0104004902f04e2005c74a8073251a4bac4038fe51f62424c0dc81390b5221ea00bc001209e005c81f8ff70f3e423c3d290890eb6000482786fb001240bc38f8075002e40fc02e8035043e118404382a3203209cc04d90930b464adc74991a31206242c0df916912c6212412b93050f5e08dc17a975711b647da04dc0171f75021e004902f00ea000482787a521121bec7d8941300ba2ba4139901912162174b0f8f1f001240bc02e8001209e00d403a81c51fd501d645a8017801240bc02e8001209e00d413b80752032021c00b88af116646b442d89132a96027c83b81b5038606f47d88fe5027e4a342e3905f212648e437f922125761434341859f1451021e000904f098a267a00bc009205e09dc02e8001209e00d400b89031216487c42e954b013e41dc0da81bd010e3f94946905f2472176c960401780ea4064000904f006a005c82f809b1fca4a3403e907723a64adc8369093016e1bec8448e7d06de3ec490b961f0a423c7a05bc001209e48849d4851f0a423ec484482e91e3d026e03a9019001240bc13b8001209e4efc38f908f0f2e422401d961f1e3d005e004902f04ee0174000904f006a254ca1492b31fca0bb41be8017122a217404f81b52cb6021e004902f04ee01743cf80e4802f0024817827725660dfca14895300ea406491c8a8900ba00048278035043e1bec23e92210b161a0c2868017125a2154425954b0be1005e2868fe5044a000482784610b1611d4341892d109617c49d48fb101fe014441d80b7021e005c7b74075801240bc13b805d0002413c01a870300ea1d5c7d8808710aa214c8d691d722d2487c9f195ab243a08dc9f0868306860d2404d906d02024f5c82f9429256648e415883830b16143494441018582000482793e30a3256ac90f9169001240bc381821f08c23dbc0728799211200ec162876b1e3e563c8e9905f0e4a50a491c896305e6162c47887b081ff163409e95c681cb40bc847867927b9026e000904f27c61464004902f00ba00d448285371e3e4224025879705ce423c9ec8f6e810f0024817805d0002413c03a87571f6209dc01a80832a9646c404f809d20ee3f940da813f251a) (ReplayFast.packedGroup 6 0x58aa020c19b1e9d009e01880411566011c0318693008200c400a801d004e499c31e8649015a06ac4cb923f009601345a98093020e3922026c19521f1012e00e86e1094e28845178495020e3d82023c0410062011c50d8015003a009c933863d015a2c8c59c81ab01265aaa023c041156600c2020c3e329d2018c52980310db2005411286572cf2499c35d8b31091e2c8c2c187a91cc22ca4b7c847301ba3ccc79a84bb1e6100ee0f98429081900e69508084806f051433b40359c3e464a018c227045600c418d8323064227344e189c7006e00e44e9822f006a1dfc4ec40398062109454d803780620c844e383231386116c22e8037045e0f744e94037844a11ea01ac227044a093c1da90988063278401a89cd06320c5c01d8037106600c201bc9c71386005400e8225006e02ac01c803f885a05c418894cc807700d44e68319138627841138015003a08940318a01106600dc05580af0ea200ec0c583e12c860ee470989d88077007400a8035139a0c644e1831713c2018c5008833006e02ac4e382252cf200e6bb489d2806f089c112835e806b278421b8417002a008c01a8037007203e401d966d08a900ee41994b7140100e601a81f30dd21b6437282ed0dc25b54113831f085e270c08a8f5b049e464c22489d8806f10dc01b89f10d1200ec4e39157007e28043b380388077446c3b78a01253200ea01fc229044a10bc17540378dd21b6437282ed0dc25b5421b869922b2082c4e3842d00761d9c01b81151ded00ee1f18a010cfe00e6419909e806f1ba436c86e505da1b84b6a8225022a097201ac43705da105c07e80630d1a28044198a7904361154c089637213e482c2b480c90d8a05243de87670a4618544fb97d123e627c2018c231140100b69d080510ba9005ea4094e11051002609c8061106d0006000904f0012420400b84ab0962130c265905f20da3a5401691b9164e2892016c00921020004827801709963a54261906d0962417c0168b27203100b6016903f002e12ac000904f00124204258905f00d6132c74a8073098e41dc8dc902f25b63ec490a88a122d24efc2df402d80124204000904f002e132c74a84c703b641da00bc009210200e49af8009000200b400b803b0a12140c836904f1d2a00d401c9081302e3dbc03c803700ba40bc39b8030806f002400b8001005a00ec28185091d2a00dc81f904f21022de47f285ff006a00e483698171ede027c85781b503863c7c5668f4a806f002400b8001005a00ec281906d209e3a5401a8039210200dc034803f12da25c48d6885b2b2e43a4967809d0a32422478f80bd170100fe0048001006e413c01c92dd210100ee000904f0072002484086f50076417c38d919d005a3a5401d905f00be00e4000904f006a00fc04f809d001242041cb871b002e14142b486f521ae565c341874112d62424286921f207e55642c588ed125a255c42586a70be212640db902f22820a3c32980bb0f92347a01fc009210200ec82f871b0002413c01c953880770004827802d1d2a00e400b80092102137c83b803b0e2e1d7c847903f039255fc7b7805921ed00ee000904f0072002484086f5245a005c26f90770012420401c802d1d2a00ec7b78079007e010478f9425039206fc81f8fe5235640bc9b682ed023901060168e95001242049fa924b268240ba01fc001209e00e40049539210100ee00b84df20ee002484080390002413c0168e95006a184484986f50076435c2ce8973005a3a5401c800921020004827805925363ec41d18fcb1e3e06d40e481bf009640fc9558fe4807700e400490810002466c827403180b646d42ff8fe4805b00e4000904f0012420437a8047211200ec836851f00621cfc505954d12da25ac016803f00823c7c8d691691f624064170847729fe0a749cc909316c20d9c2d18fe5207e41dc96381e1272640ba018c00921021c7438b8031205d011e023879b211d011e000904f2b66406401c800921021c5c01d906d2a9a3c7c9488fae807700e400b80092102000482784f909c641dc7c6905e807300e4844804700763a52023c047205e09bc00490811c620a0c140903f0112406201dc0392112005c01d908f001242040008ef51081011e0048047210100ee0049081007640bc023c27b04ea01d474a403b84de00248408e3100ee02243a2901905023a5201cc01700020024840803b205e09ec13a82791d2a406481f8841008e079427384f912be00e201dc0170002413c00490810dea01dc01d803720320a0474a884100e207944b384f91e3e0e74836403b802e01dc1378001209e002484086f51c6200ec8bb908f0e2e4f4c026920f1e3d01de0049081207e3b0c7db403b84de00248408e310032003c03b807100fe3dbc74a905f050640fc9e8803b05ae046a01dd3d10486091c1ae86d10da6472c13382bf0735005e000904f0012420437a8e31002e3a5401a808704de0a0c13d8281207e40bc80c80370112422439d896d235a565c01d85191e3e0134170958f27a5022638582e329960914008800f06c60d7413591cb0db60afc1cd8264810f022404d905f010e000482780171d2a00d4004908112da25c48d6885b2b2e14640588f1f016e41b44a1981721123dbca0e908f0e2e02f6000904f0012420437a806921a20b9c7e59019009632947d840b7802e3a5404d905f0012)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x235c2f785ed07120d62115c46108ce119433d822a83a3074c14e8a390cfe119c231846503a21f7c97e41d183a628e4ade8a0f137210fc084857503a10aa6233846527010a7e214946c853b065414f829c854f0fb41c942a58ede14b2151c67f10661aa214fc67f03c50a760e9819502ee24fc44f8a03020e084a14dc06925990a2e158812284c7093c1ca41d383a614bc3c0828b04c6119c231846522d6249c2af42958b065272145c2630d0a0a2c933829516aa15a435d86150536074a14ac56925ce1a442b486bb0c2a074c14a829ba0561f7c1234295851615ac5b241d384c61a1414581d31676499c592861903c6066c14a429988ca23b2131c1d304c62ccc324826303a63cdc59942959a7a2c32131d46304c5091e2338463048d098e29782630f425272131ca2d0516499c5a78263052629943468b6f1a7a2c5c0cb81e2852710a481584450d0e201422f42918d5e1a4c9a4943f03e614bc06085b8851718f4145428fa386157a146c43f0435060e233846308ca041c0c1428b8cbe1a6c0e9828d0cbe1a6c35b868903a6499c592869314aa278c2bc828a851b5764595428b88c2119479f4289871a4a12143c51300cd09f64dc843d04a909c6b53868d26c5078e233846303c509ae78594f680e301c401584870ba108a60cd95f723ea17ba0e9c1d304d61854a5b86570c7a289c1148b6484d7603c0e989f324ce074c5a48267887215cc12a42658942128c368800f091908d624689ec83a71a74a78926703a608d4343426384c6189c3108b6e84c728b430c8a30848b1284a35824483a710e40e982630af20952131c439139e15ac10d41d393d6074c52d42598872095212bc48b0912003c9d94255820e0742126c7df24f109263ef85ec848f0484a0642458f1a270211ac6570d3a53c4344863d0c2a499c9278439046a28c450b819b033108d621c822916aa2b8458c89fd0af208d408281932c6a245a11ac46108c6024c26a422ba77616b2114c17723ea5f7a113c5330915089620a83c125fe519a10dc11503a1082e32994aa83a715bc0e941fb866a0f3ca694119890204643de9645214a1d9cc14920883c7048449d85ee83c326a448f852c83b71d9cb2241d388c21194b00868b28ad07462318465238a085a0e4d14900cd066623384650cc6227c10a418b8b2a03ac07780730055061620a9670830751044774179a8be24b20bbc46708c606542f7416d81220f0c0e841698b6219742da41678e662d2a0b0c109086e15d42b191ff14220fbca588956827b1ef4bf640f985ba03e2091c43b29710486232846711d1046eb5881fa80b31204327869502e653bc02c93430b2a164c03580eb013e1d2428441198d2a1fdc8b8814913564c349a1410f8ea216042844101a92a26ac4908a6681ff143410b889711362474437884d0a4e04b4259856081fb20cc8b240e5882e10e41dd838b2c0503168f28dcc817b00ac0c1818901d25e1205bc42f041502c605880b7184e056c64340b782a2055467940b199a231a40a98dca81570d4c05540ad8f5a1f8a055d237046d005600a8e5c814b0054740409f802a029204ec01502d1026e00a8868811300541314087802a1f4a042c0150f1501de00a873480eb00543974071802a059a035c0150e4d01a600a817680cf005433a402b802a00aa031c0672569015602a836880bf1434aff4059943e19ccb7440518b0a1aea025c43d089e4584902403faa0200fc86c82731dd900fe14082751d6100ee12e8ef6807313f435d403588222902019c0e3129254ba018d10d15a244cc2658ee480531a6c31e95d8804720cc53c401d8d1e161432386b2802b0074190831b00621b9437086d9044e005437480232daa00cc014803501ea00e44db96252b0500e670d803908b6021201ac031003a1ba436c86e506361b84b6a80330852041c11382251eb63d6401a82710a3500ce1908323063629ec53b82b1084204140148a8107162224af8803b1479009e33f9473292900760138031006600fc594857b044e00741128023020e04647b187a90f4e58c47b48a850ede0c7c556403f8066009c01886e1003a008c08c8575020e3d8c3d0858102ca2c8c25386df167100ce013867f0062089420b8833203600cc18f8317007e03f40258a7b086e58dc0cc98110f7a03140a487fa8097009c419803114fe011e2ba906e807f20ccab684170cfe10bc8c9843311b100ce0138833082e19fc01880290066011c1c082252036089c00a801d15022aa4117835f15d600fc05540479066005401180fd01ea04947904033806200a411280271066406c1139031002a008c02380fd01ea3c844db84350332031401983b108a1011e18c80310052089401388332036089c818956d082e19fc023804b00660ec40288ac715d610dc15891ed06fe4892028c015045200741158225004610b44c1837308665e72019c26f20820a9c1548e97210600cc38e86f72d11012e551803f141a583a023c319006200a411280271066406c33f804707660d34bd18ac8808f009c41980310cfe285422b4027804e00c45a08047158202ec0148b05163a10d41d983292bae23dc44588bb11a657c407e804b15320c64bab8ae480970ca41d98417044a08bc80d8af306aa206c3e4814905a22dcc06492cc808f009c5a08031063e0c5c57284371532105c05d8b05077e) (ReplayFast.packedGroup 6 0x2c7a03cc1d3000600945ba8685057d009600181d3004a01e450140258006074c501800303a629cc0128a392bc62d0c133805916b1009600181d3004a29cc0798ac30d2e02ec583806d168610a40528087041902960e98255051a03bc5734087804a074c0018a7302d218542b4857316b21d4424096e90a12062c27f406d8782262a012c00303a629cc0b4846108c605cc0b58a39004a01b450181071ec23d7c03c8007090201cc5ac80931c9101e60e98b6b057a15bc0c1406d84060294043807900da3f5c0df8e86804b074c0018a730d2e00948d28b4281df074c21e80eba94a2c7a012c43903a6000c5398173147205fc58383c1083a0094b308ae6804b074ca7887912b7a1a7c93a87df16f647bc58f40038cfe05a40758025000618540af8a6b0c3a296c4198a5507ca03bc14b415f800605a407586a30fda53e434f88310866086c52340ef88ce118c3ef87ef14a2066cafb91f50be903ae00180eb0aea26fa075c6ab02422562012c00302d2282430f8a6b0cbe057c52a400781d603bc015400382d2000c012800702f6189430f865f16dd05ee516865f0c2e28c2003c0250cfe1b34363817b143a28b420b88330c2e28c43f680010fc2220c003417b8c4a2ccc0afc8330cfe119c232843911da066447a81c108ad009633f802510661a8c0af8a1d0c3e2cec34f94f1051a2b3a0afc42928da057c13e8a1682bf119c232861f0cbe2c643a19204804b19fc012842902be187c32f946d02422c6444b920482bf10a432f8a3128da048450b88972bed0096a3080250cfe119c23288ed024223d444b815f143a28c48a695f70bce285c3f7800082bf187c59d8b030782115a012c67f074a063c0cc843329f1002e20b88332f51000e12c816902f651840b8842d03c20dd458b82c50a3206d433f8003281200941bb8b330762105c419970911fa248451d400386821b34230800b00061b047d1904d02be17244c887cc83c305a412c817b299a51840b8842d06820b1428c81b508c2002c00186c10f7a0b5c7d1815f0b9222a410394ad157608e4170900882f70b1428c846103c21ef414c89ff166620cc828937502f50a6628c91bb2bc653dc064867f08ce119447788eb123e26ac52b82a483c30b1428c867f0c2a119c23282992376578c0b994f70baa032492b82ab0cfe20cc0f0876f24e22a9214cc51908c2118c57f89ff166620cc8289061281249c40b791e7279e59dc26e887d15264b541af425982d2167414c82d104b10b5e027924685a319fc23384650d3e27fc3f688e9112e20c4164d203159d0a660b486170c460b1428c867f0c2a11844198299029205c41648b0315ea1fb43a8905126ea203a164c46108ce1f24a4a92290b650a660b482c51066105c311867f0592081e14c89a082f70b44386817b09221ecc0278205040e0fe4332882c85a31184828417b8e1a12440bd87dc853319fc23382988593167428c80030d8e1b0423194a9103e52543de85a72b523e94a048f9d0472475c4b6873b1f56136c08f42c5858a0b2433f861508ce11941688b5f05ae2dbc30e8b4f05ba23b44d042dd9066105c33f84612ebe207c3b387bd0b021d4482887ab101e120c3c4808485af20cc20b867f0c2a119c23288e911da23dc4d087ed08ae207c1d8971285a30b1416488330cfe185423084670c46185c1688b5516ca4e2458187c9292a269c4d6893511fe16ccb608149152e0f9c8a542d1858a0b2441986170cfe1b3436387ed00021f844cc92e1082e06d4003c00b000e119c232843911da066447a819d0712114a164c2590d3e19fc230846708ca197c5998b2b0d324e2457788ed0fda1f2449885b302925e2422c425993fe0962162d5e329ee0b145958f0b1676187402c8b24858b082420781730cfe18542338465106610e40cc88ed031e23d486981ea80b3160402c42599676185c59941d192ae0ab20b4c16903a6074412c8b7b0cbe2d0a12cc67f04b2119c23289fd0aea2a5212cc67f08ce118c232869f0cbe53c40b28acf0f020454a0d856683a3074c12c81d114050afe34f81d308c61194a78816515ce1e0408a8121124e159a12cc1d1082e074c5bd80bb160e10e49038b1f076658aa0f1c78d02c9074633f82be82f3118c232856082d305a412c8a55088a05e40e881e3031e066c52883d3048e1f7c1d483fb2875078e0bc81e284b305a40bc81d3057e29ca0bcc16903a619fc539416983a205a415e817913fe096416289e313e620cc2b6846108ca1a94900895905922722162c2bd057e2cac2bd82c48593247421794df0a4d0b16090931484b327fc0e98a0316d62d0c2b7825883c3118423281e12ebd08ae32c829682f327fc0b8817303a605e40b9817104550af60e9867f0d122daa155c8ed12360a962308465155e0a94595417996ea05e4583422b8cfe0afc155416983a205a411595e30cfe0af44f182bf90660aa215ec46508ce19fc47489592bc60a8c35385690afa0164592422b845605a215ad62112ad08ae34c867f03c6066c9c4846508ce19fc474895905460aac214943b26922c5c0a4822a85572ccc0bc8aee853b10e4465416983a6280c0e9869902d22d0c05d8b0702f22dd400a8035163d05e6230846708ca1a143e4817882d3074c230846708c610a4af19179287611645ba8b07163e052420e87c9065205a449889371272)) (q (ReplayFast.packedGroup 6 0xb646bc4259864231420ccc17b04b206647028c950176375c148c3c1051b105cb16419982f619fc547817b04b20664641867f2b7a1f7c3f78575020e377c21e8193040611a45ab8dc51a5e1854bd987d90ea60f7c40c419982f619fc0cc828d0e5207446d0428d8cfe20cc6d095f922be255c1468423083a33b46e2915928c237f4bd98298851b20cc6d095f922be255c148867f054a0a348ac8dfd0af60ebc35380c92f661a5c05b42a5abf2225c445952b2b7e598c0fe831f1b8a37f470081491a5e1f64af782470afa37da0ccc17b0cfe0a9439482910cfe35b46d08421241a57e4082843f1bfa225c8af95131346255c30a97b30c52207c41086ab033237da152c291106635b46d08421056257e4082843f112e226c42f88c705fa0be43c092751bbe06b40c9824f16020ca47e98d2f07be371214cc57b0d4d0a466418c6101fb105c07e4125824a1de2146cced01fa332212cc259063632541468db702f60414b5b886b1112246c58483332be20c8c70a8d011a820dac8d3428d8642360212cc31b04b109f622294c084e30cd4a3c425982f60c8412c8c6118a210fc90689c5227e323cb4c8c2a84b30474190817b04b20c8c138827d1a2a15d408380911ec65aa43d092751b2d09f6afc8105087e0ac444d886f118e0bf43c091f90cca469406489fa84b30c840bd832304e2096466495c11a290966afc88971116549412c8ca684e3353412c8d0c84cf064c5ab421b8842086a0e8d5f922be074212cc575048d09563f78296848f041421f846884370ac458041e18cae52aa0edc22f076a429a060d45b287e1a4c0f9869d0a5e40ac973868701820a44a64867682f705ec69e8bf903c2300c21a821b17be076c20b824683b7086c5ef817b1a7a2fe40f08c03086a2f3c20982b103b62fb419483b3244a113a0edc17b03b6086c0f08bdf179e0ac46018d3d17f253a45c9811501c9076e0bd8d3d17f207846018435175210540ed821b17be091e18f8bbd04730ee4b3041db83c2300c5d4841502f634f45fc84350d3a2f3c11c8bed076657842278c1111ee222cb8581da84732f3c5d481e1180605ec34e94f117be0c941ef823903c2300c0bd8d3d17f22e4c0d683bb0cd508e632b980f18221dbc01941e183c22f7c10dc23102f507860bd902b088a34f45fc869d05da0784213831d177a5a5c1278a9b07ba1ffca2a8bed205a1f2460a41e183c22f3a103c1151e9d05ee60c817b1066300c1038c1902f620cc601831b17be078621f81e106462ef2103c321179d080ebac920483c3480c08a82b111361e3c463878105f249d41278bf883b730540e9c6492bb106ee33f81ba83071d2c3d5417b82f62f7c18b8182831b04547b84183831a30640c18c03046259bc5ef418d8cfe2f3c0c68c11037752a40d7d1a9147506360dd8bdf0306300c21c8bcf0cfe53c433786650f22104cad2909f0fce063447a87670ad215c48af85430f56302c10b84db035d06ee0c1966f180506662b487bd03b5063621c95a50fce23d42ab963e831710e4bda9202830705ec18d8bde82f70bb4090c11501df04747b8402d8486512c01640eb8cfa28ea043c16b2dd100962cb8066800703bc00180250d020aa401280ef00061a042338465010e108c33188eb0242227c44989ab12b207fc8b888210d560324b48818d0ece15a45af949129e203aa043c02501de000c340846708ca23ac4d58087292e05ea0bfc18f074905ee00184230006119423380250d0223ac4d580ef02f61d9cab8417b80060094340846508ce198c44981ff019218542ea97d101de04844ac86ab0ad223ac4d591f32ae2000c012868108ca119c331889303fe03bc09089590d56148c0bd8b2b02fe10fc21e8ad716260c5456a925715720b2c80d417f80060094340846508ce198c44981fd0c2a06640c781bb144e0f940f5417b8006119423380250d02198c47f80ef2f5105e63868488810f052404341778fb25b92079c7d915a903be07980ef00060094340846708ca198c44f81770cbe53e422582c882ef000c012868108ca119c331889f2bee5b7c4fe40f381de000c012868101e6481c090893b02ee493c337866d0fde49ec93a9207089256f43c6878902f105de01283d907aa287459d861f02ed05e600180250d02108c232846711da22240ff8121127626844ab893102be05a43de882302f6019c3e8817916de5c2c581417b8ece1ef40648003004a1a0423084670e961c3440b854b0c2a1a9c2d5852316bd05e623384631e1e5d1c0c7908d0bde1d4c30a881682d320443a58a6900cd057e04d88110e96490403340f3800603bc21180250d02119c2328b0d0cbe2c6447681211112249c0ff80c901e6057c3518179020e276a0afc003004a1a0423284670cbe2c644768957048e1a9c3ef85690ada15c42ec8b13162219bc90440f380060094340846508ce23b44ab8b170c2e1a9c2ba89da81df20cc01240eba4062b6a052c65107c223e4b3c87d90e22204cb638819010a460c3a987890eee4e82043c00308ce119413840798f7a0dd2012c1d3004a2d0c21c80030d1a119c23288e90332225c9018ae70896074ca7c8b7b033603aa012c0030d1a074c23384650cbe2dec47488972bee480c58f94a515cd000e232846703a6000c0128b7500f22dec8b5889702d2186c51c861916b218543a8887d2bee) (q (ReplayFast.packedGroup 6 0x1fb441894f9023a10cc7b8943305aa189408a8bdc817b0e9431b87ed0d3e1644304807d0d2e3aa40be842f079205ac05e43c9885e1162102c30f04090e8e8ac8586816f19143f6869f071618342cc80b6808f011c1cec7ed0f423cf21cdcea5237227920d7c67f17ca2ffc20e81af103d0e5e2b68c0e872b15b45c74393980252545f240b7861e02da1c5c66727690e1628a80688707100c3bd4381aa1a2d8c23790ec86e71214c04400b935a23fc005436f882229721b0c1a506c10c3e074830e81db10bc3338599016e1164076818886d719fc39442b5856a1aaa1b3c64305e10d961d987c90d790d8e127838e86c30684015435f97ae2ffc6008be5292a04542b6850d28fd0d76322906286b303a40638669016d0d4620d9670869f2144afc434d8fbe56f21a5c01b001e06221a4c0850f1a007a1a3c7df040505060229124804300840a0940486871e04584431d860e0b6a0f6c68103d90c56a6e960086270214bfd430f81da00aa184c00506110b7e3f28074810f165404342dd82aa07320e7c0910786073a164c4172e2254da155c65124fd074e20d81fe819f1d9cb1d4009819e00240e98299a93a1e8429741d3819e08c4067800905be074c21c817b082e195c69e980f053259c46d74299820e10e420b82dd1bd6480c44b915f111623d414c844f07720c7c69c41d385be033c004841702f6195c69e9111301e0aac6718cc919f60b24901915f11ea113c1dc81d285bf05ec00480cf1b42195cc078dfd22220b7c67640cf82f60c4c067830f0176375c21c84170f2249d4b04970d1be10c4e004817b019e105c1878db7086e041405d8dd7062605ec05d8dd71b6e10dc901831f22be350447a8fb88627360415883131be211243f783d92db257e2189c2b1020a10dc1d9838b2e450c3e18780ce855710dc1554311885e5e02187c17b082e20cc21c8ad308a90c3600391a6819f033c18d8254854f0aa417942559c0a19fc067817b04aa56f4a78879124ea1fac3f28575020e377c03596a9087a5b7c89f915f0192255ca4886a70b020c646fb80952fe50a9650888952dbd095670280cf02f637f418b8d6d01be56f43f7913f087a377a06cc67f0d5646a4a5440cf81b2033a0f4c64f02310366004817b01b236dc1908d8113fe5b3468040d9801205ec33f832101b207a46a681ed820e2cf20f4c5750cfe0f940838987087e57e4ae68897113622648af80831116231c46e89572d4e1a9c0a4861503da063c1918d0d012a0a946ba82551ac5036606c89ff1991036619089ff197210fc08295f90562226c58488c70f020be493a832301b1033e0bd8da11c0a57e444d88c7112e22ec4458105087e033c00481e91ada1084158952505fa217c6768781064e1a6493a8ddf065237140b883e1085a533a0f4c17b1b423814afc915f12ae225c4458105087e19fc0678009023a15d4ae686a7010618548ac8ced2d4e3d8c0a485810f5207a46fb943d1f110a9612782fb07321e043ef801e81b33324671824f194d033e00480cf02f627fc19080d91b6e38546808d8105321d6417140d981b2041c2ba83af0596332206cc0d901be037465c40d99af2036c67d40cf836a05ec7028b371b4237f433f857b2bf210fc08283af1136457c44f95cd000a0364067884d12ae1a9c28697370ec215843c284bd2ab2243c4888259238e1634316421189e21eaa060c0c104221f7c44d915f1382231c47a87810549030621c83bb0326084444d889922be231c46e88f5054d00260048199018205ec18694b7191d0c3620b8d3d046231e46308105061a314417182b1071622e2186cd3d18f210e4b04915f11ea113c1dc831f187d03fe3a9881080130024118819881cb041c2b780fe80130024a5b81988013066407280c08007000c004430b800626ba10ec00304390c26001883c860f000cb82400d80060032182c003108d0bd6001883685e7000c49742e78006259216dc0030d9d0b5e00189628553000c4214259800620ea072c2a902f609646d78d790562039212cc43902f609646a6960929ce0cca12cc41704b10b264918cb881cb04140728d3d1bd50aa60bd82a90872499c1628daf1c1204144bf42c588720612154c17b082e10e41548d3d1bd60bcc1dd9604855305ec20b811d04b2332434981071a7a082c0d68d971b52064c0498e47063e02ca12cc17b1a7a499c21c82f31136457c43788f5089e0eec6f280932c0d074e18f8ca6818303040e9831b190503060e98c83033209640608c2b0d1a31840bd8105059232241908573130e314212cc17b18c2323c491825883a70b14154831b03320b9c17a817b06421a7492781d305ae0b6c17942d79afa0b5c6b142f583320b9c18d817b05ea36bc901889711160c8414c42f582f60b64444915f02f61a7492782f3abf248146cb42e783320c6c17342e98d0a1f24ba942e782f60b9c08e858320561a74083924f05920dec6718cf5032615cc7aa42e782f633ec1908cb912460c6c66442e385622ada16fc10905bb03742b782ca85af10f40c982d182a65ffa165d15322cd0b160cc80c105530664118819905520b14164c653301d0b166d0843f02f604144bf8df6855306641188dfd02f63684491856f048e0aa46b642bf89fe1ccc978410f8902193408742bd8d1a519a155c4351b2d0aa618f8d2e854b59f417e4299abe2) (ReplayFast.packedGroup 6 0xecc177447388262322233c439230d11863478b5a839b06d44e541c9839a20cc23381c90aea2f6c0e681c90aea480c8af88f5084e00c45e543e38cfe0f8a0e6c1c9039a0bae2b685711be507360e484610c821d442b68d9d2406226444384730d46481c3f6816503c6376c40b880f0f12064c1d882eb07de07346fd81551b8111ce901915f12ae299c6fd846388c60592237c1512ffd119e2b681c888c315b463f41c9839220cc2308d9d18b219f4903816529f2078c6c787890866064c1758b570c4a367a230c1c910661182232c3c11e11118633f84610d3e1fb40b292030572457c4ab86a70c4a078c3c482eb1bf5118e0f1878905d5118663f869f0fda0ae20e4c0230cfe072462c86ab12ae457c90292071b1d114e33f86ab12ae457c22e89591346114c90294a91ab5117663f92051bb5072633f843f0391115e3b784212a5e038c44788bf29e9114e63f80d91891114633e867b191910aebf28cda884f10dcad2440f988654bc60f440d8cfa21bc4ad86a6880f351c06c8d9c880b15b45ff43efad4a1f5c03343ed884607fa1f1c417147d0cf619e806684cf189413343cf8d2a12142e843cbad1609dc7be43c9809201142e84081893a02021d1c1f126ea14121c1c1bd1cb506c60d88e5b1d06071c745436f912e457c44589a312ae18121acc1f5239d0c3e3ea8ac480630c8401842f38dce57e215bd2c9220d097e62f862318b508febbe96670311031e015830f018d02f615b835880630dbc01883c908565a941d1869f03c61fb4a7c811b04be1df48ac840108061014175874b047e1f5c4398383017a0bca1e4c36f00620f2434f94f103c6046c175915910662f945eb8c0117424544b8543c986de00c41d1c69f29e21fb44198bff17ae15b415c4399849e0e621bcd1992ea50dce19481512e9d0dbe0b2869f29e20474083857513750d7e26984c71d810bcebe9837907c25f1429f42eb8136034a15cc50d022a56ea018c31700620776b4081dc84bf078c08d806683bb04845eb41c9822a5e620d7c11d020e3d8a078c74700cd02f621580f080630c5c01840478cce57d2018c031008e0dac05e418d8fae1d2c40c40bd817a04740c68b9a8227044c1278eac8297457c9018bdc82370ae4b3d411397e615dc5fa410d8fb60dca073c5910c1201f494e40d38c6e1fb44078751040902f6b52841508561fb4a7c8f3d03c6100420184330f12019c11f87d70ef6582c1bc80c90762052408d40478062011c073867f017a2f945d0841b2e763004086895712b2222c4d197f503fe0524b758bff01a62ffc2868be5029624944ef85db035e55c43e087c711da1da4467858f05e60c1c24b811305e1043651d825f17fd02f6073867f008e0bac05e81c901da1aa451d84110b3a12ac2ed825f13de10e4303862d1282115421c88f511ee457c445914d042e453c08681570005072601880e7087202f4208804705d619fc0e4895912c2268c47f968506de54dc0ee87bd173e0ec45bf87f32675072631a867f14761aac5d285690efa5b9424086950faa1f3c24d81c885e314342b68560817b011c175803101ce2e7433f80bd1476097c5f440bd92c223fc05e42eb85d600c402380e70cfe10e41788a130cfe10e430380ed0cfe12ac2ed8a3b0d52303c31687510efa251c4b887ed0002420c845871926cd0bc621c8ba70f9258da175c0e7087200c45ce84150ffa2faa05ec95712b2457c44580bd2299039e0738107055a255c8af817f0425039e178836b008e00c4320857501ce1a04508895712b2457c492888b2e16041cb6f97af05d63772073c57519d619ec0838a112f325ebc4ab843d031e1a7c49280e719b50bc6023864106d615d40188ccf0d021aac4ab892522be041cb6f82131b720bae0c7869f01cf1fe4b4180e70c1d097eb7297192dd5039e3c084930ac9011e01886a1008e19fc0738bfd17ca2e842b886ab12b2222cb85952b18022e2c31c888b2e163004bfa81491346106c571881f20021ef434a85d50b0e476c80640e78062011c12f82c904c219fc21c860701ce0dbc2b88b8d07362fca073c439058223d447b915f1116453410b97b9229e018405c8157029615b42b880e713ce0bd443042c98ae22e8a130c57117cd097e01880470cfe1aac4ab915f229a258447f8959111602f4120c4110fcd02f60c78b9d082a453ca9b8149017a0ec40dc81eb170d02f631b86450179081631b85910d3e1fb41d2817d9e7a4604304416b8c1a18240d2894481db25644b088ff059103a61d98e5e817b56745d38b9102a22faa018c42f017a00c434b817d02e608340748361074902de8af8077a4062f5a018c0bd00623a940d389e5016e098412f93cc80631fb405e869f0d420c5c08e81e302ca53e43c4840302d601dc1d180ed006105ae32287ed085e0bc43a880b7102e06840ea8204806353e420181650f121e040f180bd062e047432287ed008e1a7c03b958d0c1a02dc0398597001e48ec3a58817101e0ec43de91590cfe0d7c24580310d7a2fca03bc645085e06940d0830f128a4b2cbae80c700ee019c1b0824105d503b61f081710c8a1fb4ac69589016d02f605e816b008e1a7c21787ed1062078c0b2878922b20f24333859701da116403b80670e961f5cbe9880f0c82479a1e4c11d1ee21a8430686410b0e554c2b8906e82d7011c33f818f0d3e)))) (q (q (ReplayFast.packedGroup 6 0xee4454823688cb135c19084d70636314c6318c910a4610fc2328c7b06525d5c25544658d12119226bc50918f6135c6428791089653ec4158c950fbe47bc2914509a94a135e6488c8518c6135c284852398de02ec5ca450998f60ecc20b84372cc113de08a889d08e5136e21b83b30652290c20344d78d12318c232d275240e1fbc3c0878d0f12325428692031e4e225c2b588e91916162c3a88505192511761758f20874f1a2cbdc438fa1f644ac2648edc85d70bac06f80dd18390c2e623824f185d0bae5bf80e317050b760d68a4a839f04e418541998fda27020afc15f038e0dec19d811309b6187c0cc819508ba225c44c915f1096255c0e784f728c219fc17586a70b1629f45b341cf86f60cec089815f039e10f40e384db08ba226446e8887112e065430f819905ba2a1c2a083290fbe0524ade838f085e4914175438f90660dce20e885f1b3a0ac46b441cf9066376a0afc1c706f60cec08984db0d42493c27e92750fde19b433284f70f221e343c4867f06e6457c4ab88f51132221c44b89330c3e1a9c0af84df029205540e782eb906637ea0e7c09b0ba61934175843908c9057e1d883c102be13ec6fd411386f6071c00483a704fa0c8c33f81950c3e044c5f48dbb087a15d45ab4113832a187c28483b70652187c21e95f70406135c5ab88990fbe221c46e801f2b7a0e3c3c6878902261d442828397039e34da089c57502262f6a284c19517ea34940e796ed2e5d06660cc833b06f614242914533880a1a9a291c83319d1142628481c7035a0cec1bd84db0c3e065422e88970a46222c41995dd1bf51176bef845c8a473f6c326868122be255c353883305d514260cc833b06f6071c35084db09fa49d43c88373112e222ca9584f79066370226dc8331bf90eae21e96a2833309f426d86a1038e066430f837b074e065433f831b09ee13cc1d58ba489ef0dec0ca81c717d20eae2ba83aa89b70dec35081c703320e9c0ca861f0cfe0c8c6dd8d2519be0f0c26d44f3876e136e27b9466879b19fc89c40ab8e0202aa19dc33b038e06b41bd83cd094b06547f343cd9bd6064c7f3433b8a660cea1b9d7df2f4a572a19dc37b038e0cec1b9867f218a255c8af87ef2b7a136a1b9cdfd1ba219fc20b843906e60f0451f8e110c521fbc93a8e090f121e34284433b879a071c350842907aa110c19d43cd86f6071c1e684a50a4633a433f84f28a4719fc0e3837b079a129486289591116519c4ab915f0a4614ce0e3853289b75f7c26d8d9c8a475f7c6e044a59bfa070467d43cd838e0dec00484a5079a0cd4212867f218a2564a3c844309b63312252c67f038e0dec00490c512b2222c26d831b094904f64d1813c880f104c292437b880e20cc1bd4499a4ea497424c81e689ef0544a0a44dd884a51b21bdc1c70a46002430f86a10cfa1374ade84050fbe1a9c4ab915f12720dec0ca8fdb1fb257242c3864d2e5e300226ec1c70a46002426e84f68a6b193460045338d4213f2291c1c70012148c18d81950cfa1a8427e85348a470c6c291436386520d8a291c5330a461a840e380090cfa0cec29ac56d0757187c3538b5712ae10fc8af972f2f4d0cee214844506461fbc93a83d506420eac93d87890f1a0cec0af86eb03560624ac7820c8a67071c296c19500110eae22287ef24ea493c1ea87890f1a1e7c3d0866d07563c3c40b815f02d24f343a286cb0cb61c342814523864203ec0e38009032a0e9c0d68f07063604741038492874f11143f7927528da0f5429095bd0f1a0fec1d383232119148622287ef28da0f54b93451b892a376226ec7ef24ea1e043c4878d0c3e19f40ca850d0ada281426e86a712ae249449c855f230a12546cf8d9b0a13026c3268b768a0b026c28244dd8cfa14342b686a712ae249426e44f78c3e19f42b686a712ae457c90284f68a0b193440745018ada09a227ec33508921fbc93a8e1307a256f43c4878d02be196c1d444fb8f925d6a274c4e91355101e0e380090cfa101c279c61f0d521b5c4ab4407880e19f40e380090c3e15ec53886a687d70facadf449babee356a229cba72a5e2f32203c4fb09e6126c33e856d08a6136c93a8791080d13ee279849b038e06ec6b6449b838e05ec33e84db0ada0c6c24d44f9900a41e21b1c43b06c513de9018d8e89e70c5c190867d038e05ec26d8bd689df293c07544ed822a5e5a274c92101d513961fa835489c72afcbab44e1978e54bc5d0427187a209c21b1c3bd06c5137e30f973089bb157c2f488ec8753205c1d483a70ea61d1c84644db887e44e215dc7bd14ad068e15d81a288db5b5c47a41c1882a1a0421c81c10d5228fc23682d4890f31345c7951f18510b761db82dc8393104c2088bc2838f53ec0e441c1882a071c2439537111207047c844d9882e0b0a0e3d14f082a121c0e3953688df064c21e846e8393197c0e4449d8c82127226bc625049512ae44b9202894f15dc2bd8bc884c70ef4131449d8fe61272252cd8928ce331224ec3d5052d126e06c8bc089331cc4846425f84be18a43128da68927124c06e80df1955124eaaf8b9a88db06e423644058aea1012063c6ed018d12464198a2a890f1a04715437387822a7a1b6c41b06e5068e1b681a289071a4ca4f43498db60d2223ec3e7236511ee30b8b7088f300c4004427d884a09f223bc6ff127911d6211900085df) (q (ReplayFast.packedGroup 6 0x18dc2e542678cf6099a2e5c67f087e481c0f682dd02ca19043c08b09189235ac6b38d5b0ae2099a2e1d66f01fd167e07f867f03da185427643ef8c2a07b6b5287ed03c605943c483ef00ce1d2c40740ff8016167c6c280ff17a627fc1908cbd03da350a2cfc8330b3d16ae0cd8b568b3f002c2d5859f064236122d5c00b17a6002c2d58d8b0b3e36146a180ff0b8632f4a9195030c3a1ef4c008d868b87002c2cf8d8513fe03fa2d5c00b0b3e197c6c2459f80160dac5e94599884a0f840b894db1d4e1004191899c801709f400545938a9e2d9a005c0ff0b3e002c2c9867f014a097c07c84788b2719fc23c8593014a16646cf459f8cfe20cc05282dd1b3e36842c985998c2e2f5c2e385d28b27063c0cd81e71b1d03e620b867f2485002e07f80a5001501e619a81e70fde11240c783a90c2a0b52005c0790cfe0f8416e800901f2185c30e8da700160aecb6340f988720b540c7819b03ce03e203cc079014a367a03ccd470cfe2f5c16e80090c2e11eca91895712b233048af89a3085a05c4afb97ed00f2363a16ec3e103c60b740b2878907dd136632294fc85bb1914ae242c3adae255a0e7c061039e07f212fc72917b903e66a285cb1b2902feb7a80bf01f103fe07f8c5504be19fc32f8d8b17a605de30f817684bf03fc6c2883301fe361421c8c550cfe105c89c82c31b16481c6c141778b9a5cba07fc27d01fe05dc4198c5882ef20cc35084fd0b86363c33f8193240a10f444b888b02ee3304bff95dd0292367c3ec85932bde167c2f88d9a82ef1a8427e8d8f087a064c33f946104be17245ab40ff82ee316435084fd18ae03fc12f87d901a60b7463043e38f7a124212fc6150b32097c3f681e302ca1d443c483ef101d03fe21c86a105460f8c4ab895922be268c52b87bd076213f462b95f70772318461887ed01fd05de19d84d90b56070421c867f2272332408b86290c4a05da2d5c33b0d4213f42fa44d98d420ceca30898109fa45642fa85ab0c4a10e426c8d948b5719fc21c9139300a365c3f694f903c605941f1878907620fbc2d545f59b1e19fc21e9805227218a431285f489fb481c27e4177998605dc66345f59b42366c0bb8d9e8be315c45ab45ed890219c4b9f89548bd3066c84a45d38426173644a858e8b97104c33d920a822f19fc08b45c98aea2f5a2e3c10717ad170e62c837b1b3911d62b886ab08ea2562130c57504c117063a6965e819f459cab880c9019d16fe4ab858e8b73156c5b345b58ae2339a2d8c5710c3a1a922d6c6170c3a37d22d5c8112d725f322d2ccd70c3a33422d1ccd70c2e33522cfc61f0c5236a22ccc5990c3e18946d9459998be185c63045978fd249022cac3e70649164e3ec96dc8b1f15d4353458d88722c6a2bbc68d0449159e21f94708ac71fbc93a88110f121e3404d455f8d1a5d9443894d127611536194843b1a3901c634a8070895749b42554547812e3a6a2a1c27b1ee51506194824f2bee066cb73450b883a268c85144c18a1611c475942878a8e47cc2428286871f0d0c93a428386be150213cc013001e06ca13bc54304ee09e41418eb084ef436413b8eec86bf13041af838e8983130426684cf1d8907168398e8f038a3eb22a1d0eb1d7a09ec8604541afe23b6a29cc053091914de774913704f64352291c7a124e904fe09f92348a13347c1948d2689af19742f744aba4ae52fc2a54465a9764962207d15f24090e4630d87f085df064c17742fb8a1a53ca175c22f1a4d088ebc5952e8443088411188e68573066c611400d907e0032019c033064200cc232831b0572313462e82eb171d0ae669e82b885d70a4c614841f01b60ac429787810d1a57c40848889111e2df446188bf05f60b34139832318750ae614982eb0572459c444915f2406315cb6f8b848573307415c8c1e80bf5b6c901403380660c5c02f420b84160ee48ea420b986a0efc632405f88ca00cc02f8c7f04162e3a19fc39111ea0442105cc5d082e10dcb2c915f11ea113c69e8c7507720c7c61d4111886e042a02fc46500be31645c5843f020a14342b796091e4e225c3c0888b05b21a7469e882f184a31c434981110416209a11cc7c9067d03862118f2c80bf1194019831f0872017c6188b851a7a105c62b87872cb1017e21c831f081e041420b80e10ad2161428696591e4e226c8af8781109a23d42278d3d0332002402f981318e50386207831f01c208e4b64960081c30c7c2078417020a10e4349811d0ade1434b2c8f2715b22b2c8af889f0f02032447a844f0762020c34e8d3d0d6a066400b864907960382207c69d1a7a50cc5c4811124ce2e32088c50d0ad60442203c7810d590c563c08f268567227c3b04239882e10e460f8c1b1a7a08e4611410b8772113a019c465046200ca072d77f3045038661f82b3187900ce232803318fe313462e8b8f08260ac408296b711ea101c69e8c751602480a019c6890066310c5c2876f01be0384b20840e81c3316469e8c57086a2e1434486930416039462d4033806631244918b8a80670384085876f00660ae64918b7e81c31a7434980e11706041469e820b188e312c2bc850d02230ae4a3487ed0011038669e8923136a03845c4410b85d62e0c18a8c1c81c3480c26d876f0562105c21b889722be227445d89a310be23d423994a32ca652b419784070222042c07087010552) (ReplayFast.packedGroup 6 0x5b1c6fa42d7a9ca027215dc42723160222110c34100ae002c21f809d07c201e41a08057001610fc04e83e10b3e176c0da80a5044213b430e861700c235cc65b84172d8e073c15d4221887e113411082b505e9088621f822085ab0d0402b84ed00150886bf082d503362f120e7c9a11356457c44881ce811319fc21c976501123e420e7c2150113457c10b8221039d015e04e80570632297a02bc09d00ae1b8ca78407582e210b40f98335088e02241ba40619ad6185c6b6405780c2015c33f809d05ae01d465b8cb1087253eca5295bd197232bc3ef8a4480eb0d0404e82d7036a0f1c03a8376878f35ac1b794fb294a126c6b640758c2a2f3430b862307c205ec03a8bc886ef10e421186a92f260b544ac888b13462da40fe81ff039e207c410815901721be42d0800322d625d4288850d0ee10bd65e68bc70c2e197c0bd406185ea19fc02b8377084215fc9058ba0801b1aa44ac895705aa544c5b488e700c200321bbc67f05ea107c35489591116268c90597ed0f7a5f3c0a48057013a0f842bf8377180216a418c93a120a1083e107855b0bdd0bd617a8615013a112c1f094fb2b7a06348cf87eb010a102cb3d81bb19f10bd604e82d70896185402b8f4305ea0f84a7d94a5233e56f40c687eb010a102cb3d81fb1c2237a421c85452ec90bd630b94fb02f50b5e21283db088507ee6fe86171bf5015e33f8341013a06d40fd83e108a615fc02b87291961015e35489591346222c4ab915f024a108c1f68aab1ad656fc0fe881f10420354065814d0f8a1efc2d485a111da1d743b8897512f60b5c17a88e50e2a125cb6f8057078e40d481c93f12065114e33f81fb0d52258447f892b2a46255c8af857f29f6529466d8271abee00220fdc6150cfe02741f0845303f632dc30b8623197201d465941fb824a07ec00486171ad610942ba86ab056a256421e82711ac107ee04e865f03f60ce2229c67f29f65294004861708a101d6b5287ed26221d3c03a4451856a548421e8ce086730a946ad42b58aea0ad20d9c19b08cd068ea6693892f96563c0d941819aba036c66e410d88a6303a07ac4e117fd027607a8341062e027207ac10d1066068c07a81c702be04341a0809d0afe060435084fd0b2619fca78866d18fe3124638876f033615b4a938b57184a1854ae941a381ea071c0af810d068202742bf81810d4213f42c98833067106064198c82821b03d41a0809d0302043430a94f10cda574c22e410d81ea057c33f86a9021a256426e89a3022e5e3a0c0c0f502be1a8422884fd021a060430b8c8d0376313a0c0c1c7191e06ec628410d8d52255c4ac915f134616d4afb81c7191e2ad462840f586820274350857f01ea18540c0844b29f6467ca7895bd0cda1fac0358793010a043441984a8830303d430a8341013a15fc350844b0f2253ec8cf94f12b7a19b43f5806b0f2602143a5810d0f5619fc2548569146503d61a0809d0d420604225879102ca467cade87eb00d61e4c042874b0fae1eac2c081a301ea196a0d1d075103641ca0c0c341013a03d41a0809d0d42060422587910bf506061a094fb013903d6a3087d90d2a112c3c894f12b7a55cc8cf866d0cde1fac0358793010a1d2c24285d70a961c4c0c081a301e9174e3a585d28bf756f483c919f0fd6196c400806b2ce5099e2c58195240a099c143c89711320a1c8b545b7833615f484a45b598ea52a46234593887210f46384267887a099a2a7c64d2dc5117619d845c811348bc0444487900e0dda1c1c1b9070511761ca80fb08ba121a1cac5750729144e20f868103f9137e159856686ff041ca194207888a467c1ee801f0f121e343cf887300cd027613e8207106603fc2cf809d040e176c35084fd035a03f490c8fe6840f02742cf85db01fe1a8421f867f09fa0ce40d68c710bea1f640cd889711160dfca308c25084607f40a4823b186e093c7e894d7040d0dfe4458c4928c23094af88b8a867332042c5867b0bb61a8425484fd18e217d40cd8897113223a45ab82879096164a04ec59f01fe17ec419815f0bf6187c2ed843f032a572c44b888b013a19fc5ab856909be1df43ec837f0846459c57e80c9090a47cc289867329221f64042882906721e3414344df8c3e10fc0ca815f0cfe2d5c2b495cb112e222c2ed87d906fe5ffc8b381490192255424287d90d4213f40d6980d1fc616dc40d8fdf0ee6021419c806b0f1a1d1c415881108020fe41ef93a113790dfe21f86a128c219fc5ab856909fa06b4c06864d0b69027621f95cb112e222c0ca815f0c3e176c350867f16ae15a404e84df0efa0dfc6759167019213f418f9491035a3774696801716410dfe30f81950cfe2d5cae5889910960dfc44b44df8c3e10fc0ca867f16ae572c44b888b09be33ac6b595251801137eae588991096225c0ca837f8b162d9c2a7916a813b057c8ac8195087e572c44c88870d42057c9c3814909be225c2ed86051ad613f41588421035a377442f837f0d3230049318fd1020a5a8404e46058cfe572c44c8887112e24cc78d87df0bb61a8426f950707621ef440888130ea2196a2fdc6a10bb613f4252c1ad094917d6afb8c708b3f167c00443cb81060f2a2f8d2030ae21b9a2e9c7470f3e1e949ef80668b3f197c2cf45cd8e8e01aa2e5c8332cdd167e2cf800886df108c1b7459f81fe167c41981ed08f2))) (q (ReplayFast.packedGroup 6 0x32bc07c881e81c30034075864f004603d434098010f7a3d0ca8197ed134226ac8af89210d5615a408c80150cbe09c45fa40cf819e038207ac02301d603d4c0087bd0cfe15d4355895913465fb207cc7bd0fde204a07ac023001a03acaf1800b0cfe2e74c0087bd2fda269c46a8015173e02dc1918b9681d703aca9080eb0046003407a8f430ca20f94340800b17ce301c34a80150cbe2fcc00495f7112e222c4d18e9101c2495c06740f5804603ac340800d0ca20f9411987bd2fda26ac4908a07004d03ae0758023001a002c19186512bc63344650802d2ed103ae33f8023001a578c1f2865104661ef4bf689ab12421aac2be82c881a7495ca9894bf24da5daa006c00d01a62f3433f8575056a0d3c21e8d4b294a3582069c00d004627fc01180d30c2e009a069c0eb00460c6c06940eb8046002c5e18cad06de57e404440d38cf61aa44ac888b2e162e64bf08caa801b008c069800d29b610cc33f82b4801b003401180d308520f940058beb064651b4b2a8bbb03b62fda069c00d0046002c06995210cfe15d4228834f0855034e32f8ba71e86303c33f83e501a6196411587510b021fac2e082b681a73024223831b17b9022618d80fe801b003430b8023004f197c004400d804627fc00680090c8a41e2006c67b001611ec4ab895922be222c4d18027083e548cb85851303fe05340ac80d12bee55c48b887bf17c60b1ca52800d087e03fa013c00b044211ec4ab915f2bee19ec5ce8ccd2fc2529407f4023804e008c044800b01a635a46a8867d178e15ec355895712b2268c20e9495103e35ac3de865124fe1624a4940d38376009c01180d31bb6481c013802301a6376c0058dc11bfa088400a8dfa81a72ffc33f82a4816f106411780d2804f009c01180b701d6105c21c91fc816f0dac5e5405989ca0b32013c1bb0112009c02c95170f7a5a3a02cc023004e016434f810d249e53ec6f484db1b590166a7d85c2804f06ec0048439004e104c011805908aa23d48af95f7002a364c8b28bf480b310e404480270ca253c433683e324fd009e0dd84390046002c0138e1101ea3742013c023001619fc0138059016e59bc6d640b7a94a56f451b8de880b3104c921402781f2373a011c023004e2f1c33f805900121a7c927833880b3009c011867f178e002c6a88089044235ac02c80151ace16dc6ad4027804e0ab4005808902961a7c011818b134253c405b414b8112009c0118009029601641568bfd0cfe16c20a5c00908f619fc5088c00804f008c044800b12ae25648af89a3004e062c13595f90d3e002c92794f1029652546cf418b97ca0e4c20c867f2bf6207a013c00912ae457c005802312b2268c044818b2bf21a640e48015294a17246cf802701fd0726afb95f90296363c33f8421103e08843de8ddd02e619448ca94f083170e4cafb801517e1052eb6f8db88047008c15682c30047008c0c5814b011219fc3558059078d062e21c800b039247f20a5c36b0046002c5e18bcd0cf6052c23d8009240e0d945e2414b801639645e14023853a02240f980230c8a1a7c3f6814b074a164407381a10815052e01194fb0b8610e4ad2849111ea1f240a540238016022400480f90316016433f80f90316005415d803506ee008a15dc2610bd22f8a0c5cbeb006a59bc5fb94a517b9043621c80f58f921242069c3b506ad0226044800b023a4764218844b294a56f471987b70605022604480d3080a043434086ab12b2222c07a950f05aa26cc6b4410d81f62e846588ce901be5992069c0890316049421c868101a6043407586ab17965cec15d8397002a2fd2086c12512ae25644b0915f111623fc8a6914f2e16488c0c78149021a0ec4b96418b86d6002c33f81c9224e2e92069c00b17862fa42b683da8113002c04480d32cfe062a16ac00b05a9062e5f286811ee25cec08a8c0117ae00543c894fb17e242440bd85570bd1034eb3f8ba08113034c044818b024a1a047b8811501da1aac2b485710aae07a4848879117b10dd6a7d80088317049421c8f71022a5cec5ee94a517ee0aec5e64089824a002c5e1818b01fe0dd45f581b50ca202221bad4fb01f205ea069c00b082e59fc33f8b9d06ea2e9c00a8b9f07662c2c23387bd0336034c00443758cfe3dc43e4811516162e6ca528b9e8113167420a868106ea1aac4948088892f02a408743739b8236746ed843f24060ca41b9889688bb0ca4b6d95f688a707dc2054447887e04542b897988577105415d41b3876606ca221d20301fd10aea528cc6884f10ac6ed442599a22f9ca928d5288171a5433b851500e10fb632881730d2e49fc2e887d52fb10f6ea8f868117d22f94071951d074d0f1e2b88bc886ef15c45f943758ad2046413042bb86520aea16ad5211aa10aee1d9855e8443396423d41cf845e5b4a09ec5751739009e30b802680f332ac1178c9880af102c3b2400b813a073cb1e82d50576088404e8057014a0d042cf8617001610fc04e83e1027a104c213916511ea457c03c95f717ed04f630b861d180257e444b813d06e90aee11082d50682015c2cf8617013a176c00580a500c203f45e64221813a16640e7c67f0682015c005843f013a0f842cf822105ae0b5430e8617039e02946758cf32c6e1ef4b6341cf8682015c2cf86170c3a002c04e83e10846029421f81b5039e45c43de82bb06eb) (q (ReplayFast.packedGroup 6 0x8cc15bc67f02ed08ceafc8897046615d461a8ad9010602540878c72854b0024086811906fe0a946218c5d18ae037c21e8aca854b57e41528896855f49d41ea879f0ac50a961198c751246311a119c43f06520b54bab8c2e82d7051c18d81470cbe00244ff842902d608cc30f861718bd08ce33f81470cbe0024a36858f0cfe255c8af8177058d05ae0a3865f001210a419189ff0d4251b40b5861f0c2e08ca14ec321028d08ce3da82d518ed051e0a3883304662e2c086867f053a2fc490394a5001204745eb80770c3e045444b85f11eca24cc5fe814b0a690a76194843d240a080c44b87df111656f4a958bd717425d5c8ac8bc6846720cc0a3829d29f61e44a528795001206b42ba81070cfe08cc0bb92f90b2631c42fa819b113e2d5c7f08fd70bba1564331429d9066051c3508107023a0a7490392751cda00243c48575035e1e647b4867f103605dc7b68c59013612a4179429d823a20cc08381470aea06bc33f839d046700240d681771e9e066c63841bb88223ee20a3c1470632051c1f38753037607263f696ba837720cc00481bb24ea0c0c33f87810c2a19640e441bb906600240a3875307ce06ec30a861d1032205c3f582330b5a366c5fe8dd901365b7c13583290876107444b8df310be0abcb3d42338012051c41981bb0c2e02a411985c71b1e367caf6810f1136227c14e8d9c8467051c41981bb0012185c1f387530c2a02a41a0826b0466043c18f837284670adc1208dfa837700240dd8009046605ac5fe867f0ae20a920ddc23307ce196405481ba846708cc6c741bb8ea6205c3ef843f02d62fc403b81bb0652066c44b8bff2eae5a8c18f810f179905aeafc915f12ae19fc2c74147828e00c4a7d8324804b05943c481e30d3e1d443a5802502d5051e0048147294a49d418187810c2a1964419867f039307245eb85f117f9072608385750d4e255c49282f322b6366a0a3c1c91066051a120c6d10b0219642e041478cfe00241a08241062e56f43c894f10f2a1f7c3f28665028d0906004811d0586090452c8d11176a066c082857516ae3d8c2c097f28587047413481070aea3d8c15285811bb1090608e82410d4618741618581035e3d8c08a8bd685870b546cd41478cde01ac25580570e961eac2b4858128d60b0c69097f3028d0b0ea4182691ab6146c6ec8107045e02547bb918f1d39090616a82338b92051a0e4c2fb0392002420e823304820c5cade87df10660b0c21e9483193e34acb388bb48587336c6ed8abd1ab50906419841d058609045da82d517e10b0e6888d8f076a0b0a120c43f04820b5464f96711a55090666d96711bb508ce33f8241062e20cc1198532848320cc202824085f7002400a83030c2a0bea181d2750f1239b41ec87ef0892529443e83a90e960cf217dc67f294a0c0c41986a712ae457c03b82f31b3e0bec6ce431388220efc29241c98012072430b86a30c2a0c4c18b95bd29e21f7c336833904d220cc6ed8ddd1ab649fc06f850d0f7a511a19cc3292bee5dd48f78897076a24746828d2b06662ed2189c6170d460c4c13488331bb6363c6ee83af02e61a5c064920d041a10bc6ad426ba406226c44f884d04d50c4eafb889b113e213441982c3076a0c4c68842c3abee227c19497750bbe0b0c3b08d9c858757dc44d884d113e0b0c189c26b1a55072600481c9062e0c0c0a382691066376c6ad80df020e103409841a18cfe20cc0d0430988225bba0e4c1c9060720cc202426990662fc20e4c009039219fc353895722be5e9cb2c8240839319fc13441478cfe072202bc79500ae0c4a04fc3030b0e196474f809f03be051c22c4303a01a432c86681e52f790bc619482b1045e0ed4466420f884606542c581532cc65ffc444915f127253cc1079534855b1a0430f82ac84d7045413542d5876a0b0a164c61510390b1eafb920318ad0b0e21f854085770f8473342ad832e13ca11cc58b04710926158878f0f02154c124882a854b18742f886a713ba363a14ec84d04d71d842ee82f084831a9c4ab915f2bee376c0dd8d8e8467255c4ac915f111657dc213422b8f924ef20edc571092a135c5ab41c9887a16aa0ddc67d0a0106961f694f68343457cafb8ddb05f637720b5c7ed0c8a05ac0b2418b8cfe0902038c6510d3e16441d281a1034a114c038415f8aea0e5a0accd3d09f9045e4198116829b18541af4113836a044a0a5c68509f504661ca8032821b06d40af40f98da20d2207ac0ff1b1903ae0da809c81c306d419d40cf8a320dea055c02f061100860fa8020807b13ac7734023807a02aa006c023021a03ac00684e915ee45c2006c0eb01c2008c00695e3019e043407a80f90d56256444589a305b245c45e487bd0ca20f94119410d801a043407080cf0046578c65a8bcb30021ef48b889a122be57e418d8d48821b03840678023001a578c65a80f501f235c4355865107ca256441c823281f3129c5e5857d1ae103d6340867d1969033e00680eb01f2033c07c80f501d61a0400680e1056a10f400a8d5c819f193c240868114221a544ac888b1346033a07cc0f501d600340708bc90b0207a207ac00d01d61a0434a80f508ea002207ac02307ca003432880eb0d02281c4ac89a30846207c3de823281d7008c00695e301c219fc5cc800d0ca2008c1f295e301c2002c656841d055a0ad44ac843d1346) (ReplayFast.packedGroup 6 0x19fc00f86a70342255a055c04129e219bcade87e50fbe1e54a528791003e043404e82dd00120f84052806b00ae0634120861501a620cc33f8ddd0a361a9c2c591028083033c2ba810d019e027405280ab0cfe010407f801f05ba002417988330c2e09ac6fd40ab819e15d405540eb8fca01aa055c04101fe0434067809d07c202ac08d867f05e618540c680851026205c3e880f08157010407f8833019e57e48af89571136231c44b8105087e007c086809d05ba002405280eb0cfe0bcc0b586150c2e01841818ddd165e0ebc1588421019a0a2cb54885f065e02aa086c0cf003e0104086800908f253ec0b280ff0f02035c4198d50821b033c2ba80cf0082043408780ff062e20cc00f80411b82354433f8146821f20cc067810d003e01046e0867f04d60bca086c0cf0082043418b80ff2bf2457c4ab8833003e010433f816b1b7e16040d7410d8082043407f95bd0f2253c4a5287950fbe1f94332866f00d6015c18c874b09561eac2c0970f1066007c02085ad01a636e2086c0cf003e010433f82f30c2e04344198dc2821b033cafc915f12ae19fc0b58833019e007c0208d511b7e27140038cce819f033c00f8041013a029416e8009021a043c30b811301fe56f4a5287df075609a2089c113019e027416e8009014a043c2c5810d087e0a1c10a413d889249d424c925d233e1e243a988730d95044e067809d05ba0024052810f0b16185c086867f0d4e255c8af893911da16e4109410f803e20cc600410d803e063c0cd81e704d1033e00f804110662f92044c3210b31007e16b8041003e044c044865f00120c8415b8c448113007c02083211785007e0208089019e044c020920d003e0434635401f821e10a419182c101ae1e048fc86650356007c3f282ed023a041407c804100d604f41d785692c4e098209ec06b04b9033e089810f085201045c380cf0cfe197c1918be90012083430f915f12ae1a9c130831b000e03fca368232822727fc087c1130082043c190809d027a311433f865f02ee002209ec10f013a044c0208323063603fc02089c5020a10fc610813d08d2326a087c27d0cbe002419083e50226010418d80ff03b619fc65684230aea10fcb3882f31aaa185c30e8d57021e354a0edc041063603fc32f811303b619fcafc89c522be168c2df41db8cbe0f940898041011257e44e2920d22be334c4ab867f021e16942c741138cfe01040ed8321013a2e1c5ce8bc30226107c32f8009041a187c107889722be2fac44589a312ae144cbf586a7029203242b485ed04c1076e32f80090642113402081db178615fc1918207014a03fc24c87df05ea2f3421f8a191789076e32f800903b619fc191804104a2099c18d80ff0467083444c884b1136231c3518445008208cc10387df0492066cae485f317761554145424997ee162c1244233976208cc5f1426780820c0ca52865909320982128c041041a226c8af88c712ae1a9c30a861706062fac5dd8bf70afe03fc119c1150515083602095f7041a2f8c2bf8442841b0104a52844283b70f94190865f0cfe010400a80a517c62e7421e95f70336225c445952f17d2043c13081db0849051e06f876f0666219c083891b123a457c4ac82130bc21a9a087c581028d021e1d98308800f1d442c0810f0902193404384ff00e6001c90483852e29076e30e8b5683a70ac4b5e41aba4da510c1064181afba45fa0b5c61d0b1d051e3a8864d09020afc14b40d7abf2041421f846481a710f40cd8aa116ad03468a981d280df01bc0d5407987a65c5a020c041028e0c8c03c4041828e0c6c0a3865f00120104069867f0642035c0b5832301a105ae5ea8b85055a2e6a06bc14701a60c84020867f0cbe0f94191800901a25e9c5ea8baf17822e6c20e88972f1a520c1da822f11a62f743ef82ff06ad034621f9203113a03445cb8bad1766106c06b40d1a406226c46388971116045421f82d513ae2f145cf82b122ce5fd4bab8b090a160be4068832d0f0a1e0c3b682510639034e0a3811d0cbe002402089ff064606b419080d32f4e2f545c28baf178210741338897113210f40cd83b50226187c1178bdd11a6212c79c81db06ae0524b0a8bd881a710fc9018115112e227449980d3175a2ecc20c80d785620ca41fb40d386820b545c48bc50296044c0ca83c3045e2fdc7a980d31ea101060a38323008201e60a380f9294a01363f783d5088a1484a36908d22b901060a3831b028e197c004816b00f206b4191814706420474222969701ae013402040d7820a3d6c7a78195057227141854079828e0f9419181470642047432f800902d61114b4b80d7030215d4083807913f232fa03cc341033657dc44b888b2a4a326403c83b51eea3d4c13c8242830304740048a230cfe32ac6a28d03083610f40cd83b5290615d4b388b571f063d4c2f18d490b0250f47c040d7abf2457c4ab889b118e225c45d8105087e0c841a081810832271490682b124b20be43c0871f0cfe087c8fc97570a1619943378329065a1d6c3b68c9d19be0b9c11796d30aea163c255885501ae2b6430e954b1ee90606afc915f12ae041421f867f0aea44fc2c78ad90192187430b808304d608cc16a83cb1abe16040c042339a0e342c0878d0882d7051c18d814713fe197c0b582af035a0024191829d054a08cc15b8041823a0dfc0208c568467))))) (q (q (q (ReplayFast.packedGroup 6 0x2c6fc80c71a61027e00585870062002432281ef07ce0e6c5f08bfb182630345df824f029a15ac04f40c7812a0a0a05bd65922be105cb01407582de058c0634031806202dca6693892f96563c1f0800d00ea05c42ed81a32d6a07ac021831926ed02de88880b681771fa453440518caa014205bc00d016e529418d800b1b8e36f418b83191ab25c04b92971e816f003418d800d019e02ec05b803101b1038619995e92d0d03660058439063256f4b8087df2eee58a46b240b78016033c05d800d17f60c5ca7883192b7a2f443368bbf0fbe066c4a788db11a602dc3de87c90556305a067c00b001a033c00580bb1bc2003460280311ade041caf6889711a602dc09d40cf8f7a1f24701865124fe19b4a7840bf87ce2d3205dd4a50019022620e86890ede497c1fa837880630c5c006d1110016003401880f517c2021600580ba8063003401880850112002c5f78dbd020a57b444d88c706420c8c6ac828b1a3d0216005800d0062021405d80be8157066c05540bf80160034018808517f602fc5e8800b180a13dcafb40bf8016066c21691591826082460b80ab8b16137a042c00b17de36f46e3843b0336041410c889d082e11cc04e8d59063e5c02018c00d006210b40b883d9066a4dec0f9909b299a4e2405f403180162fbc08295f91136213493a83030f0219648ad8dcc801b02ac3288085006202ac006800b002a00d46cc4031815619440068031010b499c24186bb0cda160c0d240318872113420e80cf013a57e401a8897001622ec1d8865102e61a5c1a080152e021d4c40c88170faa021418f8d6505c600c46f680c907fa59ea067c00b087200545fd91bb17a20ac408a80d281574444005800d0872033c0558db50b160d04b2c81071136457c44f884d11ea571c6d891591a9e575cbb0927506061e0432c915b1b5502ae005800d019e57e444d884d006a04140558def24ea0c0c3c0865922b63832055c00b001a033c20e809d006a57e444b811d113621344d183bf020a10e42c587c922d60ba40558f6d22b20c44bf1831f1ebe147469d40ab8016162c8b586850f9203641818d650a1a0ac4bab80311bda0d14064869901550366005858b1266185432c85af068a5d5c6b28d7724ea1e048ad40cf8016003421c841d2222305c5f08115019e304c8ac8bd10562034c5fd83d908921fbcb6c920281a7107419496db2bd9033e2c5826c801b44444ff800c80d3002c034400d8016003460240ab8d0a1f24499850b22d613042d9400d8016368c21f8105083a00346b782b10156217c19383291bc20f6422497788157002c21f8897118a57b417e96cb1bc1003600580ab001610bc6d1858b0d0a45646ff800d1bc21fbc181927b0c2a11642868149045502ae8dd8e02813b10dcb0295f880d30bac6b240319176138a00fc88b08365fd45b48306801b066c26f400b803e00340058317003e00c409080fe80c31fbc09e400d80c201a40068375087200c400f836b003e0f345c3406180d20034018806117ca319c33f817729f63712006c01f001a0c5c034c03101fe01a401885cb01fd01a600f803100c207445f24031803e01a406783c1006253ecade80092082187c27c4031819e01a400f81c1003e01a408080cf015600c4004816508c61e0404e8ba6819f007c03481b501de53eca5284a5001102ae00f89f4813b007c0b08cc680d301a401880cf015653eca52809d0011033e018801f001a0c5c08e8f7108f210440d9867f0442033c076812505461aac50386150ad2554c18180e703d2034a067c115198e005465f409d8822007c0d98c23024a2e22034c0610062007c0ee8317001a31246129521171500c600f809d0cfe00c403480cf0e52007c0068b8301b2001c1029795022d036600f8b8f0232036204ec01f0cfe01a4394801f006245640708479062e01a406980150139034e23c8411003e06cc18b8bf509de2f52067c411078227d4233817f001100c61a0801f01a61a7c3f68031019e003434c816529f20fe44a88459069649340c481430c1a184c320894481a70024034801f01a6003433f8221003e27d43948b9081a701a4004915901a5039e00f82210cfe10440d9825f01fa2fda069c01f0442057c00f818a80d307cc06980f10d3e1fb4067859123c618dc073851500d20a6c29f91b681e3018400f8009021a03bca5295bd035a1f7c7f380f1032a19fc2c982b481df0184077410d81a6007c006817314c60c5c030801f080a19fc35589591346255c8af83410d42047403b81071f1e3d3420e881f0b0e1ef41a996772b164e8c7bd40f19716080c5f840d380c2034ca7d80ef803e0772069c0610cfe007c350800901a612a4354895722be03bca5284a50be903be03080ef003e5a02069c0d3003e456400640ef803e088460040d380c219fc00f80e101a625644d180ef001a5e3a077c01f00c20d0433f80cf01a625644d18393001210141108317069e367a069c0cf0012007c23d86ab180215ec6fd40cf803e071c018800c8157007c1bf80ee813b007c5c2867f044213bc2238b91171e001c5c6406180c2197c07c801f00120c8c18d804d023a06b47b88fe7032a0dfa030c01f0642003200fc0cf0aea007a020d4f10cde56f43f287910306015a00fc041062e529400f810d019e027416e8009014a02ac06988330cfe01840a381fa81a7) (ReplayFast.packedGroup 6 0x5341178419117a230445d802d116e235448c88f3109e23dc0b28065064e0d52032c7c30f961a0c0a6822f02e6146416080fb01be05740a785a90b4e0d5c0bb80950af214a426a82850a4e04bc3b5872500ca143c1534089818e0c94100834f029a08bc044432787e2575a016c8bb11ee230444880c7064a08041a7814d045e106428c82c101f6037c328802d1e460f64085832686af16a42d386591e4a4e84799434fac02578444783f3117e2ada100c0c702fe1a2c10088c11122543a100c2c1013e5a1a026c419009a0802192c325010a5294161432585820c921a4c3490556038c0b0434981be036c0b74235846a27b40299162868b243435b4343a1c243942598eb8867b0eec1e0828682a7054c106433b81ba037c00e4327864e0a5a19cc23304320ecc141432f8312062c0a681a102be5c2c184d18b06110c9eb008282863b053406e814684e70c747288f7f04e63de218ec31d1c9a09d4725431d8502150a188d00d2faa5dc4755430f89ce4cda09fc5c5027d0c2e105926b18cd0aee15d838116c611aa175cfdf05d63a3a178d55105e10bae0db8fac85a73f740db8faa85770e0415d84c5095a3b4a15dcec5097243c212ec43903c310fc08c418f8cd24d2a0c1c7d908c1042e21a810a81ff0f7c40b40f98cae2062060d5f915b2225c041888b2c9607c2055c0c124ce0d040da80ab0c921a3ca2a94530d7619b42c18009032a03e437585cf24d20c3a07cc0fb003a3f6c78386212a925592055d267003a05441a081b5030e03e46b98d3d1ac2064c1db80aa81f3054493380ff1a7a03e207fd70b081e222207cc1b51aba189c7d4863d035a407c6b140c1803a03040d9970b111a24d446a87c902960db412e920703a103060a8868d2d4e22248af846304ba2a74bef82b506360702055cbcd012608f200ec0c11962007460e81830462195c69e869d195657646578cb501f232b415d82dd196e02ac65c40f983062e6469e8caf01cb11b4043401d836a060c60e801d1972514c65b8b99020e18f45cc8c1d03061aec2c28cb30126189c74580e51ec900765cc85db003903060c1865f01f21a3c06081e1183903065cc801d83061a749278caf1972481444c884b113621340cd82311956041c0608cb101f2176400e87df0cc232ca07cccb701f2197c65c80ff063632aa07fcc1d032a060c34e85d90fbe03fc8c240f98306527418d832300a22e642b48cab192e32cc082843f012a5732021c31b0085016620f94b305a50136447888d117e235402c404386460c84026842900865c740268429008650ec14d8321056a0c8c0c780f5045e0ed4214965507ca401a021c04d056e0c8415a84290646063c1578091010a03d4b2a822f1cfe010cb6781071eb1013615b8321056a046c06d841f0646063c04280f5045e03e4026829b076a0bac15783e52ecd0bae0a8972b05d50c1e578953b24e50bfe08d82b7031e0abc048808501ea05441e18fa11d065bf4b8342fb89260bea17ec0db05950bee06d8cc485f3274473881c31f2d0bc67108e19036e388a104c419056208bca5382cc80eb0ae421e82150852107417c812500ea08240ed82690f920c6c19182b705e204f217cc2b9042a064c18d82b7064604f41b188df113a159a17ac32103b5010e02280431d4d0bce084818e85d70ca40a89740849f0464127826c85d3480c08c42e789ea012424742e3a0e2179482b42d1832a0b4216fc105087e5284a87400b80165cf216bc00b0a1100ce0058032818b002c06242c980164772163c00b0ec50b0e0059700857f002c62942b980162fea15bc00b17c10ad60058d4e855f002c63142ad80163012155c00b18250a96005862a8547002c41a429d8016385a14dc00b1b310a5e0058ce4850f002c6de4283801637b213cc00b1bcd09b60058de084d7002c70642698016305a133c00b192509860058dee84bf002c701425d80163602128c00b1c1d09260058c848483002c59f4233801637fa115c00b1bf108860058d588433002c6e9421580162fba109c00b18dd08360058dd4840b002c6eb42038016371a0fdc00b146907ae0058c9483d3002c63d41e7801630b20eec00b1915076e0058bd083a3002c6b241c7801635ea0e0c00b1add06ce0058d7e834b002c62041a3801635020d0c00b1a3d063e0058d16831b002c687418b8016349a0c4c00b1a61060e0058cba82ff002c6774177801633da0b9c00b14dd05be0058cfc82d7002c66c4165801633fa0b0c00b1755057e0058d3e829b002c6544147801634ea09ec00b177d04ee0058d34824b002c5ca4121801636c208dc00b199504660058da2822f002c705411380163032087c00b1b5504360058d768203107c54640c18776064c21c8105018103fe49f889f0acd03f620b83c515d903c6bc582d881df03bc64b80df194503be06d80dd1a1103b6076844b283d03b616f94ec81cf162c30c905a81c3529493a834301e903663e482c8819f027c07040c78062002403a94fb004a16540e440bd801635bc6ff89231b4502de29e940a813f002c6b797731b8d01fe005976280eb0c8418b803100121fb408e803100120c4432280bd06c20e2ca2e80310012191418880bd06c25454217838b08b201d41b391592b1a161c03f807303de0f9c1d8839b0412122c0f9869f21de1ee44168025101e10cc1b4809f016e)) (q (ReplayFast.packedGroup 6 0x29606c80271be603cc058868d084608ac34e8c7d014a225c44c888b11ba598c0ff81fd057a37d406481491b7e34f432487d916ba03a42ea853b032e12145fe882701da57c44168d9b1ace1f7c78e82631a51029606c8027021e08aa013c113004e031408680f3016204ec0529167019204f46a9818305b2372408b811301e602c401382d91b92160c062418382262f9a09ec0f30162036c5f3413b8276009c07982bd016104ee089810d18d204345c680f30162009cb858c87006603142c191672be2032462581178efa52445ae41138226009c07980b1022e577460495f1064235ca08bc0f30162009c0868c87171a57541908c4a822703cc05880272c96060c0624027818a22248af8027021f57dc0ed410d8532031607980b102260434af8888f117e036c062841f064604ec0e78042821b0c8408640f3827a03cc34c934902924694064811722b20434062842906360c8ca36810f027603a41da8329041104f606c822b022f52dc079c0f301b2045c6f9813d1b362ff42b7850d0d3a209c18a882e827b08c40794117852603ce06c822b00860364115811702260c84491810c81b3077406c8d3d01d245d409e80b1082a088c11d8033077603cc324863d0012081c60496691c0d03ce06c813d03ba03ca11dc0d903ba195c0794223a96e036209ec0d9296e0364888813d006503fe3a980fe83db18f40f641dd846203662268113010a036406380e103b90366058811301b20314af8888b11ee021c074823b086e088a11dc11301b2031405895f1111623dc04380e90d1a036caeb8875294a0ac408740d9887202c406280d90aee077206cc10d047603a406c839b04a1036606280b1021a08ec074801506060364135423b818a104408983b3062e02740874223a94a043a103c19707760e4209ec693027a52aa078c0f11be5061625086dd0db6128c00c801b12f905f64e8838305f105de1de8db882a7054c1e283c30405054e0c483c10341002e00581e70426056c133400b8016054c0b540e1810a10e4148965922be23d40bb828d078a068418f80e1044105de14384172bcd03ce0588d3d01d2603c20a80f3180e2f64901845722be2f2447a8111063e2eda079cd3d01d21a7420a81771b4a480c079915f1ae223d4085831f1a6505de69e9175030904f631e80091a7a105c0b080e8816305dc34e813d184e05f4668841d040e33d469e945501d233cc0588329076e052c3e4948c82fb05f413e8ce6840f05f432f8ce6827b04f40bb417d82ee05f40edcd3d01d105f620b8177027a309c34e816119ea517431e87ed0cce05f41c541618776163209ec16101d208c409e8cc282c308c4661869d240e1ab467a87812406226c42681610c9633cc2c581db296e33c20edc2b3240505861188cc3301e2e8c4ea8cf0827b10fc08a821722be23d444d884d112e24745d18657301e33c4b9b83330f0232cc2978ce7082e044418f8ca081e7480c44e811508e62c2420380e981d2376413c80f30526337207ec50d1e4d03ce0748dd917e609e434680f31b2203f46ae90ad05bd03f607483211bb103ce074831b1bb103a65f980f31bc603a46398279046236442b78923048e357418f8d2281e752dc13c40e984f244445f982c519b9039e2468ecd091502960fc80b12d4d01d6042805680e301d402bc0710556015c0b080e701d20ab4176868b023a143408a9203112e222c47480f3042a0b74052817b0b1609a2079d70b04d2194423180151eca05ec15c85df23dd03a622b82f481cf01c41558161056e53ec18b94a502f6076c11182b880e301c415b94fb29e25294ade879502f60ae43ef87e5033601ac02083190b020cc409e81130636125415694831fae0ee410a9593206901c60b0842300ae039c10a80e9055a480c44b888b2e1609a4038801502f600d415c40e9887e197c190817b03b6480c158889708ba222c15c970b002a09a2073c05705ba05ec17683e100c20ae40cd95f71136226446388dd01ce081c19187df027a04541cc40e780ae0b740bd82ed07c2018415c95f722be23d444c884b087e05840cd97ff029202941348423055a044409e80e708fa044a02bc16101d20aac34680fd024a015c32f827d02f65ff410a40578d1a049402b82b72406225c4459467042a05641934057824a03f415694fb294a53c43c895bd0f2a05ec15c81ad058e19b433787e500d60b441dd8fd32ffe015c134880502920f3a074c161024a03cc231842304d2197c1569207057203a41dd8193042a0fbc3f840f381fa04940bd82d101e609a207ec43f087a0adca5282b881e704940bd81952b965ffc44b8149111604940bd95cb22be23d43459467042a54bc0ed81950fb208ec09e80fd055a03cc1ee81ad2de60ae21a4c14d03420d440a34327810a012e15682b9024a0eec20b804a864b0c94101841502d50c96208841b02fd0c2616181a10316051c0a68189061256fa167c219005a0882153c069050d0a1618f80fa840303ec0b68f0c834f080c0bf978d04bd05ce23880c282e3042408c416d86760d240e340ab815608820b2c76d059d057604289b30405053e194843d08c61fb412f80012342056c1c497fe825f05c40d3835c81133f5c0db8fa480cb055430d816c805b0c94063802d040605ac21c95e0805b0224063832504020d3c0a6822f2d0e031c1928201069e) (q (ReplayFast.packedGroup 6 0xe4080810900a203e419d810702263be4ad994310f5503e6080810900a200e419080ef01be0cec07d83230f52161408380b31df250bc38780f88213040419080ef01be0cec07d831b023a041c0848e3481f30c8c00180f880a30c6c191817500a2395201cc32101be03ec077831b064600e408e81130a5e010c164843f0691044e083833b0f4215bc77f4109820e047419d80fb0ade3bfc3d485851e06024c2c3819903fa094c0198f011dfa3bec325863f044d00e619080ef01be0cec07d831b0646040408481130072055c059812d1c821e8413a811d1c8a38e471a855d279a38f20abc0ef0642037c07d833b0202042408980390b0a15bc71f8f3b04ea09fc7958f2f257a40aa01cc109064203bc06f833b01f60c8c3d487a5025a00e471f8e430a3e38ec27886ba825b02cc11d8e3e822703bc08080df06420cec19080fb02ad0426048809500a200ca080c32101be010c08280ef067603ec18d972881bf0a4c02b8043085203bc190831b064659542b78109023a10fc7ac8f6315b22b2c3d480df1ece0a040c640ef863603bc08e81130212056c0198321064604040488159025a071a0acc159287d04b60ad803306460c8408980ef0202024408492031612226c3c0886f118e04ac14580c9287e49d4141410183a63422077c15b00660c8419180fb020203bc0a392670259074e0a390ad1611040619183210226056c08480330122040418d811d048e15a408b80331c9218ecb7e800900de0eb2080c1c702da05bc20f80ed02a208bc0e9810082b70c840ad81c7010a08641918147045e044c18d810903be10a4b2a81e5823a3d620efc1130642056c0e38085043210641918147045e05b4b69929f1171056e089832106360c8c0ad80fb03be03bc084972883bf014404a811300a2076608b8ad882b71a4c006815a82270c6c0218113052633120add4770011056693b8e48822707e40ac803306420c6c08980fb00860c8c09685850c761aec789803302b6024471b8175061e3bdc2aa8f1082b715bc689415986420c6c08980fb0086055e02883e5293a195c3d48f15102e3c5c0f681991e22513471b412d836a02cc0498e368223107ca6a410b8846108400e410387a20182071c19b2c360442035ce6d0d5a2114a4887f500d502be578945124e50136071876f0a55000e00181d903ca077cc079267015e4cdc0048a610ffe200c230804d154e040c0f682512085040e82a81cf208d02bea3b866707165134305409f820e03c47b0408d81ba041c2b7812d10d621b48af888b07d65822026c2e31fb9000e1ec804b07c20f94057808d0382042c0ec81e50762020c0638203013e4e640bf80db048206d4346804d02ae056c757900f1f9e040c001819b12820a92046c317015e0f94046824f023258642a8410b815e0f9413640af8762012c08580af052e1054b16410b809602140ac40af811a105c08588f5002e457c138408d8762062c1f083e503420b5c0c48159029a02348d0815f0b2200d4004408d87ca06241f08159029a0b5c0d081d903ca077c1d891a102be023434a92ef2dd20f243ff80af00e656345308008811b062402581a108220c22013c08d004d098e264802684a7132c0134251898e009a04ac095004d023e0478026847715e4013422b8ad6009a111c4c5004d085626180268117022c013420b899e009a104c621004d07fe30c802683fb12fc01341f1897a009a0f6c4bb004d078e25c802683bb12dc01341db896a009a0ebc4b3004d073e2588026839312bc01341b1895a009a0ccc4d3004d065e26880268307133401340c5866a03120aed60102b9034e21e80d282b31134063413f83ae04fa006c2ed0019053e38282e6827716042f64125878a0f041dd8d18816b082c1858c3680fb1a4c9308045132d00963828538802f005c0cc863d0fda5174092838b00fa499c4a2401788c6005c3f68001029e012c09d869f03c653c492794f9023a041c1fc80b5004a0d2c8de91bf04a63d3a012c02508b21a6409ec0e1006502d607081e8804b061c0058f48802f012c09d869f0cbe1fb432280c729e2493c09e8025023a041c00b82c30392203c7b38f5b065e09ecb1880b51c91053e32f813b029e031c1248203083a481ca7d846304da046412f87c902b1053e32f813b040605fc903814f04d90606101826d049211bc0bf40a5867a02920acc329076e064c0aa97510acd04f61f384d8827707b402b412f8c4e009a092c69b0689024e0498026822f15cc013411385f60cec6a4410fa5720ba2086c1f1036200ca06cc0d9004d03ce8ed93fd0a62478a078c495004d03b60768321010a088406d80ed01e206840488e530212010a078c32301db0214070820281d3009c04982c1010a07e40da815101d2396c98e8e3681d30604782970325b103661a1950b1d6a12e486f40c587a25fba04bc097004d02960f483b3042501c628182bb004d015e042804b80e2012c0ac804b00e2015c09780a4809701c4062804b05ba0292062c27d00e301c402b82ad018e085409283c10822031415c92070b1a05ea062c071055a015c0638125042a0bbc15b83472b7902c601380b30a8d01c602b829f00e1029602b803102f5009e01380d9014a37dc41394f8814b0364013822b1a7a03a401380d9014a03cc058851901e22ff2052c0a501b2009c6f982950455) (ReplayFast.packedGroup 6 0x8cc046817e814303840c4407f801a02f4054858500ae160405080c70066054c067831700fe53ec2c68008817b02a42c280570b02028402580c70066054c083811d017a3d72067c04b0ad206241198057018e00cc04880cf02e204cc435915f05d1033e0258057062e033c0e040a1815216042c28057064a028407b83b101a22bb42c2858101520284091811102de012c47b888b22ce0c5c0b64111828e034402b81212cda0442091c5850b0202a405080f701a2015c0258123029a05ac094811b08da0c4a094c585009602a402b8581014203dc0688123005a0c5c00e412380ae012c1d883252b7e222c47b8aec81a3015c0258569031208cc0bf812301ba0c5c06840f78b0a012c2c080f7025208cc06e817e825316142c0804b015203dc18e816d00ae04a410c83bf0096041c18b8824825316142c0804b015203dc18e8057064a03740b583bf2c59044e18b811a81ef02842c280570152012c2c080f70246044c0a3802d0319048e0e0802d0465044e2c280570b0202a4050804b01ee0b3c1df820081ef161402b80a9009616042b480f7062e03440bf816f02d6046cb59957d0625034602b804b022608cc10181710d160342089c0570096044c43781070261044e44788fb02ba044610c8313024103de02b804b0ad2051c0d0814d0d16034418b82f28143161402b80a90096160401981530222080418b80a11e1a5a5407b82e124960c1c1798f5c81430bfc019804b063a0244741817501410446054858500ae02f629183e8815316142c0875506460c7c0258319017a044405496770cb20f9c40b81ef11560e8a088c13d009503ee16381ad063203ea084d541054625344b74101814a09b41db820281f7012c08e90f881f3015c143406580ca22140a540efa06a40dc0f18e8281d31eec03340df816a037c69083b71a35037e935817681b700c400440d39d9606c476b40b1a1fe445c0eb8ee2815f4194129904480d701ac7428e8d039e3a1a055c085018d0256826905d039e41fa040c20d050e162c11440799ce201d62f58e8680d701ac82481d720ad01ae0fe8253208501a634d91e280b31914113405180c60e349694039801e123a003c00700960c8418d8323001a00e45d78bc10a5e1e043d0805900a22f6a02cc007296e012a01cc007009600e43cf852e80730034003804b06420c6c19182930a5e40ac3d094b725ce1aec347927d0072016408a8069293a02ca034c07127423d5c1d0827280b3599c7fe848b00e10146115876f00a100e65d68b9717720ac4115850d00710146003804b064652740598033012e3b843cd8ede80731dbc34481112bd20132006c00724ce012a003c039296e000e191831b064200e40288341000e00340018043020a0792006d787273252fc121944b0b02599c04a8107033d001e0218323064206341588003000e014420e8341063610fc08283e5001a10a4af1943b02be0b5c3e488e711722344166835b0192036c0a48ea70299000e00383e5000500360c6814d0d1a036c43a92548007010c1918321020a000c0c682b1000e0034220943b29b60fec0a694bd298900360218323064201440828003031a0ac403480d3002e068a001c22d00a2010c190831b0646000c220845b00d202bcb0c95b080070144117800700a2010c01c832106360c8c08e95f9112e222c4d1802100b20524b53801d001a5c5c03c8163061a002400181d52d2e020202cc0590192459c9b7801c80b31074753801d0d1a5c2c09d81b2804302540ec40078072016434c9349064201642148051068200e434c83230356010c18d81490042069415f810500d601d43a88007028208fc7ab4075845e010c158841d076215341ea81e880d7010c02c8021020a0c8c0d2805106420afc1178429068200e434c81ab063602cc035811d1c9500861908059085201441a080390d320c8c0d5807502820084055806b08be110405883b71d0502ae035814908520d0434c81ab0155008602c805106820c6c03a823f06960c8c0a08149064210a401c86990086037c050845b234e2544186924d0b0204147248f4f00420d640df877326e63d94108914881bf0144021832307860edc0af818b087e1a143e4907d093a002203ac0590072001c03a40b18682062c15383c3016101d6191806b016605241908059085201441a080390d3206ac021831b015601d41e183b728da062a055c34100860ec41ea843f020a072c0c982a71cfd01d6082811d1c9d0166028841d0682010c01c8321064601d40a6818d034a037c34682b101b657c402c8889111a1d9ca2c8935031603a405580ef02be1f24bad849d034503be191814d0642063406d80512be203a444989ad0d1a107401c831b02765f7492582f31e9102ae98e8671030d01d603a8051068208bc19080ab057d01d6028841d0682010c01c832106360c8c03a9787201a03bc73f96fd01665c1c7ce800b2dd605d495140ef825203e40a680ef031903e604882bf03ce03beb6987592be101d6028834100720c8419185810f4e02cc03580751cfd037e0a68151034901d6bb6944b2886002c7378b0f1cd501ae04a80930349014602b8051008600e41908323034208841098091020a0ac4b5b9203161221ac56c889b0f0204ac2b488c70192048c035828680a327fc021832100ea05acb66822080730c8407780df01f6)))) (q (q (ReplayFast.packedGroup 6 0x1e0441486ad105e160c00384330062002a02fc89b109a007c026c1150a1a0182020c0050d3a00ec3c088290d5a20bc1fc8583000e100c219800b008201fc5cd8bd70d16143402f81a9074e052406489e923b6013444b88e90b12195c00b93610012162c5ee405f9112457c026c0172f4d01062b4803117362f04286804c806301fc2b481150a1a480c44d884d00621582005c7df17fe2f6c5d2800b17ea480c20a833f22be2ee447a831f1796086c227403b800a34f42b4807f000a160c01d80410a1a005c00497a701e20a3a020c0050ad201fc2c180fd00772f6c0059203113621342b2803181e2007e00b817a801704545ed40058096021403f80310ad2007c2268439000a007400583250082030c02580170ca2002401d80c10762027201dc0f5006a0a6a002c01f089a012c04280c7000a041402f4005803e11340258085018e001403f8569010604748ac8f5f0196495c3d3853d0075007e025808500fe15a400f80070232031c0408248803f001c00e804b010a01fc01885690016046413680bd0301001603f80310ad211c4002801f06420344005801d014a046413680bd8096021410180170ca2002406082d507ce0622052c005003e0c84025807f006211c4068800b010a02f400e842304ba029422740bd863e0b0a052c07f006211c400f80d1000a0c84005804b11ea457c00b80092bf257dc14d401f800a012c03f801f003a0c84042800b04ba029405e80850126035c020823d032609b202fc2af01c2046200fc00522b2020a002c07f0062012c2b480830a32041c00f80cb000a0abc070800702310016025856901aa07ec21f82b10842021456c821700be2c245658213000a00bc44b832d06561e143c180cd11760874182816505b50356025807f0ad20202065c2b501020afa00fc04b020e11c42ce80d1003a042c34682fd010a0b2c15a822101aa032c21f920315b2225c002888b1346007cb53890b08ee11fc37d882281a3544406d408181262b62032cfd700873f740e78fd4808300742bb80d0801b005c00480070086036c025800b00ca015c00e803100fe020418c87952b7a0104075800c810309740408423006a066c07a97ff01c6052423e81a081030a1c130829b2d925c2a032c057034e09b2021c007002e0024025805700860494101825f00ca055434287c90632078483e4031800e005c018865b01b6007402b812f0012002c0a682390101053612f820d006a0982018c057025e005c0048031024a036c181801d010200d411c82608103015c0978017001203c404041258096038402140318096005c01894a50606010c0018124806304bc00b8009000e080c12f826d034e00c41258248825f005c004804b0c2a04bc0ff826701b60c0c00e826100ae57dc1068897006a222c12f95f1064206ca097c12f04120a72092c25f04aa080c08c81950d0a1f24bad8f190acd01960c482030492019412f40df824a037a0a3c7a900d504f609e814681af035c00e414182824112028c72300a1051e0a390fc82971804a354147a226075c76f41419d12075c829413d827a06c40f18ec6827b43cc1118ed4827714e42de80e58da2039400c91c0826b41cc747819904c607c483d904b066e4162099ce85042a3a32098ce6903ba398a096cfa71f56065c72d412b825a04ac11182151d7504b68708eb904a6439a095ceb5032e438a094c2232091048e7fc82231fe1044e0898ee882434994250411b901a121a089c1e3223904460eb8ff2821f44c41118eec821308541298ede820717e461941018202040c0f681fd1dd1040e76a819922390406776913703e2448207bc0f71dd23b1c1288eec81ef03dc8828199221503de1298263226d03b60768ed51dd2072476340ed81da44140f890f281db098c0eb911c81cb1b4c2428516815f02bc74440cf819e039482481b120ad039610a81dd2085037681a9033039e40ea030c0f10ac1002e00b800b1cda529418186590942012c004811d013d002ea5280dd0762018406e804302a609bc3f78017076200743a98563102e002c0c386150cb63ecc7d5810907820834102868d041d0376061801d0206037421c868d064a481c112858d040903761248203021e0af206bc15101d9007602580dd0236001c0bf8085064a05ac06b801d013a0efc18f814c81af037408d80d7071e0a5a06ec0d7294a0a5a06bc04b000e05fc04280e502d50136345952f289e0132052c0a502020922068c0ed02d5033e8299045039e4192061c043296e00ca021c0c3057e010c157804b0842033c1248057013a035cb6580a4819f000c025404385da010c00b81eb0492015c1098035294a07a2061c317017b0abc02595f922be23d40018057042610fc12481bb063e0692054c56f0465020e03f8586805b01fc006802d009603742b782851e2500b60258057043208cc006802d010600cc1e083d7063e0802041c04b001a015c05e802d84660ce41418387063e071a006c04b001a015c061802d046608640728282805b003402580a900fe1d4402b8325005a15bc04140c3815202f632c83028107143434580dd2b7e223c437891f026a149c0418172805b003405480570cb2012c0bf816f005a0074181814d02d615bc14b808711f621bc05e80832c0e044a05ec75100fe141c06192d527460c42054c00d009600cc050809101c2) (q (ReplayFast.packedGroup 6 0x42241c68139017202f2017d1b921b238b4028807f1f8649f48019089071a018c45788b123ae220402c85db010a17dc04092c30a7e4ff47e68f45216e4d3401786ef0da208dc8e0834106950166028927d211246e486c8fc32006018c459885b1c5a0344898803918da17147ca8fcd024e5512028d1b921b201047169137041644c4298806721120144a1e80090bce400a028c7231c5a176c04286770c06400c1c68063116222044a592c3015a3f348b69144805b00a4016801080530044013910b00525fe2008ce2d20960994042805b0152004400791c1093e1b4424485bb014900d60138ec71dda1c14395802d2b461232016c7051c5a5fe48e8800f091e01a42988034804f38b439c80271d8e00b477481831dbe0144778916d1cd6022c020853100ce46e48448eb100b2176c04280f30cee00fc30182891cf5022e3868179091a00440078265093e02d2028c02d1dd2060c76f8e2d00a2422419880670e6651ac02d91c1001e02a2033c0410a62052a028c02d1dd2060c76f87391c5a1eb402880410a6246e475880590bb602140798677007e180c06b8e7a80b30024a1e85e71cf5014639c8e2d23b63a8c12b859d237200fc0118e6b04ca021402d402d80da024a013c197209600b4013805104ca38b406880390b8a3f1c0db8fc31ff5014601681971c5a17fc02880d120cd01469f782ea804f412c0cc802d0116009c0cb912d00b2021471691b921aa01440e2805b8276479a028c0850bb606640cb912d012e38b402085310cee180430190891ffe01440db87ad1f9245b489e4059934a435438e943d04ca31b49988fff0a7a3e4c89d8f4105ee02e406a402d832e066439c8059225a00b44d28537134a4354a1e946b04ca31b47ff90890a7a3e4c03181031e8100b60cc819700b244b4716808501e642cc140802d00ce164433b853101ca1234008800f093d00b612b91b921aa02dc7a080850bb638b402085310cee180430190891ffe0e3403188b11166220442d92c318663f247c98053005a4a0a02cc1971c5a0164068807f0126176c04085fd0bfe4ff48448ffb201a56dc8dc805b0dee0a04867838d00c622bc45891d7110208dc961819d06823f1c09b8ab0812700c401cc4a30072128203fc07700fe024c25180398da200e202cc03300fe0162068c04b010614c406886770bee128c250801b2f41034e0988e64816302c4069822303c643d206fc1fd03ba399206dd123032e3b6206bc7ad00a103560c8821f055222cc0c9825a81a3019c0418ec8819b3eac7d281cf1f4503267ec80c91fad032e403874b01d103260d88fd4818f0bc401940c19cee39cc10a8e788017045c115800a817f43647ca82f7228502f612c88af04b502d604285ba80070484001406980d2000a03ec07d000500a60148002815746bc00140a981ce000a052c235000502860c78002813f34f4001409d962a000a04dd1630005024eabc8002812352dc001408da8aa000a043d2610005021634d800281071abc00140818c66000a03fc64b000501de31f800280db18f400140678d1e000a030c5830005017e35d800280af1ae4001404d8d6e000a025c6b10005010634880028077195c0014035a502000a018c649000500b6368848e8043194c001401d8006160c019401781be02d200ac7e92e8d000e001804a801b06c473a40038006007400a8189001a001400b826d294a49d49278e6d023206bc3c4866d013600842a780a8802f00540428203003a062400b800905aa520c1a68118802b0074006802d0b2e00543f794a524ea39b4061811d020e1e2403380a101221d2c7248505016500b600e841708720214161962a803b1d4c006801d07ae158a00ec01701f61d4c006865107ce02fc40b87bd0fb2031c00e8325005a1d9c346882313562244b53814908fa0c64018402d801a194405f87d9018e1d4c1f38817063200b43d5807f006304740838f671eca09440f681991ebe3d840b38e48805b007400687a12afe041c7b38f631eca060c24b802c801700c40258d3d17ea002c0258d3d006a2fd2005c00b174900d620b80170012036c0b080328017001c5ff8415009608c45ed843f002e002401a8be90076038c019800b1772195c07f400b809608c45ed843f000e07e41be800a8077108c025803b17ea081ca318c0e807734f40254031800e2ffa00fd64725b50016002831b000a08c4025801f0ad200c408383170156070417e801c80630014118804b003e148c2b48057018e007418b8439020e582417e915f0442074447a8086803f030c00282310a460c6c18b804b00fe15a4049801f020e5aa200fc04b03a203e4036826c800b00142c1801f222200cc002811d00fe00ec01884390102226442581b5000a01fc00b8061001100c6002801f0526160c03f856900ee2f5c02f8bfe803f00142c1807f0ad2001c01880330082007c03b8bd717fe2e8444b889b1116213402695dd02f6514c600401f887201040028583006200cc00f8081ab964814901817b240e2f5200fc041006200142c1803300fe2264425801f00c3176c104819501e209147eb85f3049a06b2020c07f000a160c0188033012615a4083804108725732020c07f006200140038583006615a402080811b390106049808d01023302018c005023a01fc018803b802e091404f800880630104002869d0076) (ReplayFast.packedGroup 5 0x6f40998e888017002c00f8018801700847e1800a803301b400c80212ff2002a00cc00b000e00840368031003200fc041804b1c46061200cc00b00da0c3a005c0210032002c00380c9003f00ec019806d0a59006e0038021019d0066005803b0066001c01087a900d6037400c80cd0372019200cc021007602cc0189755003e011400c801b1f0e01f2005c0070042002c0a38013804201b401d921b002601ba01ac03b00426082005c03b000e008400580b30ea6033a005c0210016008400381408053016473a4017806a3fd40cb8ff2800f0174010806d007600c40038027002e01840198aa702f9005e02580830dd6123c24586d50a6200da003c051004200c49fe80070076028401488071002053cbdb811f2562046c3a980ef009e010400b80570a9219b453485cc8053013401d80510042018c02480530052030a031c02100620244245405d804200c49fe806d00760b9404f81ad07fe10241b88e231c4238940538e2680b7073400e405180da00c40108038801b00347f781111ced003600681e304463fb2011c5a9004500a602880291f3206dc0e181e31fd1016673c81dd1ced00a602880291f3206e473c81dd1ce9014606980511f82078c7e24055a7fa04fc56e842d0189014606980df032e3efa026c09f00da00ec0d6403f8182048c12981971fdd00360068e72807b02bc0cb8128806b078c0fe8ff8805f3a340ee8e86805b00bc06d802d03c63bba017d133223207f4772402d83ba036a014ceb91d6e077475d40258bd63b3a008c0290022009409e802d023e0104bdb804f005d00b6012802d006a078c0f88031225900d60168011004a444c1058031022500b60088ed5004a3b7c0ed8113005204f4016804f00625eda016c02d00820094017d49100ad00b60088025027a00a476a8edf03b6044c018811e8053009400880291daa3b7c0ee8eec805300a40cb81e3224100a689881fd2225009600880250f5200a2013c04b01064fbc02985c50a7a14c401e86770daa009c0a180770b3500a682c81fd20f500960088ed5005203b40808ee9004a20244018ef1211200b43d687210bc64ff4bdb8ea300a61c0473585a706a61f344c480a30fc100b6844809d0bc60022012c029002203b40808061004a0432014c0111daa01b40788008804f014c0a189972f890046716801108e2009c07b80290106012c030806d011a0612014c027002204240874027aff202140138029009a010409a402980da5fe2013d7f900da017a008c011004e00d48dc8029005a436410f805d005e09bc047803f04ee4ff402a8099303a026c7e68f45094250f4636933128d61c548018f95017e))) (q (ReplayFast.packedGroup 4 0x84000800c801301540d640018016001c4068021005a2014000806d0012202c2f5881b2229004e0058007101a0084096800b000e2014406802100da00c4004804d0072000400681b70049003e057803d0265003600b802880170084036803b0062020c025800b061e0184251800f030a07dc0f981f5018e591c015400b800e2034010803b0016003403582e5004d00360038021007600c405983df0035002e00388050002202c406802100da00ec018800b001a02cc13782a1001201845538095019a1eb400985eb0085004e8058023208500360058007100a0004406802100da00ec0048079003a02240fe82d2801701b401d81ad00da00240188021000e2034009806b016e021c9fe803b07a20f5c1cf88e101e2016c7d240078016018401d80c300da003401d81ad00321d4c006801500f6001c00c8801100e002ca9d87a50602011c05d85d2802b001c00c800d1002201c0058031003e00540a280410e8e17348a48168803f001c00c8801100e002c0188401003e051400c88010016010400387470b9a4524065401f94d21e94023401b86964b6a006c019006a0084003806d00325fe406c800d037a20040588075001100660038021003601c47e1803f003200ec061401b803e01cc00d401f807600848bf800b000e028405540198256) (q (ReplayFast.packedGroup 1 0x6003880d00424a3c0008051005e078c0cb9056800300ec06180310042001c005928f00da00ec0098053291e123c00886d10012000c0058007101a) (ReplayFast.packedGroup 0 0xa017c01080010016001c406928f001d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37880 : (runProg 6 (evenMask 217) (s37880,get4 s37880 0) p37880).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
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
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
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
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h39 h62 h63 h72 h80 h88 h103 h120 h124 h127
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u126 := (R u62 Z3158 62)
  have u128 := (R u127 (R u124 (R u120 Z3295 120) 124) 127)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s37880 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z3086 124),(R Z7382 u128 128),(R u1 Z3 1)⟩,⟨(R Z696 u13 13),(R Z4030 u72 72),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u93 Z1489 93),(R Z4852 u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2229,Z5732,Z2229,Z2229⟩⟩,⟨⟨Z139,Z3427,(R (R Z7477 u16 16) u80 80),Z139⟩,⟨Z1005,Z4266,Z1005,Z1005⟩,⟨Z1749,Z5005,Z1749,Z1749⟩,⟨(R u45 Z2333 45),(R (R Z6780 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z300,Z3620,(R Z7747 u128 128),Z300⟩,⟨(R u88 Z1175 88),Z4446,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1866,Z5178,Z1866,Z1866⟩,⟨(R u49 Z2531 49),Z6894,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z505,Z3823,Z505,Z505⟩,⟨Z1363,(R Z4735 u72 72),Z1363,Z1363⟩,⟨(R u120 Z2068 120),Z5494,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2787,Z7119,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u62 (R Z3182 u61 61) 62),(R (R Z7414 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4082,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z4908,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2251,(R (R Z6174 u16 16) u80 80),Z2251,Z2251⟩⟩,⟨⟨Z166,Z3488,(R Z7500 u128 128),Z166⟩,⟨Z1029,Z4316,Z1029,Z1029⟩,⟨(R Z1812 u103 103),Z5078,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2435,Z6800,Z2435,Z2435⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3677,Z7782,(R (R Z352 u79 79) u103 103)⟩,⟨(R u120 (R u88 Z1242 88) 120),Z4496,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z1937,Z5352,Z1937,Z1937⟩,⟨(R u49 Z2589 49),(R (R (R Z6945 u16 16) u80 80) u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z542,Z3873,Z542,Z542⟩,⟨Z1395,(R Z4757 u72 72),Z1395,Z1395⟩,⟨Z2146,Z5536,Z2146,Z2146⟩,⟨(R u120 (R u88 Z2876 88) 120),(R (R Z7191 u16 16) u80 80),(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3324,(R (R (R Z7443 u16 16) u80 80) u128 128),(R u1 Z45 1)⟩,⟨Z928,Z4130,Z928,Z928⟩,⟨(R u93 Z1580 93),Z4947,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u124 Z2276 124),Z6725,(R u124 Z2276 124),(R u124 Z2276 124)⟩⟩,⟨⟨(R u65 Z227 65),Z3533,Z7583,(R u65 Z227 65)⟩,⟨Z1095,Z4350,Z1095,Z1095⟩,⟨Z1829,Z5104,Z1829,Z1829⟩,⟨(R u49 Z2493 49),Z6840,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3725,(R Z7831 u128 128),(R u65 Z440 65)⟩,⟨Z1307,Z4534,Z1307,Z1307⟩,⟨Z1969,Z5403,Z1969,Z1969⟩,⟨(R Z2652 u60 60),Z7017,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z575,(R Z3980 u72 72),Z575,Z575⟩,⟨Z1425,(R Z4799 u72 72),Z1425,Z1425⟩,⟨Z2175,Z5599,Z2175,Z2175⟩,⟨(R u62 Z2953 62),Z7259,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3372,(R (R (R Z7460 u16 16) u80 80) u128 128),(R u1 Z99 1)⟩,⟨Z979,Z4156,Z979,Z979⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4973,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2306 45),Z6754,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z266,Z3581,Z7689,Z266⟩,⟨(R u88 Z1133 88),Z4399,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1850,Z5131,Z1850,Z1850⟩,⟨(R u113 Z2514 113),Z6859,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z483,Z3764,Z483,Z483⟩,⟨Z1341,Z4596,Z1341,Z1341⟩,⟨(R (R u39 Z1999 39) u47 47),Z5447,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u113 Z2719 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z606,(R Z4006 u72 72),Z606,Z606⟩,⟨(R u124 Z1455 124),(R Z4821 u72 72),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2193,Z5658,Z2193,Z2193⟩,⟨(R (R Z3020 u60 60) u63 63),(R (R Z7303 u16 16) u80 80),(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u124 Z3093 124),(R (R Z7401 u16 16) u80 80),(R u1 Z14 1)⟩,⟨(R Z720 u80 80),Z4051,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1494 93),(R Z4861 u72 72),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2236,Z5755,Z2236,Z2236⟩⟩,⟨⟨Z148,Z3451,(R (R Z7481 u16 16) u80 80),Z148⟩,⟨Z1017,Z4274,Z1017,Z1017⟩,⟨Z1759,Z5015,Z1759,Z1759⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z6785 u16 16) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨(R u39 Z310 39),Z3639,(R Z7753 u128 128),(R u39 Z310 39)⟩,⟨(R u88 Z1181 88),Z4452,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1870,Z5318,Z1870,Z1870⟩,⟨(R u113 Z2554 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z509,Z3842,Z509,Z509⟩,⟨Z1370,(R Z4739 u72 72),Z1370,Z1370⟩,⟨Z2083,Z5512,Z2083,Z2083⟩,⟨(R u127 (R u120 Z2815 120) 127),Z7139,(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R Z7418 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4088,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1529 93),Z4912,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2260,(R (R Z6310 u16 16) u80 80),Z2260,Z2260⟩⟩,⟨⟨Z187,Z3495,Z7526,Z187⟩,⟨(R u88 Z1033 88),Z4322,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R Z1817 u103 103),Z5083,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2458 u16 16) u47 47),Z6807,(R (R Z2458 u16 16) u47 47),(R (R Z2458 u16 16) u47 47)⟩⟩,⟨⟨Z366,Z3684,(R Z7795 u128 128),Z366⟩,⟨(R u29 Z1255 29),Z4518,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1947,Z5363,Z1947,Z1947⟩,⟨(R u113 Z2603 113),Z6960,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z559 u79 79),Z3877,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1409,(R Z4762 u72 72),Z1409,Z1409⟩,⟨Z2156,Z5545,Z2156,Z2156⟩,⟨(R u120 (R u88 Z2885 88) 120),(R (R Z7195 u16 16) u80 80),(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3328,(R (R Z7447 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z933,Z4136,Z933,Z933⟩,⟨(R u127 (R u93 Z1592 93) 127),Z4955,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u124 Z2280 124),(R (R Z6733 u16 16) u80 80),(R u124 Z2280 124),(R u124 Z2280 124)⟩⟩,⟨⟨Z247,Z3542,(R Z7604 u128 128),Z247⟩,⟨Z1113,Z4374,Z1113,Z1113⟩,⟨Z1833,Z5109,Z1833,Z1833⟩,⟨(R u49 Z2499 49),Z6845,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z459,Z3733,Z459,Z459⟩,⟨Z1318,Z4555,Z1318,Z1318⟩,⟨Z1974,Z5422,Z1974,Z1974⟩,⟨(R u120 Z2660 120),(R (R Z7038 u16 16) u80 80),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z585,(R Z3991 u72 72),Z585,Z585⟩,⟨(R Z1437 u60 60),(R Z4803 u72 72),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2179,Z5608,Z2179,Z2179⟩,⟨(R u62 Z2965 62),Z7273,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3378,(R (R Z7464 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z985,Z4166,Z985,Z985⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4981,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2315 109),Z6758,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z281,Z3591,(R Z7711 u128 128),Z281⟩,⟨Z1140,Z4404,Z1140,Z1140⟩,⟨Z1854,Z5139,Z1854,Z1854⟩,⟨(R u113 Z2519 113),Z6864,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z491,Z3774,Z491,Z491⟩,⟨Z1348,Z4602,Z1348,Z1348⟩,⟨Z2030,Z5455,Z2030,Z2030⟩,⟨(R u62 Z2742 62),(R (R Z7077 u16 16) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4010 u72 72),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1460,(R Z4829 u72 72),Z1460,Z1460⟩,⟨Z2203,Z5673,Z2203,Z2203⟩,⟨(R u124 Z3029 124),Z7344,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R u124 Z3100 124) u128 128),(R (R Z7405 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4068,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u29 Z1501 29),(R Z4870 u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2240,Z5796,Z2240,Z2240⟩⟩,⟨⟨Z158,Z3456,(R (R (R Z7485 u16 16) u80 80) u128 128),Z158⟩,⟨(R u88 Z1021 88),Z4286,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1763,Z5024,Z1763,Z1763⟩,⟨(R u109 Z2357 109),(R (R Z6789 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u15 Z317 15),Z3647,Z7770,(R u15 Z317 15)⟩,⟨Z1200,Z4475,Z1200,Z1200⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5329,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u113 Z2558 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u15 Z513 15),Z3848,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1382,(R Z4744 u72 72),Z1382,Z1382⟩,⟨(R u109 Z2110 109),Z5522,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u127 (R u120 Z2822 120) 127),Z7152,(R u127 (R u120 Z2822 120) 127),(R u127 (R u120 Z2822 120) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 (R Z3263 u125 125) 127),(R (R (R Z7422 u16 16) u80 80) u128 128),(R u1 Z37 1)⟩,⟨Z901,Z4099,Z901,Z901⟩,⟨(R Z1552 u126 126),Z4938,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R Z2268 u60 60),(R (R Z6342 u16 16) u80 80),(R Z2268 u60 60),(R Z2268 u60 60)⟩⟩,⟨⟨Z191,Z3503,Z7546,Z191⟩,⟨(R u29 Z1044 29),Z4328,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1821,Z5091,Z1821,Z1821⟩,⟨Z2472,Z6813,Z2472,Z2472⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3707,Z7803,(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1267 29),Z4526,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1951,Z5368,Z1951,Z1951⟩,⟨(R u113 Z2614 113),Z6992,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z563 u79 79),Z3890,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1413,(R Z4786 u72 72),Z1413,Z1413⟩,⟨Z2160,Z5554,Z2160,Z2160⟩,⟨(R Z2916 u61 61),(R (R Z7200 u16 16) u80 80),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3339,(R (R (R Z7452 u16 16) u80 80) u128 128),(R u65 Z69 65)⟩,⟨Z942,Z4143,Z942,Z942⟩,⟨(R Z1628 u24 24),Z4960,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u124 Z2284 124),Z6742,(R u124 Z2284 124),(R u124 Z2284 124)⟩⟩,⟨⟨Z255,Z3563,(R Z7611 u128 128),Z255⟩,⟨(R Z1118 u24 24),Z4380,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1837,Z5117,Z1837,Z1837⟩,⟨(R u113 Z2506 113),Z6849,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z471,Z3739,Z471,Z471⟩,⟨Z1325,Z4564,Z1325,Z1325⟩,⟨(R u39 Z1980 39),Z5432,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u124 (R u120 Z2671 120) 124),Z7054,(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨(R Z591 u16 16),(R Z3996 u72 72),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u124 Z1443 124),(R Z4808 u72 72),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2184,Z5619,Z2184,Z2184⟩,⟨(R u124 Z2976 124),(R (R Z7294 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3397,(R (R Z7468 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z991,Z4170,Z991,Z991⟩,⟨Z1712,Z4991,Z1712,Z1712⟩,⟨(R u109 Z2321 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z292,Z3596,Z7735,Z292⟩,⟨Z1161,Z4428,Z1161,Z1161⟩,⟨Z1858,Z5148,Z1858,Z1858⟩,⟨(R u49 Z2523 49),Z6875,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z497,Z3799,Z497,Z497⟩,⟨Z1354,Z4652,Z1354,Z1354⟩,⟨(R u39 Z2035 39),Z5464,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R Z2757 u56 56),(R (R (R Z7081 u16 16) u80 80) u128 128),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4014 u72 72),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1473 29),(R Z4838 u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2212 u47 47),Z5693,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u124 Z3034 124),Z7356,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R u124 Z3104 124) u128 128),(R (R Z7409 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z4076,(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u29 Z1505 29),(R Z4889 u72 72),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2244,(R (R Z5970 u16 16) u80 80),Z2244,Z2244⟩⟩,⟨⟨Z162,Z3463,Z7490,Z162⟩,⟨Z1025,Z4294,Z1025,Z1025⟩,⟨Z1789,Z5074,Z1789,Z1789⟩,⟨(R u109 Z2364 109),Z6793,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3654,(R Z7775 u128 128),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u120 (R u88 Z1234 88) 120),Z4491,(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨Z1924,Z5340,Z1924,Z1924⟩,⟨(R u49 Z2577 49),(R (R Z6941 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u15 Z525 15),Z3857,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1386,(R Z4753 u72 72),Z1386,Z1386⟩,⟨(R u109 Z2122 109),Z5527,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 Z2869 120),Z7180,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3318,(R (R Z7437 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z908,Z4103,Z908,Z908⟩,⟨(R u29 (R u15 Z1556 15) 29),Z4942,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨Z2272,Z6718,Z2272,Z2272⟩⟩,⟨⟨(R u1 Z195 1),Z3527,(R Z7560 u128 128),(R u1 Z195 1)⟩,⟨(R u93 Z1077 93),Z4335,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1825,Z5096,Z1825,Z1825⟩,⟨(R (R Z2485 u80 80) u128 128),Z6831,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨(R u1 Z408 1),Z3716,Z7819,(R u1 Z408 1)⟩,⟨(R u93 Z1287 93),Z4530,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1961,Z5384,Z1961,Z1961⟩,⟨Z2628,(R Z7008 u128 128),Z2628,Z2628⟩⟩,⟨⟨Z568,(R Z3975 u72 72),Z568,Z568⟩,⟨Z1418,(R Z4790 u72 72),Z1418,Z1418⟩,⟨Z2166,Z5587,Z2166,Z2166⟩,⟨(R u113 Z2939 113),Z7240,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3355,(R (R Z7456 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z960,Z4150,Z960,Z960⟩,⟨(R (R Z1632 u16 16) u24 24),Z4968,(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨(R u124 Z2288 124),(R Z6747 u128 128),(R u124 Z2288 124),(R u124 Z2288 124)⟩⟩,⟨⟨Z260,Z3572,Z7618,Z260⟩,⟨(R u88 Z1124 88),Z4388,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1846,Z5122,Z1846,Z1846⟩,⟨(R u113 Z2510 113),(R Z6855 u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z477,Z3759,Z477,Z477⟩,⟨Z1330,Z4571,Z1330,Z1330⟩,⟨(R u39 Z1989 39),Z5438,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2681,(R (R Z7068 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z599,(R Z4002 u72 72),Z599,Z599⟩,⟨(R u124 Z1449 124),(R Z4816 u72 72),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2188,Z5653,Z2188,Z2188⟩,⟨(R u124 Z2988 124),(R (R Z7299 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3415,(R (R (R Z7473 u16 16) u80 80) u128 128),(R u65 Z127 65)⟩,⟨Z998,Z4256,Z998,Z998⟩,⟨Z1734,Z4996,Z1734,Z1734⟩,⟨Z2329,Z6773,Z2329,Z2329⟩⟩,⟨⟨(R Z296 u72 72),Z3616,Z7741,(R Z296 u72 72)⟩,⟨(R Z1169 u24 24),Z4434,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1862,Z5158,Z1862,Z1862⟩,⟨(R u49 Z2527 49),Z6887,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z501,Z3813,Z501,Z501⟩,⟨Z1358,Z4674,Z1358,Z1358⟩,⟨Z2043,Z5475,Z2043,Z2043⟩,⟨(R u120 Z2772 120),Z7089,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z671,(R Z4024 u72 72),Z671,Z671⟩,⟨(R u93 Z1484 93),(R Z4843 u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2219,Z5712,Z2219,Z2219⟩,⟨(R u127 Z3044 127),Z7371,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u124 Z3087 124),Z7383,(R u1 Z7 1)⟩,⟨Z714,(R Z4031 u72 72),Z714,Z714⟩,⟨(R u93 Z1490 93),(R Z4853 u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2230,Z5733,Z2230,Z2230⟩⟩,⟨⟨Z141,Z3430,(R (R (R Z7478 u16 16) u80 80) u128 128),Z141⟩,⟨Z1009,Z4267,Z1009,Z1009⟩,⟨Z1750,Z5006,Z1750,Z1750⟩,⟨(R u45 Z2334 45),(R (R Z6782 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u15 Z302 15),Z3632,Z7748,(R u15 Z302 15)⟩,⟨(R u88 Z1177 88),Z4447,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1867,Z5313,Z1867,Z1867⟩,⟨(R u49 Z2532 49),Z6895,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z506,Z3830,Z506,Z506⟩,⟨Z1365,(R Z4736 u72 72),Z1365,Z1365⟩,⟨(R u120 Z2070 120),Z5509,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u39 Z2803 39),Z7120,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u62 (R Z3183 u61 61) 62),(R (R Z7415 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4084,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z4909,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2253,(R (R Z6234 u16 16) u80 80),Z2253,Z2253⟩⟩,⟨⟨Z167,Z3489,Z7516,Z167⟩,⟨Z1030,Z4318,Z1030,Z1030⟩,⟨(R Z1813 u103 103),Z5079,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2452,Z6801,Z2452,Z2452⟩⟩,⟨⟨Z354,Z3679,(R Z7786 u128 128),Z354⟩,⟨(R u120 (R u88 Z1245 88) 120),Z4514,(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨Z1940,Z5353,Z1940,Z1940⟩,⟨(R u49 Z2590 49),Z6948,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z546,Z3874,Z546,Z546⟩,⟨Z1406,(R Z4758 u72 72),Z1406,Z1406⟩,⟨Z2150,Z5537,Z2150,Z2150⟩,⟨(R u120 Z2878 120),(R (R Z7192 u16 16) u80 80),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3325,(R (R Z7444 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z930,Z4132,Z930,Z930⟩,⟨(R u93 Z1581 93),Z4952,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2277,Z6726,Z2277,Z2277⟩⟩,⟨⟨(R u65 Z232 65),Z3536,(R Z7587 u128 128),(R u65 Z232 65)⟩,⟨Z1101,Z4351,Z1101,Z1101⟩,⟨Z1830,Z5105,Z1830,Z1830⟩,⟨(R u49 Z2494 49),Z6841,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3726,Z7833,(R u65 Z441 65)⟩,⟨Z1309,Z4535,Z1309,Z1309⟩,⟨Z1971,Z5418,Z1971,Z1971⟩,⟨(R (R Z2653 u56 56) u60 60),(R Z7021 u128 128),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z579,(R Z3986 u72 72),Z579,Z579⟩,⟨Z1427,(R Z4800 u72 72),Z1427,Z1427⟩,⟨Z2176,Z5601,Z2176,Z2176⟩,⟨Z2956,(R Z7264 u128 128),Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3373,(R (R Z7461 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z980,Z4162,Z980,Z980⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4974,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),Z6755,(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61)⟩⟩,⟨⟨Z267,Z3582,Z7691,Z267⟩,⟨(R u88 Z1134 88),Z4400,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1851,Z5132,Z1851,Z1851⟩,⟨(R u113 Z2516 113),Z6861,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z486,Z3765,Z486,Z486⟩,⟨Z1344,Z4598,Z1344,Z1344⟩,⟨(R (R u39 Z2001 39) u47 47),Z5448,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u113 Z2720 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z607,(R Z4007 u72 72),Z607,Z607⟩,⟨(R u124 Z1457 124),(R Z4826 u72 72),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2197,Z5663,Z2197,Z2197⟩,⟨(R Z3023 u60 60),(R (R Z7304 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u124 Z3094 124),(R (R Z7402 u16 16) u80 80),(R u1 Z16 1)⟩,⟨(R Z721 u80 80),Z4058,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1496 93),(R Z4862 u72 72),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2237,Z5756,Z2237,Z2237⟩⟩,⟨⟨Z150,Z3452,(R (R (R Z7482 u16 16) u80 80) u128 128),Z150⟩,⟨Z1018,Z4276,Z1018,Z1018⟩,⟨Z1760,Z5016,Z1760,Z1760⟩,⟨(R u45 Z2338 45),(R (R Z6786 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u15 Z314 15),Z3641,Z7754,(R u15 Z314 15)⟩,⟨(R u88 Z1184 88),Z4470,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1871,Z5320,Z1871,Z1871⟩,⟨(R u113 Z2555 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z510,Z3843,Z510,Z510⟩,⟨Z1374,(R Z4740 u72 72),Z1374,Z1374⟩,⟨(R u45 Z2084 45),Z5515,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2817 120),(R Z7144 u128 128),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R Z7419 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4094,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1531 93),Z4915,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2265 u60 60),(R (R Z6314 u16 16) u80 80),(R Z2265 u60 60),(R Z2265 u60 60)⟩⟩,⟨⟨(R Z188 u72 72),Z3496,Z7528,(R Z188 u72 72)⟩,⟨(R u88 Z1034 88),Z4325,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1818,Z5088,Z1818,Z1818⟩,⟨(R (R Z2459 u16 16) u47 47),Z6810,(R (R Z2459 u16 16) u47 47),(R (R Z2459 u16 16) u47 47)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3688,Z7797,(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 Z1260 29),Z4519,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1948,Z5364,Z1948,Z1948⟩,⟨(R u113 Z2604 113),Z6963,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z560 u79 79),Z3878,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1410,(R Z4763 u72 72),Z1410,Z1410⟩,⟨Z2157,Z5546,Z2157,Z2157⟩,⟨(R (R u120 Z2887 120) u128 128),(R (R Z7196 u16 16) u80 80),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3333,(R (R Z7448 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z934,Z4138,Z934,Z934⟩,⟨(R u127 (R u93 Z1594 93) 127),Z4956,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨Z2281,Z6734,Z2281,Z2281⟩⟩,⟨⟨Z249,Z3543,Z7605,Z249⟩,⟨Z1114,Z4376,Z1114,Z1114⟩,⟨Z1834,Z5110,Z1834,Z1834⟩,⟨(R u49 Z2500 49),Z6846,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z465,Z3735,Z465,Z465⟩,⟨Z1321,Z4556,Z1321,Z1321⟩,⟨Z1975,Z5424,Z1975,Z1975⟩,⟨(R u124 (R u120 Z2665 120) 124),Z7050,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨(R Z586 u16 16),(R Z3992 u72 72),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1439 u60 60),(R Z4804 u72 72),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2180,Z5610,Z2180,Z2180⟩,⟨Z2966,(R Z7277 u128 128),Z2966,Z2966⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3392,(R (R Z7465 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z986,Z4167,Z986,Z986⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4982,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2317 109),Z6759,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z282,Z3593,Z7718,Z282⟩,⟨Z1146,Z4422,Z1146,Z1146⟩,⟨Z1855,Z5141,Z1855,Z1855⟩,⟨(R u113 Z2520 113),(R Z6868 u128 128),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z492,Z3793,Z492,Z492⟩,⟨Z1349,Z4603,Z1349,Z1349⟩,⟨(R u39 Z2031 39),Z5457,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2744,(R (R Z7078 u16 16) u80 80),Z2744,Z2744⟩⟩,⟨⟨(R Z614 u80 80),(R Z4011 u72 72),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1468 29),(R Z4831 u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2209,Z5674,Z2209,Z2209⟩,⟨(R u127 (R u124 Z3030 124) 127),Z7345,(R u127 (R u124 Z3030 124) 127),(R u127 (R u124 Z3030 124) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u124 Z3101 124) u128 128),(R (R Z7406 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),Z4070,(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨(R u29 Z1502 29),(R Z4871 u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2241,Z5797,Z2241,Z2241⟩⟩,⟨⟨Z159,Z3458,(R (R Z7486 u16 16) u80 80),Z159⟩,⟨(R u88 Z1022 88),Z4287,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1765,Z5037,Z1765,Z1765⟩,⟨(R u109 Z2359 109),(R (R Z6790 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z3649,Z7771,(R u39 (R u15 Z318 15) 39)⟩,⟨(R u88 Z1228 88),Z4479,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u109 Z1905 109),Z5331,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2574,(R (R Z6938 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨(R u15 Z518 15),Z3850,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1383,(R Z4745 u72 72),Z1383,Z1383⟩,⟨(R u109 Z2115 109),Z5523,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u127 Z2828 127),Z7153,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u62 Z3280 62),(R (R Z7434 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z905,Z4100,Z905,Z905⟩,⟨Z1553,Z4939,Z1553,Z1553⟩,⟨Z2269,(R (R (R Z6346 u16 16) u80 80) u128 128),Z2269,Z2269⟩⟩,⟨⟨(R Z192 u72 72),Z3505,Z7547,(R Z192 u72 72)⟩,⟨(R u29 Z1051 29),Z4330,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1822,Z5092,Z1822,Z1822⟩,⟨(R Z2482 u128 128),(R Z6817 u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3708,(R Z7807 u128 128),(R (R Z378 u16 16) u24 24)⟩,⟨Z1278,Z4527,Z1278,Z1278⟩,⟨Z1954,Z5373,Z1954,Z1954⟩,⟨(R u113 Z2615 113),Z6994,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z564 u79 79),Z3923,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1414,(R Z4787 u72 72),Z1414,Z1414⟩,⟨Z2161,Z5566,Z2161,Z2161⟩,⟨(R u113 Z2921 113),(R (R (R Z7201 u16 16) u80 80) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3351,(R (R Z7453 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z953,Z4146,Z953,Z953⟩,⟨(R Z1629 u16 16),Z4961,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u124 Z2285 124),Z6743,(R u124 Z2285 124),(R u124 Z2285 124)⟩⟩,⟨⟨Z256,Z3564,Z7612,Z256⟩,⟨(R Z1119 u24 24),Z4382,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1838,Z5118,Z1838,Z1838⟩,⟨(R u113 Z2507 113),Z6850,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z472,Z3741,Z472,Z472⟩,⟨Z1327,Z4566,Z1327,Z1327⟩,⟨(R u39 Z1983 39),Z5433,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u124 (R u120 Z2672 120) 124),Z7057,(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩⟩,⟨⟨Z593,(R Z3998 u72 72),Z593,Z593⟩,⟨Z1445,(R Z4813 u72 72),Z1445,Z1445⟩,⟨Z2185,Z5620,Z2185,Z2185⟩,⟨Z2982,(R (R Z7296 u16 16) u80 80),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3399,(R (R Z7469 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z992,Z4171,Z992,Z992⟩,⟨Z1723,Z4992,Z1723,Z1723⟩,⟨(R u109 Z2322 109),Z6769,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z293,Z3613,Z7736,Z293⟩,⟨Z1165,Z4430,Z1165,Z1165⟩,⟨Z1859,Z5150,Z1859,Z1859⟩,⟨(R u49 Z2524 49),(R Z6880 u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z498,Z3800,Z498,Z498⟩,⟨Z1355,Z4654,Z1355,Z1355⟩,⟨(R u39 Z2037 39),Z5466,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u120 Z2763 120),Z7082,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4015 u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1474 29),(R Z4839 u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2214 u47 47),Z5708,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u124 Z3035 124),Z7362,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u62 Z3169 62),(R (R (R Z7410 u16 16) u80 80) u128 128),(R u65 Z25 65)⟩,⟨Z830,Z4078,Z830,Z830⟩,⟨(R u29 Z1506 29),Z4905,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2246,(R (R Z6042 u16 16) u80 80),Z2246,Z2246⟩⟩,⟨⟨Z163,Z3464,Z7494,Z163⟩,⟨(R u88 Z1026 88),Z4295,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1799,Z5075,Z1799,Z1799⟩,⟨(R u109 Z2409 109),Z6795,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3671,Z7776,(R (R Z349 u72 72) u103 103)⟩,⟨(R u120 (R u88 Z1236 88) 120),Z4492,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z1927,Z5341,Z1927,Z1927⟩,⟨(R u49 Z2578 49),(R (R Z6942 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u15 Z531 15),Z3861,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1388,(R Z4754 u72 72),Z1388,Z1388⟩,⟨Z2133,Z5532,Z2133,Z2133⟩,⟨(R u120 (R u88 Z2870 88) 120),Z7185,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3319,(R (R Z7438 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z920,Z4104,Z920,Z920⟩,⟨(R u29 Z1564 29),Z4943,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2273,Z6721,Z2273,Z2273⟩⟩,⟨⟨(R Z218 u13 13),Z3528,Z7578,(R Z218 u13 13)⟩,⟨(R u93 Z1082 93),Z4343,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1826,Z5097,Z1826,Z1826⟩,⟨(R (R Z2486 u80 80) u128 128),Z6833,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨(R u1 Z420 1),Z3718,Z7823,(R u1 Z420 1)⟩,⟨(R u93 Z1292 93),Z4531,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1962,Z5385,Z1962,Z1962⟩,⟨(R (R Z2649 u56 56) u60 60),Z7010,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z569,(R Z3976 u72 72),Z569,Z569⟩,⟨Z1419,(R Z4792 u72 72),Z1419,Z1419⟩,⟨Z2170,Z5589,Z2170,Z2170⟩,⟨(R Z2942 u125 125),Z7248,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3357,(R (R Z7457 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z962,Z4151,Z962,Z962⟩,⟨(R u88 Z1637 88),Z4969,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨Z2290,(R (R Z6749 u16 16) u80 80),Z2290,Z2290⟩⟩,⟨⟨Z261,Z3574,(R Z7626 u128 128),Z261⟩,⟨(R u88 Z1125 88),Z4395,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1847,Z5127,Z1847,Z1847⟩,⟨(R u113 Z2511 113),Z6856,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z478,Z3761,Z478,Z478⟩,⟨Z1332,Z4572,Z1332,Z1332⟩,⟨(R u39 Z1990 39),Z5443,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u49 Z2682 49),(R (R Z7069 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z600,(R Z4003 u72 72),Z600,Z600⟩,⟨Z1451,(R Z4817 u72 72),Z1451,Z1451⟩,⟨Z2189,Z5654,Z2189,Z2189⟩,⟨Z2992,(R (R Z7300 u16 16) u80 80),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3417,(R (R Z7474 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z999,Z4258,Z999,Z999⟩,⟨Z1735,Z4997,Z1735,Z1735⟩,⟨(R u45 Z2330 45),Z6774,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z297 u72 72),Z3617,Z7742,(R Z297 u72 72)⟩,⟨(R Z1171 u24 24),Z4436,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1863,Z5159,Z1863,Z1863⟩,⟨(R u49 Z2528 49),Z6891,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z502,Z3814,Z502,Z502⟩,⟨Z1359,Z4675,Z1359,Z1359⟩,⟨Z2045,Z5476,Z2045,Z2045⟩,⟨(R u120 Z2773 120),(R Z7094 u128 128),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R Z4026 u72 72),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u93 Z1485 93),(R Z4844 u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2220,Z5718,Z2220,Z2220⟩,⟨(R u124 Z3080 124),Z7372,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u124 Z3088 124),(R (R Z7398 u16 16) u80 80),(R u1 Z10 1)⟩,⟨(R Z718 u80 80),(R Z4032 u72 72),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1491 93),(R Z4854 u72 72),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2232,Z5738,Z2232,Z2232⟩⟩,⟨⟨Z146,Z3433,(R (R Z7479 u16 16) u80 80),Z146⟩,⟨(R Z1010 u24 24),Z4270,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1755,Z5007,Z1755,Z1755⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z6783 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨(R u15 Z308 15),Z3633,Z7749,(R u15 Z308 15)⟩,⟨(R u88 Z1179 88),Z4450,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1868,Z5316,Z1868,Z1868⟩,⟨(R u113 Z2551 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z507,Z3835,Z507,Z507⟩,⟨Z1368,(R Z4737 u72 72),Z1368,Z1368⟩,⟨(R u120 Z2073 120),Z5510,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u39 Z2806 39),Z7122,(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u127 Z3255 127),(R (R Z7416 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4086,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1527 93),Z4910,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2255,(R (R Z6294 u16 16) u80 80),Z2255,Z2255⟩⟩,⟨⟨Z176,Z3491,Z7517,Z176⟩,⟨Z1031,Z4319,Z1031,Z1031⟩,⟨(R Z1814 u103 103),Z5081,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2456 u47 47),Z6803,(R Z2456 u47 47),(R Z2456 u47 47)⟩⟩,⟨⟨Z357,Z3680,(R Z7790 u128 128),Z357⟩,⟨(R u88 (R Z1248 u72 72) 88),Z4515,(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨Z1943,Z5354,Z1943,Z1943⟩,⟨(R u49 Z2591 49),Z6952,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z547,Z3875,Z547,Z547⟩,⟨Z1407,(R Z4759 u72 72),Z1407,Z1407⟩,⟨Z2151,Z5542,Z2151,Z2151⟩,⟨(R u120 (R u88 Z2879 88) 120),(R (R Z7193 u16 16) u80 80),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3326,(R (R Z7445 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z931,Z4134,Z931,Z931⟩,⟨(R u127 (R u93 Z1583 93) 127),Z4953,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u124 Z2278 124),Z6727,(R u124 Z2278 124),(R u124 Z2278 124)⟩⟩,⟨⟨(R u65 Z233 65),Z3538,Z7592,(R u65 Z233 65)⟩,⟨Z1102,Z4352,Z1102,Z1102⟩,⟨Z1831,Z5106,Z1831,Z1831⟩,⟨(R u49 Z2496 49),Z6842,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3729,Z7834,(R u65 Z447 65)⟩,⟨Z1310,Z4536,Z1310,Z1310⟩,⟨Z1972,Z5419,Z1972,Z1972⟩,⟨(R (R Z2654 u56 56) u60 60),Z7022,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z580,(R Z3988 u72 72),Z580,Z580⟩,⟨Z1430,(R Z4801 u72 72),Z1430,Z1430⟩,⟨Z2177,Z5602,Z2177,Z2177⟩,⟨(R u62 Z2963 62),Z7266,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3375,(R (R Z7462 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z983,Z4163,Z983,Z983⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4979,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2313 109),Z6756,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z269,Z3585,Z7697,Z269⟩,⟨(R u88 Z1135 88),Z4402,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1852,Z5133,Z1852,Z1852⟩,⟨(R u113 Z2517 113),(R Z6862 u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z488,Z3767,Z488,Z488⟩,⟨Z1345,Z4599,Z1345,Z1345⟩,⟨(R (R u39 Z2002 39) u47 47),Z5449,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R Z2731 u125 125),(R (R Z7075 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z611,(R Z4008 u72 72),Z611,Z611⟩,⟨(R u124 Z1458 124),(R Z4827 u72 72),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2198,Z5666,Z2198,Z2198⟩,⟨(R u127 (R u124 Z3026 124) 127),(R (R Z7305 u16 16) u80 80),(R u127 (R u124 Z3026 124) 127),(R u127 (R u124 Z3026 124) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u124 Z3098 124),(R (R Z7403 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z722,Z4062,Z722,Z722⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z4863 u72 72),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2238,Z5769,Z2238,Z2238⟩⟩,⟨⟨Z156,Z3454,(R (R Z7483 u16 16) u80 80),Z156⟩,⟨Z1019,Z4278,Z1019,Z1019⟩,⟨Z1761,Z5022,Z1761,Z1761⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z6787 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z3642,(R Z7758 u128 128),(R u39 (R u15 Z315 15) 39)⟩,⟨Z1186,Z4471,Z1186,Z1186⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5321,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2556 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z511,Z3845,Z511,Z511⟩,⟨Z1380,(R Z4741 u72 72),Z1380,Z1380⟩,⟨(R u45 Z2090 45),Z5516,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u127 (R u120 Z2818 120) 127),Z7146,(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩⟩,⟨⟨⟨Z35,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R Z7420 u16 16) u80 80),Z35⟩,⟨Z883,Z4095,Z883,Z883⟩,⟨(R u93 Z1532 93),Z4916,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2266 u60 60),(R (R Z6330 u16 16) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨(R Z189 u72 72),Z3498,Z7536,(R Z189 u72 72)⟩,⟨Z1039,Z4326,Z1039,Z1039⟩,⟨Z1819,Z5089,Z1819,Z1819⟩,⟨(R (R Z2460 u16 16) u47 47),Z6811,(R (R Z2460 u16 16) u47 47),(R (R Z2460 u16 16) u47 47)⟩⟩,⟨⟨(R Z375 u16 16),Z3704,Z7798,(R Z375 u16 16)⟩,⟨(R u29 Z1261 29),Z4520,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1949,Z5366,Z1949,Z1949⟩,⟨(R u113 Z2605 113),Z6966,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z561 u79 79),Z3879,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1411,(R Z4784 u72 72),Z1411,Z1411⟩,⟨Z2158,Z5552,Z2158,Z2158⟩,⟨(R u49 Z2895 49),(R (R Z7197 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3335,(R (R Z7450 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z936,Z4140,Z936,Z936⟩,⟨Z1606,Z4957,Z1606,Z1606⟩,⟨(R u124 Z2282 124),Z6735,(R u124 Z2282 124),(R u124 Z2282 124)⟩⟩,⟨⟨Z250,Z3553,Z7606,Z250⟩,⟨(R Z1116 u24 24),Z4378,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1835,Z5115,Z1835,Z1835⟩,⟨(R u49 Z2502 49),(R Z6847 u128 128),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z466,Z3737,Z466,Z466⟩,⟨Z1322,Z4562,Z1322,Z1322⟩,⟨Z1976,Z5425,Z1976,Z1976⟩,⟨(R u120 Z2666 120),(R Z7052 u128 128),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R Z588 u16 16),(R Z3994 u72 72),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1440,(R Z4806 u72 72),Z1440,Z1440⟩,⟨Z2182,Z5612,Z2182,Z2182⟩,⟨(R Z2970 u60 60),Z7278,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3393,(R (R Z7466 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z988,Z4168,Z988,Z988⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4985,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2318 109),Z6761,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z290,Z3594,Z7733,Z290⟩,⟨Z1148,Z4426,Z1148,Z1148⟩,⟨Z1856,Z5142,Z1856,Z1856⟩,⟨(R u113 Z2521 113),Z6869,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z495,Z3794,Z495,Z495⟩,⟨Z1350,Z4604,Z1350,Z1350⟩,⟨(R u39 Z2032 39),Z5458,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u62 Z2752 62),(R (R Z7079 u16 16) u80 80),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z615,(R Z4012 u72 72),Z615,Z615⟩,⟨(R u29 Z1469 29),(R Z4832 u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2210 u47 47),Z5675,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u127 (R u124 Z3031 124) 127),Z7353,(R u127 (R u124 Z3031 124) 127),(R u127 (R u124 Z3031 124) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u124 Z3102 124),(R (R Z7407 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),Z4074,(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R u29 Z1503 29),(R Z4883 u72 72),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2242,Z5802,Z2242,Z2242⟩⟩,⟨⟨Z160,Z3460,(R (R (R Z7487 u16 16) u80 80) u128 128),Z160⟩,⟨Z1023,Z4288,Z1023,Z1023⟩,⟨(R u39 Z1770 39),Z5042,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u109 Z2360 109),(R (R Z6791 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z3651,Z7773,(R u39 (R u15 Z320 15) 39)⟩,⟨(R u88 Z1229 88),Z4480,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u109 Z1906 109),Z5334,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2575,(R (R Z6939 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u15 Z519 15),Z3854,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1384,(R Z4746 u72 72),Z1384,Z1384⟩,⟨(R u109 Z2116 109),Z5525,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u127 Z2831 127),Z7158,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z3289 u56 56) u60 60) u63 63),(R (R Z7435 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z906,Z4101,Z906,Z906⟩,⟨(R u29 Z1554 29),Z4940,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2270,Z6713,Z2270,Z2270⟩⟩,⟨⟨(R Z193 u72 72),Z3506,(R Z7551 u128 128),(R Z193 u72 72)⟩,⟨(R u93 Z1070 93),Z4332,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1823,Z5093,Z1823,Z1823⟩,⟨(R Z2483 u80 80),Z6829,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3710,(R Z7816 u128 128),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1281 93),Z4528,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1956,Z5377,Z1956,Z1956⟩,⟨(R u113 Z2616 113),Z6995,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z565,(R Z3973 u72 72),Z565,Z565⟩,⟨Z1415,(R Z4788 u72 72),Z1415,Z1415⟩,⟨Z2162,Z5567,Z2162,Z2162⟩,⟨(R u113 Z2933 113),Z7212,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3352,(R (R Z7454 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z957,Z4147,Z957,Z957⟩,⟨(R (R Z1630 u16 16) u24 24),Z4966,(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨Z2286,Z6745,Z2286,Z2286⟩⟩,⟨⟨Z258,Z3566,Z7613,Z258⟩,⟨(R Z1121 u24 24),Z4384,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1840,Z5120,Z1840,Z1840⟩,⟨(R u113 Z2508 113),Z6851,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z475,Z3756,Z475,Z475⟩,⟨Z1328,Z4567,Z1328,Z1328⟩,⟨(R u39 Z1984 39),Z5434,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u120 Z2673 120),Z7060,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z594,(R Z4000 u72 72),Z594,Z594⟩,⟨(R u124 Z1446 124),(R Z4814 u72 72),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2186,Z5633,Z2186,Z2186⟩,⟨(R u124 Z2986 124),(R (R Z7297 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3410,(R (R Z7471 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z993,Z4172,Z993,Z993⟩,⟨Z1729,Z4993,Z1729,Z1729⟩,⟨(R u109 Z2326 109),Z6770,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z294 u72 72),Z3614,Z7739,(R Z294 u72 72)⟩,⟨Z1166,Z4431,Z1166,Z1166⟩,⟨Z1860,Z5151,Z1860,Z1860⟩,⟨(R u49 Z2525 49),(R Z6882 u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z499,Z3810,Z499,Z499⟩,⟨Z1356,Z4655,Z1356,Z1356⟩,⟨(R u39 Z2039 39),Z5467,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u120 Z2764 120),Z7084,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4016 u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1477 29),(R Z4840 u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2215 u47 47),Z5710,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u127 Z3038 127),Z7364,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u62 (R Z3180 u61 61) 62),(R (R Z7412 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4079,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z4906,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨Z2247,(R Z6098 u128 128),Z2247,Z2247⟩⟩,⟨⟨Z164,Z3465,Z7495,Z164⟩,⟨(R u88 Z1027 88),Z4296,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1800,Z5076,Z1800,Z1800⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6797,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z3672,Z7777,(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u88 Z1238 88),Z4494,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1930,Z5345,Z1930,Z1930⟩,⟨(R u49 Z2579 49),(R (R Z6943 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z536,Z3866,Z536,Z536⟩,⟨Z1391,(R Z4755 u72 72),Z1391,Z1391⟩,⟨Z2136,Z5533,Z2136,Z2136⟩,⟨(R u120 Z2872 120),(R (R Z7188 u16 16) u80 80),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3320,(R (R Z7439 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z926,Z4126,Z926,Z926⟩,⟨(R u29 (R u15 Z1565 15) 29),Z4945,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u124 Z2274 124),Z6722,(R u124 Z2274 124),(R u124 Z2274 124)⟩⟩,⟨⟨(R u65 Z221 65),Z3530,Z7580,(R u65 Z221 65)⟩,⟨(R u93 Z1083 93),Z4344,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1827,Z5102,Z1827,Z1827⟩,⟨(R (R Z2487 u80 80) u128 128),Z6834,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨(R Z429 u13 13),Z3719,Z7824,(R Z429 u13 13)⟩,⟨(R u93 Z1293 93),Z4532,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1963,Z5397,Z1963,Z1963⟩,⟨(R (R Z2650 u56 56) u60 60),Z7011,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z573,(R Z3978 u72 72),Z573,Z573⟩,⟨Z1421,(R Z4793 u72 72),Z1421,Z1421⟩,⟨Z2171,Z5593,Z2171,Z2171⟩,⟨Z2946,Z7249,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3359,(R (R Z7458 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z967,Z4152,Z967,Z967⟩,⟨(R u88 Z1643 88),Z4970,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u45 Z2298 45),Z6750,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z262,Z3575,(R Z7631 u128 128),Z262⟩,⟨Z1127,Z4396,Z1127,Z1127⟩,⟨Z1848,Z5128,Z1848,Z1848⟩,⟨(R u113 Z2512 113),Z6857,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z479,Z3762,Z479,Z479⟩,⟨Z1335,Z4594,Z1335,Z1335⟩,⟨(R u39 Z1996 39),Z5444,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u49 Z2687 49),(R (R Z7071 u16 16) u80 80),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z601,(R Z4004 u72 72),Z601,Z601⟩,⟨(R u124 Z1452 124),(R Z4819 u72 72),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2191,Z5656,Z2191,Z2191⟩,⟨(R Z2997 u126 126),(R (R Z7301 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3418,(R (R Z7475 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z1003,Z4260,Z1003,Z1003⟩,⟨Z1736,Z5002,Z1736,Z1736⟩,⟨(R u45 Z2331 45),(R Z6778 u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z298,Z3618,Z7743,Z298⟩,⟨(R Z1172 u24 24),Z4442,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1864,Z5160,Z1864,Z1864⟩,⟨(R u49 Z2529 49),Z6892,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z503,Z3816,Z503,Z503⟩,⟨Z1360,Z4676,Z1360,Z1360⟩,⟨Z2048,Z5488,Z2048,Z2048⟩,⟨(R u120 Z2776 120),Z7099,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R Z4027 u72 72),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u93 Z1486 93),(R Z4849 u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2223,Z5719,Z2223,Z2223⟩,⟨(R u124 Z3081 124),(R Z7376 u128 128),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u124 Z3092 124),(R (R Z7400 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R Z719 u80 80),Z4050,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1493 93),(R Z4859 u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2235,Z5754,Z2235,Z2235⟩⟩,⟨⟨Z147,Z3434,(R (R Z7480 u16 16) u80 80),Z147⟩,⟨(R u88 Z1016 88),Z4272,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1756,Z5014,Z1756,Z1756⟩,⟨(R u45 Z2336 45),(R (R Z6784 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z3637,Z7750,(R u39 (R u15 Z309 15) 39)⟩,⟨(R u88 Z1180 88),Z4451,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1869,Z5317,Z1869,Z1869⟩,⟨(R u113 Z2552 113),(R (R Z6917 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z508,Z3841,Z508,Z508⟩,⟨Z1369,(R Z4738 u72 72),Z1369,Z1369⟩,⟨(R (R Z2078 u72 72) u103 103),Z5511,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R (R Z2809 u56 56) u63 63),Z7130,(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 Z3256 127),(R (R Z7417 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4087,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1528 93),Z4911,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2257,(R (R Z6306 u16 16) u80 80),Z2257,Z2257⟩⟩,⟨⟨Z182,Z3493,(R Z7521 u128 128),Z182⟩,⟨(R u88 Z1032 88),Z4320,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1815,Z5082,Z1815,Z1815⟩,⟨(R (R Z2457 u16 16) u47 47),(R Z6805 u128 128),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩⟩,⟨⟨Z360,Z3682,(R Z7793 u128 128),Z360⟩,⟨Z1254,Z4516,Z1254,Z1254⟩,⟨Z1946,Z5358,Z1946,Z1946⟩,⟨(R u113 Z2602 113),Z6954,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z548,Z3876,Z548,Z548⟩,⟨Z1408,(R Z4761 u72 72),Z1408,Z1408⟩,⟨Z2152,Z5544,Z2152,Z2152⟩,⟨(R u120 (R u88 Z2882 88) 120),(R (R Z7194 u16 16) u80 80),(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3327,(R (R Z7446 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z932,Z4135,Z932,Z932⟩,⟨(R u93 Z1590 93),Z4954,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2279,Z6732,Z2279,Z2279⟩⟩,⟨⟨Z244,Z3540,Z7594,Z244⟩,⟨Z1105,Z4370,Z1105,Z1105⟩,⟨Z1832,Z5108,Z1832,Z1832⟩,⟨(R u49 Z2497 49),Z6843,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z455,Z3730,(R Z7852 u128 128),Z455⟩,⟨Z1316,Z4554,Z1316,Z1316⟩,⟨Z1973,Z5420,Z1973,Z1973⟩,⟨(R u124 (R u120 Z2659 120) 124),(R Z7030 u128 128),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z581,(R Z3990 u72 72),Z581,Z581⟩,⟨(R Z1436 u60 60),(R Z4802 u72 72),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨Z2178,Z5603,Z2178,Z2178⟩,⟨(R u62 Z2964 62),Z7267,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3376,(R (R Z7463 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z984,Z4164,Z984,Z984⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4980,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2314 109),Z6757,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z270,Z3589,Z7706,Z270⟩,⟨(R u88 Z1137 88),Z4403,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1853,Z5138,Z1853,Z1853⟩,⟨(R u113 Z2518 113),Z6863,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z489,Z3773,Z489,Z489⟩,⟨Z1347,Z4600,Z1347,Z1347⟩,⟨(R (R u39 Z2003 39) u47 47),Z5454,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨Z2734,(R (R Z7076 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R Z612 u80 80),(R Z4009 u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u124 Z1459 124),(R Z4828 u72 72),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨Z2199,Z5667,Z2199,Z2199⟩,⟨(R u124 Z3028 124),(R (R (R Z7306 u16 16) u80 80) u128 128),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R u124 Z3099 124) u128 128),(R (R Z7404 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R u15 Z741 15),Z4067,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1500,(R Z4869 u72 72),Z1500,Z1500⟩,⟨Z2239,Z5774,Z2239,Z2239⟩⟩,⟨⟨Z157,Z3455,(R (R Z7484 u16 16) u80 80),Z157⟩,⟨(R u88 Z1020 88),Z4280,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1762,Z5023,Z1762,Z1762⟩,⟨(R u109 Z2356 109),(R (R Z6788 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u39 Z316 39),Z3644,Z7769,(R u39 Z316 39)⟩,⟨Z1193,Z4472,Z1193,Z1193⟩,⟨(R u45 Z1880 45),Z5322,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2557 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z512,Z3847,Z512,Z512⟩,⟨Z1381,(R Z4742 u72 72),Z1381,Z1381⟩,⟨Z2107,Z5521,Z2107,Z2107⟩,⟨(R u120 Z2820 120),(R Z7151 u128 128),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R Z7421 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z894,Z4098,Z894,Z894⟩,⟨(R u93 Z1534 93),Z4937,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2267 u60 60),(R (R Z6338 u16 16) u80 80),(R Z2267 u60 60),(R Z2267 u60 60)⟩⟩,⟨⟨(R Z190 u72 72),Z3500,(R Z7538 u128 128),(R Z190 u72 72)⟩,⟨Z1042,Z4327,Z1042,Z1042⟩,⟨Z1820,Z5090,Z1820,Z1820⟩,⟨Z2466,Z6812,Z2466,Z2466⟩⟩,⟨⟨(R Z376 u24 24),Z3706,(R Z7802 u128 128),(R Z376 u24 24)⟩,⟨(R u29 Z1266 29),Z4525,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1950,Z5367,Z1950,Z1950⟩,⟨(R u113 Z2613 113),Z6984,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z562,Z3881,Z562,Z562⟩,⟨Z1412,(R Z4785 u72 72),Z1412,Z1412⟩,⟨Z2159,Z5553,Z2159,Z2159⟩,⟨(R u49 Z2902 49),(R (R Z7199 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3337,(R (R Z7451 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z941,Z4142,Z941,Z941⟩,⟨(R (R Z1627 u16 16) u24 24),Z4959,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2283,Z6737,Z2283,Z2283⟩⟩,⟨⟨Z251,Z3559,Z7607,Z251⟩,⟨(R Z1117 u24 24),Z4379,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1836,Z5116,Z1836,Z1836⟩,⟨(R u49 Z2505 49),Z6848,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z469,Z3738,Z469,Z469⟩,⟨Z1323,Z4563,Z1323,Z1323⟩,⟨(R u39 Z1978 39),Z5426,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u124 Z2668 124),(R (R Z7053 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z590 u16 16),(R Z3995 u72 72),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1442,(R Z4807 u72 72),Z1442,Z1442⟩,⟨Z2183,Z5618,Z2183,Z2183⟩,⟨(R u124 Z2975 124),(R (R Z7293 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3395,(R (R (R Z7467 u16 16) u80 80) u128 128),(R u65 Z116 65)⟩,⟨Z989,Z4169,Z989,Z989⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4986,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2319 109),(R Z6763 u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z291,Z3595,Z7734,Z291⟩,⟨Z1160,Z4427,Z1160,Z1160⟩,⟨Z1857,Z5143,Z1857,Z1857⟩,⟨Z2522,(R Z6873 u128 128),Z2522,Z2522⟩⟩,⟨⟨Z496,Z3797,Z496,Z496⟩,⟨Z1353,Z4651,Z1353,Z1353⟩,⟨(R u39 Z2034 39),Z5459,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u62 Z2754 62),(R (R Z7080 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4013 u72 72),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1470 29),(R Z4833 u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2211 u47 47),Z5688,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u127 (R u124 Z3032 124) 127),Z7354,(R u127 (R u124 Z3032 124) 127),(R u127 (R u124 Z3032 124) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R u124 Z3103 124) u128 128),(R (R Z7408 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),Z4075,(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z4884 u72 72),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2243,Z5838,Z2243,Z2243⟩⟩,⟨⟨Z161,Z3462,(R (R (R Z7488 u16 16) u80 80) u128 128),Z161⟩,⟨Z1024,Z4291,Z1024,Z1024⟩,⟨(R u39 Z1784 39),Z5073,(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u109 Z2362 109),(R (R (R Z6792 u16 16) u80 80) u128 128),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3652,Z7774,(R (R Z347 u72 72) u79 79)⟩,⟨(R u120 (R u88 Z1231 88) 120),Z4487,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨(R Z1920 u103 103),Z5335,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2576 49),(R (R Z6940 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z522,Z3855,Z522,Z522⟩,⟨Z1385,(R Z4752 u72 72),Z1385,Z1385⟩,⟨(R u109 Z2121 109),Z5526,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2867 120),(R (R Z7173 u16 16) u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3317,(R (R Z7436 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z907,Z4102,Z907,Z907⟩,⟨(R u29 Z1555 29),Z4941,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u124 Z2271 124),(R (R Z6716 u16 16) u80 80),(R u124 Z2271 124),(R u124 Z2271 124)⟩⟩,⟨⟨Z194,Z3510,Z7552,Z194⟩,⟨(R u93 Z1076 93),Z4334,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1824,Z5095,Z1824,Z1824⟩,⟨(R (R Z2484 u80 80) u128 128),Z6830,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z406,Z3715,Z7818,Z406⟩,⟨(R u93 Z1286 93),Z4529,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1957,Z5383,Z1957,Z1957⟩,⟨(R u113 Z2617 113),(R Z7000 u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z567,(R Z3974 u72 72),Z567,Z567⟩,⟨Z1416,(R Z4789 u72 72),Z1416,Z1416⟩,⟨Z2164,Z5572,Z2164,Z2164⟩,⟨(R u113 Z2934 113),Z7224,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨Z88,Z3353,(R (R Z7455 u16 16) u80 80),Z88⟩,⟨Z959,Z4148,Z959,Z959⟩,⟨(R (R Z1631 u16 16) u24 24),Z4967,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨(R u124 Z2287 124),Z6746,(R u124 Z2287 124),(R u124 Z2287 124)⟩⟩,⟨⟨Z259,Z3570,(R Z7617 u128 128),Z259⟩,⟨(R u88 Z1122 88),Z4387,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1845,Z5121,Z1845,Z1845⟩,⟨(R u113 Z2509 113),Z6854,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z476,Z3758,Z476,Z476⟩,⟨Z1329,Z4568,Z1329,Z1329⟩,⟨(R u39 Z1987 39),Z5436,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u124 Z2674 124),Z7062,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z595,(R Z4001 u72 72),Z595,Z595⟩,⟨(R u124 Z1448 124),(R Z4815 u72 72),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2187,Z5638,Z2187,Z2187⟩,⟨(R u124 Z2987 124),(R (R Z7298 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3413,(R (R Z7472 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z997,Z4254,Z997,Z997⟩,⟨Z1733,Z4995,Z1733,Z1733⟩,⟨(R (R u109 Z2328 109) u125 125),Z6771,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R Z295 u72 72),Z3615,(R Z7740 u128 128),(R Z295 u72 72)⟩,⟨Z1167,Z4432,Z1167,Z1167⟩,⟨Z1861,Z5152,Z1861,Z1861⟩,⟨(R u49 Z2526 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z500,Z3811,Z500,Z500⟩,⟨Z1357,Z4656,Z1357,Z1357⟩,⟨Z2041,Z5468,Z2041,Z2041⟩,⟨Z2770,Z7086,Z2770,Z2770⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4022 u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z4842 u72 72),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨Z2217,Z5711,Z2217,Z2217⟩,⟨(R u127 Z3043 127),(R Z7369 u128 128),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u62 (R Z3181 u61 61) 62),(R (R Z7413 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4080,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1508 29),Z4907,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2249,(R (R Z6110 u16 16) u80 80),Z2249,Z2249⟩⟩,⟨⟨Z165,Z3467,Z7496,Z165⟩,⟨(R u88 Z1028 88),Z4314,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1811,Z5077,Z1811,Z1811⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6799,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3675,(R Z7781 u128 128),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u120 (R u88 Z1240 88) 120),Z4495,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z1936,Z5347,Z1936,Z1936⟩,⟨(R u49 Z2588 49),(R (R Z6944 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z541,Z3868,Z541,Z541⟩,⟨Z1394,(R Z4756 u72 72),Z1394,Z1394⟩,⟨Z2144,Z5535,Z2144,Z2144⟩,⟨(R u120 (R u88 Z2873 88) 120),(R (R Z7189 u16 16) u80 80),(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3323,(R (R Z7442 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z927,Z4128,Z927,Z927⟩,⟨(R u29 (R u15 Z1567 15) 29),Z4946,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨Z2275,Z6723,Z2275,Z2275⟩⟩,⟨⟨(R u65 Z226 65),Z3531,Z7582,(R u65 Z226 65)⟩,⟨Z1091,Z4346,Z1091,Z1091⟩,⟨Z1828,Z5103,Z1828,Z1828⟩,⟨(R u49 Z2490 49),Z6839,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3724,(R Z7829 u128 128),(R u65 Z434 65)⟩,⟨Z1304,Z4533,Z1304,Z1304⟩,⟨Z1968,Z5398,Z1968,Z1968⟩,⟨(R Z2651 u56 56),(R Z7015 u128 128),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z574,(R Z3979 u72 72),Z574,Z574⟩,⟨Z1424,(R Z4794 u72 72),Z1424,Z1424⟩,⟨Z2173,Z5598,Z2173,Z2173⟩,⟨(R u62 Z2952 62),Z7257,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3361,(R (R Z7459 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z970,Z4154,Z970,Z970⟩,⟨(R (R Z1655 u80 80) u128 128),Z4972,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u45 Z2299 45),Z6753,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z263,Z3578,Z7688,Z263⟩,⟨(R u88 Z1132 88),Z4398,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1849,Z5129,Z1849,Z1849⟩,⟨(R u113 Z2513 113),Z6858,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z481,Z3763,Z481,Z481⟩,⟨Z1336,Z4595,Z1336,Z1336⟩,⟨(R (R u39 Z1998 39) u47 47),Z5445,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u49 Z2688 49),(R (R Z7072 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z605,(R Z4005 u72 72),Z605,Z605⟩,⟨(R u124 Z1454 124),(R Z4820 u72 72),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨Z2192,Z5657,Z2192,Z2192⟩,⟨Z2999,(R (R Z7302 u16 16) u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3422,(R (R Z7476 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z1004,Z4262,Z1004,Z1004⟩,⟨Z1737,Z5003,Z1737,Z1737⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z6779 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨(R Z299 u72 72),Z3619,Z7746,(R Z299 u72 72)⟩,⟨(R Z1173 u24 24),Z4443,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1865,Z5173,Z1865,Z1865⟩,⟨(R u49 Z2530 49),Z6893,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z504,Z3818,Z504,Z504⟩,⟨Z1362,(R Z4733 u72 72),Z1362,Z1362⟩,⟨Z2067,Z5489,Z2067,Z2067⟩,⟨(R Z2785 u126 126),Z7101,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R Z4028 u72 72),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u93 Z1487 93),(R Z4850 u72 72),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2224,Z5720,Z2224,Z2224⟩,⟨(R u124 Z3082 124),Z7378,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37880 ok37880)
