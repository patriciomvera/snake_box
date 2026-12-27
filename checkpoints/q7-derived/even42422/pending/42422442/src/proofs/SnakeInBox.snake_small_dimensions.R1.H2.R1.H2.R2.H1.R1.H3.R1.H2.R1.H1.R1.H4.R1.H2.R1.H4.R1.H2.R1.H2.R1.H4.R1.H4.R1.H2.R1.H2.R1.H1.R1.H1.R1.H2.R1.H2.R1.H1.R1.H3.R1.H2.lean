import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s12327 : Store4 := (node (node (node (node (node (lf 57349) (lf 57729259986953) (lf 9335178535360133824700) (lf 140747891277832)) (node (lf 12349259924) (lf 15101272279) (lf 3211577) (lf 1062958374113345606)) (node (lf 1369129474381430828) (lf 1990885) (lf 105563585773596) (lf 747687701318516772)) (node (lf 4362575925) (lf 1957999) (lf 112162266251316) (lf 9076870070726705397868))) (node (node (lf 13355901063) (lf 1810637) (lf 70927023611969) (lf 137999715532836)) (node (lf 6510092319) (lf 2056395) (lf 3424597) (lf 1062977065811017832)) (node (lf 103916265447573) (lf 16443613413) (lf 7527082316872943042590) (lf 1071946878650286116)) (node (lf 4362592311) (lf 7315726385) (lf 1572928) (lf 4362592311))) (node (node (lf 1204243) (lf 134704738771155) (lf 3547567) (lf 1130531060959739942)) (node (lf 15637880997) (lf 14832803997) (lf 3457393) (lf 90163174998024)) (node (lf 135802102669479) (lf 16577798375) (lf 9298122870339612098590) (lf 135247849717808)) (node (lf 17114325167) (lf 139104664576213) (lf 117661435084876) (lf 17114325167))) (node (node (lf 47832447049751) (lf 122609976533143) (lf 3162407) (lf 129752774836272)) (node (lf 15906218149) (lf 1843297) (lf 3383707) (lf 135247849717768)) (node (lf 1581241) (lf 15906726091) (lf 100067235512366) (lf 9076861042636729712710)) (node (lf 15302557896) (lf 9372058511608756486326) (lf 85222217662472) (lf 15302557896)))) (node (node (node (lf 2483200005) (lf 57730333745161) (lf 141304358953199) (lf 1130531059751780372)) (node (lf 237595) (lf 15101272265) (lf 3391803) (lf 1130538759688732742)) (node (lf 16308936883) (lf 133056612319460) (lf 1277980) (lf 972867685371478052)) (node (lf 8389107765) (lf 131407344877742) (lf 116560312827956) (lf 8389107765))) (node (node (lf 1188989884648439812) (lf 1513262256791060552) (lf 8657838145) (lf 137999715794980)) (node (lf 1315106069726666756) (lf 6510321741) (lf 3318163) (lf 1130538761970434152)) (node (lf 9002857885867424759972) (lf 16443547813) (lf 100066161770526) (lf 8781695104366632828964)) (node (lf 4228309039) (lf 8657903665) (lf 123158187999296) (lf 4228309039))) (node (node (lf 12013723795) (lf 16443416725) (lf 3260681) (lf 1098969578946330662)) (node (lf 15570763940) (lf 6510338135) (lf 3342711) (lf 5369102344)) (node (lf 9076626847213796245654) (lf 16040911047) (lf 139648580960286) (lf 1071986461069115440)) (node (lf 70922862534705) (lf 1135041812513849524) (lf 1753174) (lf 70922862534705))) (node (node (lf 14429642899) (lf 9076798002144061571222) (lf 3326247) (lf 135247849455643)) (node (lf 26941189349415) (lf 141302345490649) (lf 3506559) (lf 1108016358136594440)) (node (lf 1548459) (lf 1941613) (lf 112161863598126) (lf 1071975465952673872)) (node (lf 12027736550504451858438) (lf 2089211) (lf 16844718088) (lf 12027736550504451858438)))) (node (node (node (lf 4764803079) (lf 15638143177) (lf 9445881521099197104318) (lf 137998776008726)) (node (lf 1269907) (lf 1810643) (lf 3522881) (lf 138004547862608)) (node (lf 31339638579237) (lf 7047258149) (lf 123155772080156) (lf 1098968476816900132)) (node (lf 12953559213) (lf 7449976937) (lf 109963377180726) (lf 12953559213))) (node (node (lf 1417373) (lf 14430134419) (lf 141304291885280) (lf 137999849750566)) (node (lf 1324114368627269638) (lf 8389369941) (lf 3514795) (lf 1130538762238869612)) (node (lf 31339772698647) (lf 7047274567) (lf 7896125284738862252062) (lf 9076861025044543668262)) (node (lf 8523341855) (lf 13577380158383141290032) (lf 139650862661696) (lf 8523341855))) (node (node (lf 10182981059645083369476) (lf 48934106488855) (lf 3277079) (lf 1153059504457252902)) (node (lf 128654538801323) (lf 6376054815) (lf 3375485) (lf 972886377069330440)) (node (lf 171527639580724) (lf 15503777959) (lf 100067101294636) (lf 1108019656671526960)) (node (lf 1153027620231151800) (lf 65428660084791) (lf 2080894) (lf 1153027620231151800))) (node (node (lf 12282159239) (lf 53332287332425) (lf 3522861) (lf 1130512370469748792)) (node (lf 16040452267) (lf 140752589668572) (lf 86871887822876) (lf 9076861015148939018260)) (node (lf 1564843) (lf 7315497005) (lf 117659421818926) (lf 1071986461069115472)) (node (lf 1035945575462789254) (lf 114852675792889672658288700) (lf 16844980232) (lf 1035945575462789254)))) (node (node (node (lf 1237127) (lf 12249124504285802504266) (lf 70927023841377) (lf 1130534358420930582)) (node (lf 10551960982613777399830) (lf 2056415) (lf 3342663) (lf 1130531064315183192)) (node (lf 64325255864357) (lf 15906709733) (lf 6420241643651337650206) (lf 891802891542118436)) (node (lf 16980091061) (lf 7449944113) (lf 9371909859828724056118) (lf 16980091061))) (node (node (lf 1302663) (lf 12544308438262711230546) (lf 141304291655872) (lf 91269867634726)) (node (lf 100617059360903) (lf 15101305037) (lf 3342697) (lf 1153059509691744372)) (node (lf 93696104730989123407855654) (lf 7986798663) (lf 7896161313535881281566) (lf 118753162035248)) (node (lf 17114341567) (lf 16577880275) (lf 139651399532616) (lf 17114341567))) (node (node (lf 12147990677) (lf 135804250415303) (lf 3359007) (lf 10402529328)) (node (lf 11068532865974057410602) (lf 15101321375) (lf 3473789) (lf 118753162035208)) (node (lf 1515703) (lf 15638241481) (lf 9371909854331165917228) (lf 1062958370958999622)) (node (lf 140750441906360) (lf 1144050111280365750) (lf 138553498501216) (lf 140750441906360))) (node (node (lf 12416376981) (lf 123709622509781) (lf 3424565) (lf 1153059505665212472)) (node (lf 35737416622125) (lf 942181) (lf 95667980976156) (lf 891795194289455126)) (node (lf 2056371) (lf 139104127393965) (lf 100067638165556) (lf 8781695132953935151192)) (node (lf 57729796874311) (lf 141304224653533) (lf 130852286480392) (lf 57729796874311))))) (node (node (node (node (lf 1196166) (lf 57730333810761) (lf 2089087) (lf 140754333728776)) (node (lf 14496743572) (lf 14564384969) (lf 3277113) (lf 1071965573368102982)) (node (lf 3691421747) (lf 1925351) (lf 112160655638556) (lf 747687703466000420)) (node (lf 4362575917) (lf 8523735087) (lf 117659824472116) (lf 9076897092324469669996))) (node (node (lf 13356032135) (lf 1941709) (lf 8658067553) (lf 891802896575283236)) (node (lf 6510092317) (lf 1663131) (lf 3490135) (lf 1130533264412213352)) (node (lf 134702591025317) (lf 1941733) (lf 7896017198347805163550) (lf 1098968476817162276)) (node (lf 4362592303) (lf 8657936433) (lf 139650862661696) (lf 4362592303))) (node (node (lf 1543675923) (lf 16443449557) (lf 3178761) (lf 1062940781927301158)) (node (lf 12349391012) (lf 16980353229) (lf 3482023) (lf 90165322481672)) (node (lf 135801968320663) (lf 15638257863) (lf 9371909846634584522782) (lf 1108004263508508720)) (node (lf 17114325151) (lf 139104664330421) (lf 9371909871923351961676) (lf 17114325151))) (node (node (lf 10256777044238822162438) (lf 135804116066455) (lf 3211559) (lf 138004547862576)) (node (lf 15906349229) (lf 70925010280529) (lf 3408255) (lf 1044953867785797640)) (node (lf 94905178124558540946620442) (lf 15906726059) (lf 105564793733166) (lf 9076870049835984470086)) (node (lf 15302557900) (lf 1024123) (lf 91269867290632) (lf 15302557900)))) (node (node (node (lf 1105927) (lf 14564270279) (lf 9445881521099734106334) (lf 1130538756333289492)) (node (lf 253979) (lf 778323) (lf 3522875) (lf 1153059506604736582)) (node (lf 12282388627) (lf 1876069) (lf 116558702215196) (lf 1044925280483147812)) (node (lf 4094009373) (lf 139654017663150) (lf 117659824472116) (lf 4094009373))) (node (node (lf 1188989884648439812) (lf 5839167571) (lf 141304359002337) (lf 972867689868099620)) (node (lf 1315106070263537668) (lf 8389402717) (lf 3375457) (lf 1153059508886437992)) (node (lf 9002857885867424759956) (lf 1876133) (lf 105563719991326) (lf 9076861023945032040484)) (node (lf 4228309023) (lf 7047094321) (lf 9298167925027583557696) (lf 4228309023))) (node (node (lf 14161207443) (lf 9003002018649834406036) (lf 3293449) (lf 1130537658029604902)) (node (lf 3154485291) (lf 8523620447) (lf 3449251) (lf 118753161773064)) (node (lf 9076653869361651826838) (lf 16040911015) (lf 95669054717996) (lf 1108015258624950320)) (node (lf 8657575985) (lf 1103514964915290292) (lf 139652339056726) (lf 8657575985))) (node (node (lf 10671546503) (lf 9076798001593970114710) (lf 3375405) (lf 135248185573424)) (node (lf 61026184060967) (lf 1153045214564942040) (lf 3539327) (lf 738671705970737172)) (node (lf 1548443) (lf 7315742765) (lf 117659421818926) (lf 1108004263508508752)) (node (lf 126458200129735) (lf 2056435) (lf 108862053597192) (lf 126458200129735)))) (node (node (node (lf 2617434119) (lf 127557845983430) (lf 9408965512754617893054) (lf 1130504671606538262)) (node (lf 10478164998020038606868) (lf 2056413) (lf 3547567) (lf 138004682096720)) (node (lf 64325255864371) (lf 7852630117) (lf 138548935098396) (lf 1107975676205858852)) (node (lf 12953559197) (lf 7449976913) (lf 112162400469046) (lf 12953559197))) (node (node (lf 1679517) (lf 1089988771796639890) (lf 141304291885248) (lf 1130504672680280102)) (node (lf 1324114369164140550) (lf 8389369933) (lf 3195235) (lf 1130538762373087342)) (node (lf 65424767508519) (lf 7047274535) (lf 112160789856286) (lf 108857020432432)) (node (lf 12953575607) (lf 1990771) (lf 1638472) (lf 12953575607))) (node (node (lf 10537312403) (lf 65426915254295) (lf 3391773) (lf 138001057775664)) (node (lf 1417261) (lf 8523603999) (lf 3391869) (lf 1044943972181000200)) (node (lf 171528109367350) (lf 1908841) (lf 112161729380396) (lf 9076861034940148318264)) (node (lf 1153027620231151800) (lf 69826975031351) (lf 139652204838996) (lf 1153027620231151800))) (node (node (lf 14429642887) (lf 1549287205854937160) (lf 3457327) (lf 1130531062167699512)) (node (lf 16040452263) (lf 140752589668568) (lf 9297870667660967264284) (lf 738672805482364950)) (node (lf 1564827) (lf 68726792233005) (lf 9371909855430677545006) (lf 1108015258624950352)) (node (lf 126458200121478) (lf 114852675792889672121417788) (lf 118757658394632) (lf 126458200121478)))) (node (node (node (lf 1368199) (lf 15906480331) (lf 70927023841345) (lf 1130538756467507222)) (node (lf 999903581552459926) (lf 1826971) (lf 3490125) (lf 1062968269717995608)) (node (lf 64325255864341) (lf 16443580645) (lf 7084324430306089467934) (lf 972867685371740196)) (node (lf 16980091053) (lf 8657952817) (lf 138550679928886) (lf 16980091053))) (node (node (lf 1433735) (lf 12544200349672429731860) (lf 3416479) (lf 137999850012710)) (node (lf 1035927981531652230) (lf 16980386013) (lf 3285391) (lf 1153059509825962102)) (node (lf 93696104730989123407855638) (lf 7986798631) (lf 116558836432926) (lf 127550328799280)) (node (lf 12819292335) (lf 16577880243) (lf 1671244) (lf 12819292335))) (node (node (lf 14295474325) (lf 119311441649815) (lf 3244321) (lf 16844980272)) (node (lf 11068532865973856059428) (lf 17114587351) (lf 3506557) (lf 127550328799240)) (node (lf 12953526453) (lf 128108541542600) (lf 139649520484396) (lf 1071965570347958342)) (node (lf 14295867593) (lf 1144050111280234678) (lf 139653010145376) (lf 14295867593))) (node (node (lf 14563860629) (lf 119311441764553) (lf 3408183) (lf 108862053679174)) (node (lf 3288719405) (lf 1594336947366314084) (lf 98966515908636) (lf 972859988790083606)) (node (lf 2056363) (lf 1135037413930598604) (lf 105565196386356) (lf 9076861052532334362712)) (node (lf 44535120453641) (lf 9445872513900345131228) (lf 138004682096648) (lf 44535120453641))))) (node (node (node (node (lf 1409359877) (lf 48933703852041) (lf 115457138711704186634616894) (lf 738675560972320788)) (node (lf 14497022102) (lf 15101272277) (lf 3309881) (lf 1130534361642156102)) (node (lf 12282405043) (lf 1990887) (lf 116558702215196) (lf 891802890870849572)) (node (lf 8389140541) (lf 139654017663206) (lf 1474612) (lf 9445840982098098176110))) (node (node (lf 145136138895364) (lf 6510223437) (lf 8658067521) (lf 1130512369127571492)) (node (lf 158336117375006) (lf 9224371956932425629850) (lf 3277145) (lf 1130534363923857512)) (node (lf 134702591025301) (lf 15906676901) (lf 98966650126366) (lf 1107975676206120996)) (node (lf 4362592287) (lf 7315529777) (lf 117660629778496) (lf 4362592287))) (node (node (lf 10134659219) (lf 14564368533) (lf 3211529) (lf 1071947981182058534)) (node (lf 15570616484) (lf 14832738461) (lf 3539313) (lf 891803990382395400)) (node (lf 7010591510958326464662) (lf 15638257831) (lf 123155906297886) (lf 1062977062656868400)) (node (lf 1581121) (lf 1135041812513980628) (lf 138552156323916) (lf 1581121))) (node (node (lf 10671546515) (lf 9076798002144061571270) (lf 3260711) (lf 138004682096688)) (node (lf 1062952877763674276) (lf 6510288977) (lf 3441023) (lf 1071975465952673800)) (node (lf 1564861) (lf 16040943819) (lf 105564793733166) (lf 1044953867785797712)) (node (lf 1630279) (lf 1040507) (lf 137999849668616) (lf 1630279)))) (node (node (node (lf 1543577607) (lf 15638012103) (lf 9445881521099734106302) (lf 1153059503249293332)) (node (lf 1286299) (lf 778315) (lf 3350935) (lf 138004279394384)) (node (lf 1089971177462849682) (lf 7315726437) (lf 117658213859356) (lf 1062939679261065252)) (node (lf 8389107757) (lf 139654017630382) (lf 139650057355316) (lf 8389107757))) (node (node (lf 145140366778374) (lf 14430150867) (lf 141304359002305) (lf 1044925283906158628)) (node (lf 12148121765) (lf 6510321693) (lf 3408225) (lf 1130537662727225452)) (node (lf 1499191) (lf 1892455) (lf 109961766567966) (lf 9076870031144286797860)) (node (lf 8523341879) (lf 13577380159482921549904) (lf 9371954901322555981888) (lf 8523341879))) (node (node (lf 7748434236364146507923) (lf 1761367) (lf 3326217) (lf 1130538757541249062)) (node (lf 11745468587) (lf 6510338079) (lf 3187075) (lf 135247849455624)) (node (lf 1515577) (lf 16577781959) (lf 98967589650476) (lf 1108016358136594480)) (node (lf 96718788228421268288241712) (lf 1135041811574325428) (lf 1835104) (lf 96718788228421268288241712))) (node (node (lf 12282224791) (lf 1777753) (lf 3457325) (lf 138005219033136)) (node (lf 91277957943850287122169894) (lf 123709958095064) (lf 7822131141761518780444) (lf 738671708118220820)) (node (lf 2056381) (lf 8389501005) (lf 1425454) (lf 1062977062656868432)) (node (lf 117661167575174) (lf 2056427) (lf 138001997414408) (lf 117661167575174)))) (node (node (node (lf 4764917767) (lf 15705145547) (lf 2105473) (lf 1130531059885998102)) (node (lf 990895282651873428) (lf 1810587) (lf 3162439) (lf 138005084799056)) (node (lf 29140480991253) (lf 7315693605) (lf 139648446742556) (lf 1153011673150652452)) (node (lf 16980123837) (lf 7449976881) (lf 1490998) (lf 16980123837))) (node (node (lf 1679533) (lf 1744981) (lf 1157564759124213952) (lf 891803996086911014)) (node (lf 12282355879) (lf 8389369885) (lf 3178857) (lf 1153059509289091182)) (node (lf 65424767508503) (lf 7449927751) (lf 9298077834343338311710) (lf 972886377069330480)) (node (lf 12953575599) (lf 16577896691) (lf 117661166649416) (lf 12953575599))) (node (node (lf 12147925139) (lf 65426780905495) (lf 3490077) (lf 108862053597232)) (node (lf 59926672416805) (lf 15101321431) (lf 3416479) (lf 1062958370958917640)) (node (lf 12416639157) (lf 1621353597059760200) (lf 1409068) (lf 972886377069412422)) (node (lf 140750441922748) (lf 13798700558169410289718) (lf 123159664394326) (lf 140750441922748))) (node (node (lf 14429905047) (lf 1549291054346977352) (lf 3244337) (lf 1130534360702631992)) (node (lf 16040583343) (lf 140752589652184) (lf 94568469331996) (lf 738672807629848598)) (node (lf 2056383) (lf 139104127639725) (lf 123156980039726) (lf 1108016358136594512)) (node (lf 1646665) (lf 114852565098911132447113276) (lf 138004279394312) (lf 1646665)))) (node (node (node (lf 1630343) (lf 1679563) (lf 8658083937) (lf 747687708499165220)) (node (lf 4362330141) (lf 2056403) (lf 3244369) (lf 1130538760896692312)) (node (lf 64324987297813) (lf 1908965) (lf 94568603549726) (lf 1044925280483409956)) (node (lf 16980091037) (lf 7449747505) (lf 139650191573046) (lf 16980091037))) (node (node (lf 1433759) (lf 102762974726248130400632852) (lf 3482023) (lf 1130522264866586662)) (node (lf 15637733541) (lf 15101304989) (lf 3375473) (lf 747680004065902600)) (node (lf 135802102669491) (lf 6912794663) (lf 9298113863140357341214) (lf 129749620490288)) (node (lf 12819292319) (lf 9224480056519836713138) (lf 116561923440716) (lf 12819292319))) (node (node (lf 14295670933) (lf 135804250415255) (lf 3195173) (lf 138003205521456)) (node (lf 11611234469) (lf 14967038111) (lf 3539325) (lf 129749620490248)) (node (lf 12953526453) (lf 7449976939) (lf 98967723868206) (lf 8560262136579375169606)) (node (lf 14228750536) (lf 1112522164304265398) (lf 9372081019704308629600) (lf 14228750536))) (node (node (lf 14564139159) (lf 14564384981) (lf 3424567) (lf 138001997496390)) (node (lf 4362477615) (lf 1892581) (lf 9297969746852769595420) (lf 1107967979624464406)) (node (lf 2056347) (lf 1135037413930598572) (lf 109963242962996) (lf 8781713156148537688168)) (node (lf 57730333745223) (lf 9445872513900345000124) (lf 135250333057032) (lf 57730333745223))))) (node (node (node (node (lf 2483101701) (lf 57729796874249) (lf 115457138711704186097745982) (lf 1130494775867523092)) (node (lf 14497022100) (lf 14564368585) (lf 3359035) (lf 1130537660177088582)) (node (lf 12148170899) (lf 1990891) (lf 117658213859356) (lf 90165322580004)) (node (lf 4094074925) (lf 1144045712696983726) (lf 138550545711156) (lf 4094074925))) (node (node (lf 1188989884648439812) (lf 6510223433) (lf 70926889394241) (lf 90170356006948)) (node (lf 1351717) (lf 6510321749) (lf 3342681) (lf 1099005862830047336)) (node (lf 6936804533563976614036) (lf 2007269) (lf 9297969747952281223198) (lf 1153011673150914596)) (node (lf 8523358271) (lf 8657903697) (lf 9371909865326282195008) (lf 8523358271))) (node (node (lf 12013707411) (lf 134704738771093) (lf 3227913) (lf 1130534359494672422)) (node (lf 15570763942) (lf 16980353181) (lf 3252619) (lf 108856349163528)) (node (lf 9076653869361651925158) (lf 16577847527) (lf 138549069316126) (lf 1071984262045827120)) (node (lf 4362543153) (lf 1135041812513980596) (lf 139651667968076) (lf 4362543153))) (node (node (lf 12282159251) (lf 8191327264458147414166) (lf 3309863) (lf 138005084799024)) (node (lf 1433647) (lf 106390194929471084095537232) (lf 3473791) (lf 1108015258624950280)) (node (lf 1548467) (lf 16040943787) (lf 9371810776238875213870) (lf 1062968266563715152)) (node (lf 1468229558448218118) (lf 2072827) (lf 10402267144) (lf 1468229558448218118)))) (node (node (node (lf 2617319431) (lf 128107668906183) (lf 9445881521099733975230) (lf 1130494776001740822)) (node (lf 1302683) (lf 1827037) (lf 3408193) (lf 129752774836304)) (node (lf 1482805) (lf 7852597349) (lf 9371909845535072895004) (lf 1071946878650023972)) (node (lf 12953559221) (lf 1144045712696983726) (lf 105565330604086) (lf 12953559221))) (node (node (lf 145140366778372) (lf 14295916691) (lf 141304224555201) (lf 1153059504323035172)) (node (lf 125356406571173) (lf 6241820749) (lf 3490145) (lf 1108015261108060268)) (node (lf 31339772796967) (lf 7986815079) (lf 7822338308443889827870) (lf 1107976775717486630)) (node (lf 8523341871) (lf 13577380159482921353264) (lf 138551351017536) (lf 8523341871))) (node (node (lf 46732801187861) (lf 65426915254343) (lf 3277077) (lf 1153012774474874918)) (node (lf 15772000427) (lf 8523604055) (lf 3219847) (lf 108857020432392)) (node (lf 35737953558581) (lf 16577781927) (lf 98967589650476) (lf 1153052355081388080)) (node (lf 106115624304824) (lf 2023543) (lf 2064508) (lf 106115624304824))) (node (node (lf 14429708439) (lf 53332287348821) (lf 3506477) (lf 140754333728816)) (node (lf 11142328850567662002218) (lf 1153045214564942040) (lf 7895918118056491204636) (lf 1107966880113098772)) (node (lf 1564851) (lf 8389500973) (lf 116559910174766) (lf 1071984262045827152)) (node (lf 126457260597382) (lf 114852675792889672658419772) (lf 10402529288) (lf 126457260597382)))) (node (node (node (lf 4765048839) (lf 1679437) (lf 8658083965) (lf 1062934734277804054)) (node (lf 1302559) (lf 1827027) (lf 3293511) (lf 140754333728848)) (node (lf 31339638464533) (lf 7852564517) (lf 9372080982320913285148) (lf 828752496758816804)) (node (lf 12685058205) (lf 7449944145) (lf 117659958689846) (lf 12685058205))) (node (node (lf 13691617436) (lf 64327403610133) (lf 1157564759124213952) (lf 1130512369261789222)) (node (lf 12282290311) (lf 15101305045) (lf 3309929) (lf 1130538762775740532)) (node (lf 65424633159703) (lf 7449927719) (lf 1294366) (lf 1107994367903711280)) (node (lf 12953575583) (lf 16443662547) (lf 138551887888456) (lf 12953575583))) (node (node (lf 14295408787) (lf 103367511432038939215151126) (lf 3522845) (lf 138001997414448)) (node (lf 90673421238059478307651620) (lf 17114603743) (lf 3441021) (lf 1071965570347876360)) (node (lf 12953526455) (lf 15638257865) (lf 117659287601196) (lf 1044943972181082182)) (node (lf 140750441922744) (lf 1144050111280365782) (lf 139652339056726) (lf 140750441922744))) (node (node (lf 7896026205551422750854) (lf 1549291054346960968) (lf 3309873) (lf 1130538758749208632)) (node (lf 1071961176664260774) (lf 843877) (lf 94568469331996) (lf 7305658333195195957270)) (node (lf 1466523) (lf 139104127590573) (lf 139649654702126) (lf 1108019656671526992)) (node (lf 48933703852103) (lf 141304224719085) (lf 129752774836232) (lf 48933703852103)))) (node (node (node (lf 11208417415) (lf 15906611405) (lf 8658083905) (lf 90170355744804)) (node (lf 6509813789) (lf 1728667) (lf 3391829) (lf 1153059507812696152)) (node (lf 93091568025198314593337364) (lf 15638241445) (lf 95668115193886) (lf 1062939679261327396)) (node (lf 9298023808193998979228) (lf 7315726417) (lf 109964048269376) (lf 9298023808193998979228))) (node (node (lf 11678236806) (lf 14564368595) (lf 3514795) (lf 1044926383417786406)) (node (lf 15637880999) (lf 16980353237) (lf 3408241) (lf 891795194289242120)) (node (lf 135802505339063) (lf 16040927463) (lf 117658348077086) (lf 130849266335792)) (node (lf 17114325175) (lf 68727329169461) (lf 9298113888429124780108) (lf 17114325175))) (node (node (lf 1237015) (lf 118211661586583) (lf 3260709) (lf 138004279394352)) (node (lf 15906218155) (lf 17114587295) (lf 3359103) (lf 130849266335752)) (node (lf 1515701) (lf 16040960235) (lf 7896026214343152943150) (lf 8781623065464292442182)) (node (lf 15302492360) (lf 1144050110474928310) (lf 139654889193596) (lf 15302492360))) (node (node (lf 14564139157) (lf 123709622509769) (lf 3178809) (lf 1130531063107223622)) (node (lf 4362477613) (lf 1925349) (lf 100066027552796) (lf 9076861016248450646038)) (node (lf 9224227824150015983770) (lf 1067481769849749676) (lf 112162266251316) (lf 9076861061328427384936)) (node (lf 48933166964745) (lf 9445872513899808129212) (lf 138005219033096) (lf 48933166964745))))))
set_option maxRecDepth 524288 in
private def p12327 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x38c361433b867607a21b5c04300c5096e1a1820f04b50d7609b87df05f60cee3f5849686730c6410682218446077a10ec221043a0a92084c31d06b9038e38e80e302110c4e00887ee82870fdc21940e38616038c1a1835c81c70bdc38c801101c60d1419f83410e061c843f887fb0052112c2548467067202c2071c71906260c2c19d81430e060044185870701c6088c3f481de81c70bdc22584a908ce02c407380e282871c6c38c801102850cee18587b886271ec438f83130e460c2c38c836b06820cec3f8436b80221c7c189872306160cec38d8001089a123424c87ef0e4a0ed417b844d08961234254849908ce07a43fa824d04a20dac381433b8422090c0f04153849204941e541098e3a1ec40a940e381d60e8c390402f86761f32016c37d07ee038c06f81090f1a05fa000c02d000200ba1aec20d06b5054e38e815306ba1c0a1d1c35f07110d7638c833d00220ecc38b83a3000a1fec376871b0f9e09441ae43b38e320cf400883b30dea0e8c00280450dd90e8e19e87c082a71c741a287190022054c18c83a30e36050e016844d091a12640a180bb0fca0d6a0a1c7ef0e4a0d140a186f504a207a419a872106be02d41c443a38e3a0d140a983190f710e3e1c4872086d70f740a186f482a71c743d8815286bb01e437a433981d61c1a059c33b026e02ca0a9c71f0e3a1c640a9838e85f70cf4059415386ba1c0c17d80bf0e2e00443fd8029089612a4242812d0faa054a17dc35d0e060d141d18725017e1c5c05d80e70e0e00443fd8029089612a423b844d091a126419c81e9090a111426784b3038e054c08083d106d60bea1d1c0110ff600a422584a9090a1134246835d0e0612641d181410e2e04b40a981410e2e1f560e3870687470d1438383a30e4e1f543fe83350e42102421d47fd83d209341ed8409072a1c821aec0110ff600a422584a908ce11342468499067a0d7439287df01661bd4099807d0e2d1fee00287fa86bb0cf4008802d08960d74254812d08ce02ca3fdc6ed0ff309143fbc31d042207821aec34106b90ece09880b3076611823eac3dd0faa0934390833503d11fd619e80b303d204b412683dc8fe709443e7c7cf03d10d7619e8445089a112c267848d095212cc24c846703d202c412680e706b91fc638c871b00221c943e787ee87671334221802c871f1c6438f87f10e060cf438d8011005a1134225848d0952126423387ef03d202cc0588725049a04b4073870701d61c841c7840907461c9a1aec3dd060e0ecc1c482fb06ba1c823f8c0bf068a1c6c38c8011005a113424684990fde1c943f886f5028602ec383839501e61c823f8c05f01091fbe19c824f03d11fb60e182df01351fae254846687c30c341aa438f868e0f84183838e8fd307d401647e781d602c21bec3f706fa0c1c1e247e584261b0c0fa820d0e3200440798721066a00b4226848d0932079a3d3c0230f4d1f8e11682688fc30ed419383088fb304dc3ec47df867209540f447dd8e76004425b802b029712a42254149829205bc0a54109878a042418047db8372056a12dc25b03e11f1605887c500551f66199801301651f5e25d84508f3b00740f74791856e1cfe16a82ec879b01bc16e826884b309640f543c9877e142a180c3cd06020f22261c4d908db130c236473d85da0b5c21982f288e3124c238473b86620d5209fc32b015d04f609f813d02fd06ee0dd814481df03bc1f2879087bf05fc1dd810c87b70f6c18283de89d71cf439f83910e75132e047879d05490bd615b82b903c50bce17a828f05e5122e27581630926122a23ec4cb08f91f561a3840907b11f4e16c82ec8fa310241c247cf8f7a00b23e0c0110f811f3609980b28f9706d40e747c9867a079a3e3c34b06111f161c684428f8700a422ec45d099e111223ac4c708e91f060f387bf80521ef624a84cd08851eee11c84d70943132c25043b986120fac1dc82a48f7308441ad47b7834607323dac4cd09290fbe1f183ee8f670cfc1ad43b787d60edc152447f82a21184266847e8f270b7c0e18410837b06f43c945dd831a0dcc1f9409b811e026a2d6c35f03b116ae0dc841087ff0ffc2d684170b550ffe20f84250bb907661f383fd07fe0ed4190830883af07640b281d6895710fc25543d5862202a217cc3d505f20d52240c7ad0901104e1f48412890712ec24147b1841a1ea23d7c323043e078a3d6c4cf08b91eae1da83dc8f530d0c0f744a5897612923d3c35103dd0b0602b800280b70b0402d47a586a207ca26fc3510175134e0c981d4898306540ea444f8976113a256c3e707fd114e22984ac894712c4251440d87d2103225ec4bd075d11e623c84cb09ad12fe06680f688770c1418383848763134c1b7843b097e0ec225ec4df09c212f221ec43d09811e6e0c5879a8f4710fc26847a182c2073a1bcc3e703360de4200445389aa114a3cfc79903991e76025809a84af08ac12b479b856a0dbc1f9479988b2123a3cbc19700b21e223cac15901091e4e047806d01350e36266846087170e2c181838c892313ac0e68441888212423c8c40709ce11ce26184728f1f16440a7857c8f1b07040da8432808b0114001445989aa134a22ac4e108b110fe27084de82b7056c0c781ce812b10fc22a405b811a016c04a478b860e0c0c047809b00de01b41ee4789811a02523c3c2250b75) (ReplayFast.packedGroup 6 0x11ae07d80cb06e2036211ec23d09ad074e0dc842d03a5115e0ab87ca877705843e5433b844a0cea0dac1b502b502660c582af077e115c26e809886430c84313837e85670acc1f9428d8196177209cc0fb0271011e1dd8046822b0e3c23580d681270454049421984320a34173448386520c941bc447b819603ec06c409986e60acc04c4479833a12b2239c2b307e90d8e0ce805a823f0efc08f423d894208f20d9c1b306c5113e0c483bf07e1103e15c82ec880f0e0c203440b85ae10ac177411f8312047c1f8422f845e0132056c0ad08160fdc072440b815a04a21bec22d04cd0d9e00d800282730e0c19d40e981d204e21adc4db08b60b9a19dc4bd080d06f616c81bc81db11cc07641d5832a075208fc479023d07560da81d486630f4c20242af830e0abc0278092860305840eb42ff8372134a124c4a309d107a610a82a4838f091c1804015838e07a400b80150d7907a60e386c500261afa0e3c00d001e004437b402b801e07fc19e802b0f7a07a20dfc4810232113a082c45d0001010e259804303de1d8423d8629037e0cc419f86e70056110c1c6810507120bfc1ad41bf8966010c0f7876108f61b9c003800509921cac3788753017a1fe425d87310ef60cec0df4043808607d4267404388f608343b086e708860e340218007000a132439586f10ea602f4398837d037f1bfc0a8c0190089010e23d820d0ec2110c1c681050f6a07d40218753017e102c3984105866212cc07380f30e62029619e80b0808711ec108877b0ee61d2c223840f08860e34106876109660cfc1c4838b060e0d9c021872b017a1cc41be86ff0d86025c0e382e50149010e23d814d0892120c22287ad06b212cc35886af014e12040618783096204b40df804304921bc408b815080870f2c1e2810500850cc6259847b067e1b9c005800d001e004437f87310ec203cc198807503e5011e023810c8963006c25846c3803200fa23dc47b0efd18a625981f503de12ec3b041ef803a07ba313c307079518960c981ce8bbb0e3c23580d887670c141d945ab86560782270c26103e5137e19581e289ab0d9c06844cf80021b9a028c0510155133625b814b00010cde19b87e689931b9c00380c10e55120608c8480898f00843d44481862e02aa227c48102a10146227805089771b9c0fd8772897301a402644b38e961dcc1ce878088f711ec3b94297852e0bb222fc25103ee07a2227c44f08bd0b1602c8197058a1e2223dc3ab0e9504ee23d813a88ef003c23b4487867a005c0758486896303cc1a580ba86c7055c0e740df81be0d8c06844af87560e5c38744a98492078a24fc32303c51276252827689371c241298712892f0c740ef4495863a1eca1ebc34107ad124e31186250549123619980b089130eac1ce8728890f102c24c82730161121610087dc805f003c017433b802e0cea1aec01706b90df600b837c87eb0f8c2ee409987c60fd2049c0890125022e0458098880b0f94202446987c61e6a1f8c3e307e10fce1f183f2880f0f9420344578926115a22dc4b1095d1146258849a889b1234226416389aa058a208c4c70939103e263845a82c712240b1427984f21e4217dc01705f50c4e0ff83128817005c3e4440187d216aa026c09100990ef61f583bc87fb0fa420543fb87d2103a1f0c3e908210ede1f383fc87530f9c1fd437987ce1002131c34d04c50d3e1f487928663008c26f430b85860de217cc065000507be1a481ee84430c8c1104273891a11a212cc40907b5082e1a6825881c7135424f404b876e0a940258232805b00b43834063861e0d52021c19902fd00b622886c300860d3c0718353018a038c1048001049a018c38c802301c608243148627089a123425384b905f2137c1058725065e0d541f0827306160c3c1d4871f046a00b2105c24d00c61c641a8820a85f3132425c80e3025a0504392832f05f1018e07182090662004403181e8869f0d3c0718353018a11fe01187a488ef0014015402d8e4600b43934461869207ca1a7c0e30d86010c1a98719018a0044071820900c61fbc1a7445181c60d4c064444b803a07ca021c0430e350f76187873a82a70ed41938152869f1c941a7820b81c60e841d483990e3e1c9c390807f86be1f42021c0e306a60324021807d0de9010e021820b00fd07c6190835f07ee0dea03fc04303ea1b0c00680e306a6032406287190662018c3ef81e90e4a09341a7814100fd010e36180e306a603240628043025a0f7400680e30662080403187df03d21c94126834f00ff1eac391830f00fe1bb400287dc80c7038c10083d08087003403f86ed000a010c225871900460d440f8824d00c5112e071820102b216421eec7a70e31038e38e810901c5096e010825a84c7008413181f0805f04cc23f802e81c71c64071844b07ba1c6a225c7070e3a1b0c00887fb08960cb41a2833f0e061c8407580b108c2133422180248897038c0fa871d063a0d6a1eec1ff0d850e3e270848702c5018e031802508a212ec22440e38e3a038c084c3430211038e38e838f01c50f5e1da83d6871f006438c801b0e061b0c00586f5071e1b0c38c833d0fe61c6a1e8c495099a110c000438f8ff600ac37a844d091a12643ef872506820cf422584a908ce02c43fa870701ce03ac183838e8677094419d43b3860e0e2219dc33d06760df609882fa81c7)) (q (ReplayFast.packedGroup 6 0x9ac07586770c9a19b430d86b30262124a075c17502f2051424e80eb026b05ec0ba80f70cae18dc24c868481d705ec0ba80f707d203ac3078647026a09542b083830b3103ae09984a90c3215840758610895304cc12a8596893b05ec0ba80f702f2051432986330c2619c433a813704aa127220dc13307ce0fa42c7859b083616721e2c16d02ea0f9c1f481cf08650c8e1f583e90645091e12383c4893b03ac2af44998266124e075856089230cb4242448d872e196a245c3970cae0d24332448587da0fac195830888ef0e8403186ac88eb0eac31d447187561a52236c3ab0d2503560ca846c815303540544029800e00a2236c42f076d056e0ae815b03ae117e0dc8430839b03fc0e642d3829e07320f5c34303d509ce1f280cb09160a7a11ec295077e08f20d5c00705a5022e0d5808a816b056405a422f80ae08ba0cbc2b7032d041e010827280ab0154083445d85960b341648542889f0d4418442318446127a083c231020d104e18e81e088170f4c2d244078a7609bc29f4107820e12e2202c09f0142140219cc7550eca080436c42eb85560aa415385be85a30ce4175408b85a2018404542b3853e1e8c159414982060f6205cc071017205221e3c329078d02d603380b487df12440524185830a053c14a87990f6d0ee61a683b887b3032c0c3816287ab066c0bf43bd83120aca0dbc1b70f410ed61da83d882170d0c18440b5821602d21c4c17f01e303c426a4387869e03cc3c585f6823f0ad4027811e86f70bf41e3436d86360f1a1a5c34b070906660cc83c3057e0de21b3c18f0f950d5626183ee81b7130c06d433d88e2131219cc127065204aa198c3310b510cd60db815a8663107c2ed432f89a210fc052432386820f6218cc1f506a90396167829e819f033c07240ad833202b217cc019010501ae03582f8845f019411742f785060212177c26d01090bae1e2812a85cb015400142e385be070c20940d988da0362159c36d056504e60d7813885a707fc31342a383fe117214fc1af080d0406164810085370c3c1974177841211da0b9c2d302ed02960d68172802f005c05242958562113a0e9c19503a509ce1a484e084b30aec20542578326016a122c3270951072e16384ce837706dc1b0419785b20a1417741778362101205ac0b5037505ce1678330823b05940724105832e016a080c26f04ad03ce16f81c307f502c61b380f6814f086c10f82a48123001c188848480ff003c246400b80fe1ac400e85eb012217cc00c85e104a2006c2f1833d05360a7c133800b0bce047414a85ef03ee121c22f835d0bf212642fe8273068e0294073838705d6180417185d481230474110811d0646088c14381e280ff01fc0fa8221023901fe0798105016219ec080811d0122029c1a2831906be01fa053c0f3016204740b980a7054505ce05880f30c6a003c082811d01220c6431180070052110c1c683370d060d7c19f807f84460dec03f830882030e7434140f3823a024407980070632040401682210422088c31581e3046a0b94000849d0891040608e808d077903ce079869b02e61f02079c11d01220c641af80f304460dea079c091067e04741af80110052111422184470f5a0e3423a838901ce0294073811d020a03cc0bb80d301c2040430e81cb0152193c18b83f70c9105de046817680ff0cfc1af807e82e70cd419e8644820b04740588655020a00440468643044600dc06980e10c3e00a422287ad015205ae17b87c0820b07ec32c40b181220ce408e407f82d60a541c2807f02e5024608e809103ea0882048c105023a02440468323044608840f1803701a6038431680b106ce18fa058c007001e00a422284430f5a0e3405482f7062e02c435380e704861af41094105823a02340828245000e088c2494245820a091400e82590c72003c19986ae820b047411182450cc2023401b80d30c0a04141ea4605823a023401b80e104b21874007802908860e34302848c8cc304741d586428c0b039c35e4245823a1a043308007000a088c046803701c21814191822103c60914109466187560474046867b002200a422287ad044600dc06983d50cc11a0608e808d0caa00443218029088a1eb40bb811d01a603841ea861e8c870234321466184460234249c03701c200b2151c2a3011a0a6c14a829f077a124a321c0070c3e0ef60708177844600da0b9c29b02e605dc14f83bd07ee0fea1c3c35f08120e1a2fbc347071104762fb868e80a30c5c08e805084b3024437341418282096230bc7c3015117de04880030cc217dc34080010b661a6c321800b08860e343da861707561a82340c6b10bee07ec00e86808dcf008c001469b80361ac230bc08f041a0844340869b067a117c058861701ce1b0a35ec01d0d7901fe03f81d88d8b05ac0b981ce88bb00443df8312865f0cbc1aa402b849e00aa012c45d00491afe0fa800086d700341b546bd811e00fa358c09100051abe047803f01ce1f12314c20d0189189e00880288bbb0fb41b282a489a70c1417e83ca86c30b74037809a842b0d8410a44cf833a0eda23cc2c708f112ee16384ba81b3060c07c80d889930b1c26440b782b202dc06143f585520d6c1fa40d981960362264c059097512f615d82d708560bc225dc19d0f110a0616a828105d912ce0dc81ce8947064c0d9426985aa0a04134829105d9) (q (ReplayFast.packedGroup 6 0x6bc1f28148848f105c1594179884a05e2028c3a5048d002600480508347068c0d2851e84cb0dc407d83ae84c709ec3f141e987f20dd40f4425d872a1da212ac4eb048e1db41cc8770848f0e541d0876e848310a421185ae847b10742d8423b8342068c2b04233854e142a0e0c06f05ba07041e6422f84260c740f1420185fa078a039c07300d2000a0f7c4230a8d07b61c180ee82f311a43cc817882cf00cc0e6405b80b6059c0f6407180b2015400180730105019e0338071000507b611781e78072000a0e8c06b0fd907360ce82c701cd038e07184e283930b5420741c184ce0d343ce40f388560d3c07983470bee0e8c1a78365060e070c3f683e901e60b6404782bb04b217741d484cb04ba0904119411d838204720e3c27f028e0bcc0dfc2bb0865038e071823a83570b741be417d87fe05f421384210bbd05f61ff85af083216c20bdc2bb06f1014e029800282f3060c0e6411980da020401c82c0817b06e40ca82c3023102ce0188033017a11e2000c2070001004e00980b281df06bc077407b850a01ea0bac2ab06b60a520b6c2c306f1051e13f873e828b09341b54133883a05f203fc42300fd0466216811902f50476215811c82530f9c1ea41278686112a085c2d90215046608c83fa823b0b5c15d83fb07c204661a385ad09590336066811d097d045e00e81ec82170ae417840e78462078c1938378812308ac015c2b1047900a604883c50055003e0078028808b0114310409180560fa41f38161086500be2e583830ad500ae015802f0d16180c0fd8696805707bc355802b012202fc328409183de1aac1f683eb01221ad419f81c8812300bc34584870cdd00be1f683eb03de1aac1a181c8805700ac02280c8805719e4022862f0c0605b40bc80e70d3e024435d802b0d7204a408c857d005e07fc0a286508057024435d860301ce1a7c022862f000e0fb41f5831b0612042c1a2868b00561942048c0910645039e04880e706461aea073c679038e024402283ed07d605b40bc8127025215e409981d10ca10246301811701221a2c07380450c5e19e4003812d037e0c9c35c41458d160c740734091822e0fb41f581e7008a18bc0488602822f04b433c80450c5e180c003817507d205e43288147028a098c34582fb08c6119c3d6814b090206ac35c869f022e097405583d706221aaa093c04507d605b41f38179024d071e022862f07d60f9c087811906da1ae2093c31b024e0db208bc0450c5e0f9c0878119022e1ae40e3860c83df19bc1d5869683cf1aac0e8c34503930c7418440d58596089c06a829e83230b5c1fe418d85260a64178417d85960a7a0bdc42d080104d60d78272826306e42064127848e049a095c191036d048e0b08624823706e421684c0821b04341c440f783860d82075c1890f3e0a5206ac4ab05cd031e063873481530c5405440c78e86095437d40bd85fa0c0c1bf40118022001c30b407f831a0dbc15583f280fb114c173407b856e0bb2031c2bb01a90116022806303ea1e9c031807b008a02f42f6867f040e19f2031c07b00c6011432b80bd0cfe0fb41f4839906961a12031c04501ce0c941a880bd00c6197c33183ed07d20e441c2866480c7011405e806301ce0c9434683a10d21018e03d8045017a018c19480e70cfe0eac32b4063808a01f40318369092201fc03d8045017a19fc075865680c7124403f807b008a031c19580e700c61a1a075c4cd08ed039e1f683eb089d031e03d8045017a0fb41f5867f0d460d44192830880ff01ec02285ed00fb0d44242407b808a02f403d85f500fa17a203dc045017a01ec07583d1090a0cb400881e680f701141f683eb06561f1c03d80c70cb501ee1d583970cc9018e2668062808b01ec3188475008901ee03d85e9008a01f61d585f080f70114073820100fa0e3425a807b00fe03dc1ee866681ef01ec022807d071a12d4073820100fe011439d830f08e1039e022848501ce0eac24540e78cb619f41a480c787321a4a03ec00f008a01f40fa82070402196c19b869303de19f203fc3eb07ce031a03ec04500f60fb415083eb02fa0a6414983e7065601fc03e80f7077219b414d80e681ef01f41f583e70cae0f74073c0c70ccd01f624284b50f6a12343328349068e195c33687d90626184403e865c80ff003c022833708da011403f80e707d20e2a063c123078d011603d80c10cbe1a34022839d0d49011603d80c1018e19040988485018219fc2fa83470d520d7430a8045054601f434c4045803200140228608818f01ec06085f5018e03ac33f40c780f6030406340eb83f61a32063c48506921a9432f839d0d1901ee06380f7073603ac0b6829902ea05e414e831f021612141a08357067e051c08d813504ca0f140e8812b07d605b41f3817904fa01ec1684135878a0f9c1f485910b6e16e42da841707a61aea095c78f0b3d046e0bc8175028e0c7c08585ab023604d4344411b82f205d40a3816d03fe07ec1e281d10d2e05ec3fc82430256072420d86310c0e046c32541c98cda182c35b811b8392046c2bd417b8d3a106c31e40f784d60e6c2fa84850bca17a40bd817502f20d0419f81470bfe03dc24c85fa82170fb41f5810a873712141358673067e194c33a83c5073619e2135c353018d04c61a4848481d705e40ba814502f60a6414e80c70646121419f834301ee) (ReplayFast.packedGroup 6 0x6541dd856c80c312ec029804706e2089410c84e90b0616342c4806102e604e42bc83cf033a055c05c40718a7e12ec029804706e2089410c84e90a92029403840938126024404f805b032a046c04d851502ae06c408087cb09f1024e048802f00aa149429f82c9055213c429d822500fb01f415740918122036406d8055012600cc2de82cd006617143c3817481b70364048803305d600bc02a85210a5e14d429883bf04561eec03f40d9812200bc02d803301b2128c07280db0b79039601985c081b7016c02a80470066171c030859281b300cc299409380661602048c093005e015404880b7813e1422050c09f0a250246292853b0a7e13c42a3804f0121024e02d81950126046c04f81b30137142c089850c812f027c27d409381b6016c0ca802f00aa149429d853f09e2024c08d8548812708ac04b80e5014a147c22b852880b7016c2d0408d86c60732038c0b70a5101be0d082d280b700bc0508536809b06ac046403987be0b8a017c1d1005e01c41598594805f01c401c85c9005e0f8c0da807100b600f402681030312024c0d680a509c61164037808902c6026c2398554813715a40658552812700bc01e804d036a15dc0db85c70ab606a40658089012501be281847309ed00be01781b500e201bc01e82b30b2615440d7856080df00bc038806f0b3a055c08c406f838216c2017c1b500e200e409d802f035a00f42e080710072155c0808570805f04ec09681b500e200e404d80d90ab2170c01e802f044a04c4132833d051900e601c82c100dd036609d812d036a01c4051809a80df01bc13e80828137016c047850f0a2e0b741b0806f04fa08b406c83e7057e098c0b282a5013608541bc413b847a04ec01e80a509c615540268089029215b209dc07100b6144c038805b03a604ec280423d83a616c409d85de83a701c402d81c1014600f402684f50306056c27c41c1814606de038805b0a2906d603882c70b9201c4159803d009a00cc2b685d10b2a029427181b5029215520dac0890a11043e0c080fd021d04c62b381bb0ae5036611681c0812b0604087407183a201c404a85a1032606da04ac555012a01c401981310b7603642e74131838a01c4019805505c204c20c7c14f09fd056e07c810f829e0a82038c1d100e204ec086c2e101c710c41804097809e038a04ac03d0ad90246137809081030ecc08640718a12028c2d04055821e015401e804c80b3089429a40558a6e02842d087db00aa02842d0405580aa01c404b82e1012a0162038c18f00aa025c170815d012a06cc038815b00ba02020adc09f0a0901c60878071013e044e28a806109fd02560ae815b03ad01562648055080a05740e9406180c2025202ac4c9080a043c0da8055047a044c06582cd01f607b2089c4c9022508f604f84c909ed045608a850c82b70d9c21a413383f61d72056c35706b20c22038c0ad00e2013409982e102b504ce29f809f0992141a056c071033a013405681328227027c28a40ad815a027c0ae81130a1102b60ae818f05c202b40eb845f039d02b60ae818f047a075c05681ce847b14740ae81d3052615240d7c1af020104ce038823d013e092409985028493027c1628508847b013429b4233876201fa078c28301e207f60a88084820b0ab415384ec80e3013408280a10a7e041405180a100e213c2082c5a50a56027c2808071820a00cc038828303b9079e295809f0a01062e0c5826a835703f407d851a833b01542ae417d884609ca02ac04d00aa147c04f805909f10556155807f044e0d6a02cc15d00b20206361808082670574089c05900e60202078c283010d0156026851f01421592026c04d00aa157419a856480ab074402a40d1860a0dea02ac0550b1a03c402a80d1022604ac0d7854d020215fa089c03500aa03c4089854d083a04cc271845908d2161c09dc195036d03c602a804d0af5034620e858c80ab074402a406d85be070c06880f10f160b8a02ac04d066a16c41708439047a01b41c5805507b60a6c1c18784820303ec080411584de142a089c03309f50136026858482030b2c1c1837106750136080804d014613e2036c15500da00e4161410183a2040426480a30a1104060e282e102fa028c0268515038a0b8421b829c809b01343cb40db855a08ca04ac3d3014a09240804093856a0f8c0c380db08e6134426d838f012a024a088c10303520f6409d40db86e6036c23940d781960dbc1f180d70222067206bc3e3022a044c1aa80d682df1b6c19c81fd0d9d049604281250105026e1ed83b504fa0d340d5405580aa079a026c06b05220a3c04d816f0072079c172804c858f09f411681db03810a360c5846a833b03ec14640ef8706032c07f80ee804f07d401340af833a0b1c24180ae85a30b0404142c385ca0202159c15902310a860d383ee853b0e2c0e54131887204c20e5c38301fa1d3a05ac0b5007505fe16f81c3070d05c604e81d10a8904f6163879706c604c623c8321039502b60b8816f02be02b206cc37308e6036426c40df856e092a059c4230a25023607f8518808f064c0dc808d07d210b423c84bb03aa074c05983a301be04c40bf813d008d0a6e205858e853302942944293883a1522133c41d04cd00ee01d800284f710a411e4273844a0fd2135c371044a0864237847a84330aa422d84510431099e21185de8293)))) (q (q (ReplayFast.packedGroup 6 0x39c3e983b70856018c01880d3071600fc00e805d007200bc3ca83db00aa1cb43b180110dd1002e040819b06f20da400583b7061600f417480e7047e00aa010c081033600841218049806a039a010c327007a00c4040819b04b200d4073824503be0f0c1e08071050200e404182f300ce018403583f705f20f6c02a80490086008407a805080e300f421782f2804301c400f80c500420374358812880e3066c06080ad06ea033a008c011000e05aa034c03303c5007e10980710b65000e0308069003e000a030c47f017e084c2d980bf00e10126001804900c101c6038807d00ea01fc368408d80860146028839507261d02045c4af0e1502263a283930e8d020615d803c80ff01f40fc86e280fb01c403a820303ee1b4a03ac207040a04ca038c16f067208240ff875680df092c24f817a80db0a4414b405b84f2051c0f0402f805e016c2b34055853601542d3406585e606fc17640518e9a0e943ba401780a209541ce83ab0ef9003e0ff8007001e0c5c1518011088a110c3d6838d0156005c08882fa801308dc004401b803608a202cc01b04e9015e00d8276809f01741e1824a809b09fc0e44039807200f600d85cc807301bc25e806f00ae034c0cf80390a1201fc01e809d0a8e109407f846909ba11040278070807b02240c180d30346027428f8547009a109402c4039837a00f43f6806d00ca00e2037c05700de175c286858b0112027429f81bd007a165c2b8814901f2123c20f804e80df015c03781bd007a01d42e88089007a06f403e841f059e020407f8094810300f40de80ef0ac101f6167823b030615742bc80f90196107c1c1829f026a0a84273812f01d901d60c1851509f613fc27c841f02b501be02b850900de0274292854901fe107c04a8071816a14a2037c05700fa152428f82cf01f2032c20f81ec80b3035c0bc403983860fa4047803880af015c02c85d70a1a02740e8853e80b3006c02b80590a22176c00d817080b3016402b807100de173c01e81d100e900e6040803880eb10940de823b086616742bb8197029e03f407585d280df01c402b805900de027429b406f8a2a144c16b842500de13c40de803d09fe13e407e818500f6142a037c2d700de13e4289842500f6142c14a84d1016a115404584fe80df144c21280fd034a144c03d83c90a160ac411580eb052a05340c784d70942019c177823880b3015c27d858d013a074429240578b92006c0388585080610cc20f850900ae1764046803d032e01ba02bc01b080610cc02c8075007a015c2ba4075859e060420f81bd007a042c0cb80750ac2091c2c94059859e060420f84030126025c04e851d0122134421f80b500b102461de8090812f027428f4093848e027428e8091806a14ca02bc38b00ad023604e854680df06f40c0808d0a1613fc0378512811b06f42e7859500eb02240c081a707ca053c08183d3012a029408f84e309ca15bc0b1847d01d101c603880750b0901fe04e852480eb006c2e6807500fe0a1412c85d080ff174400d819b0b9a04740cd82bb085612b41db837509a607641d1819080eb01d429b807d813a142203ac01b0b9a06f401e85c9083e1654087856c80e3153c00d85cd00e201d42ad801b0b9a00f40794075807a06f420f85570aa2043c2a540718a3a027427b406f877e0ac419783f0805f0e0c2b1401b803601bc0178075007a00bc20a81d500e101be017807500de10540ea80b280eb00bc037803d0852079a017c415060200ba038c09f03dd00be214806f03ce0b8420a817f005d015602a85b080df01bc0188033082a04f2037c267082a0bfc120405b8706168a00dc01b013e016a00dc06f003614da037c06f0b4101ae03586c2803704ac00d406f8146016a030c28705a1016e00d80310a11015e20f81ca80ab093414d404f830201ba017c27b066100ae1f381e88037006c017802b013e1472015c01b00b600ac12b84f6803700ac00d805b04ae076c01b401b809e027c2d9805b00c206e40b081cf02d2006c02782cd0056095c113805501920d4c038836f00fe055411984d904da03ec21e808709f20eb402b83810161015602a813e80e3095c289406180b60b84071801b80b6058402a819503661f2c09f801a809f00bc29b403b80ae00ea00dc0c901860d1400d80ba805700ac2aa404783fa021a015c05b02c2016c01581930966016c0158167021900ae023809f0056142a023c02f0a7600ae023802b00b609c42d9816101e1011e023802b013e0452023c02b005e101a015c05b00ea06e4091806100b6011c017816100e202dc278853b009e00ac078828b02aa16ca038c02f00aa01c2030c05b00ea06e4091802f00c202842a3407580c2043402d4071812e1492030c071016e0184038c03301190186023805b005e018416d842d017a075429984f10316147a030c02f00b606540238061020a055c03a87cb05ee152428f80d50a59018602a802f00b614940c381950a9213c429482cb0112040c09a83bb0a3d01662a482990a7d011e02d8059008e06e4091404785c2016c02380e280b3011c048802f00aa018402c82cd013e05f4289405980b20b2427785390132150202cc05902fa13ca02cc2a9042e05f402c807d0a79018603082cd013e05f427e40618a460b240be8526808f0154017805b0122024c0578071008e1174030818704d6) (ReplayFast.packedGroup 5 0xf2040c1c7007901fe0a3803c80fb0a0401e40798e7a00f203ac279007901c616a803c80df0ba401e4069850a00f2033c2b70079016e144803c80b30b5c01e405785b200f2029c2f30079013e176803c80970af401e4049857200f2022c03d003e103c00e82d50446118400b4029807a00a420a818c807708c41438220805f0014365805b0e69008e0418053003a008a010c02f0041009612e8738800f001c01280a8804f057c01c4023803e0c74034401b8dca1da4024805b0ef204243af400d82c20032009c0bf01820332006c5ab0191001600286c900c21cca002c05100c61b1a000c0010026008c04240018d82004c384804b00e21c1410686c100021bac00280230de6003400987090e1600b400d849b004e11242528057046e0e7c01d871100ce1c3200dc6c100021bac00280230de6003400980450e11000636080130e12006c385804f005a01bc0a98711061e0004224814b094a12dc02c8319049a00ec1d383330e2a0504380406f8d82004c384801b0e16013c01186f309360164253844d0d820004385401b80261c24360801b0097018c016404580b2129c22680268047008c38586c100261c240228061098e1c12022c0230e16006e360820d00361c12011c07900ea1b040098709009e01bc0ed8353008a187c18c830f061a1c4438682130046086c10f802d0096041c01d407580260d4c199807f0e0101be1a98075005a0204380807d00dd0206009835300ff000c064407d861a00ec1d3870d03e21c5203cc6c100261c2402784b702961afa03ac3530e220c3c03a80c880df1b040098709009e0ccc037831880eb1b040098709009e000c3808333063212dc0a5817700f21baa038c6c10037004c384806103ca004c384802d003e0c7435f8447089210442528057046a078c10b801a80cf0d7c033406f896e052c000401380de004c385802d050e08c41cf870c80df004c385802d00921b02009c6c1005a004c382821100b5004e12d86f3041e01c405f870100de1c4c00984650fae04dc36087f903d6051437540718f4e030a037c20f041501ae16b840e80cf0d1c3f0401b83ea006a02cc1f500b1015e0fa805680c708142d9406183fe16ca02dc1fb0b6501460fb85b2809f08242d94049840e16ca01dc489011500e60e2803880630afc027402f818e094412786fc80431be406382530e6d005e00b825500420222015c2f500b5008e12f8261014d008612a8397073e1d22008c35100460b540f9400b8022002c121808103360122008c04701020084185819b01ce002c01e806d00de00ec010819b00160c2c040803d00da01bc0a8837906ee016c11081f501c2)) (q (ReplayFast.packedGroup 4 0x940008023001200e402380c1001a000c01b803d024e003c1ed8055017e010c00a800700421692003c3a5005a001c370400f804a1e52001c009004a001401a80028013009400280010046014c023800d00fa01340358085010200ac01b8409003a004c01f400180e600940028001007a000e093822e8003009402380c1063a00141ab815f02b20064001815100be014c0a6800d00ca10cc1ed8057097601dc0f980270462010402a8043011a10ec1e58009074a00043a187510cd219ac366872f001e1cda004c025005a1bbc3b580090eed0096034803b009d00360b0804b00b600a403481d70d8a0094006404b82c2011a018c04b00d201b4018404b80ba01a4043815d00ce01e2019c04b006601fc028402b8056007a028c2010895013e02d87f7002e16ac06280c9005f0564258402580de104c11f821d092d006e0058199027d0016038804f003e088424a800500e2013c00f84950442006c01780250ecd00be038804f073a00ba002c00500a2018c03086df072a1b72031c759072a1d6a028c06300a21b5c1ca86d480e3019c02481dc809f013c038811680fb06ec07b808080570c74015406b80ea1ebc03e403d80d600f2008c01100790136026803c8113037c01e408584d200f2015c02b007901b6036803c80cb019401e407b80f6) (q (ReplayFast.packedGroup 2 0x18a40178016800f00940028001003e000c019800b008a00da001c025000a000400f801d00da014c006803100f601d4160805900220224225814301a2006c3144001804a0014006800100ce076c03c8363001600da000c025000a011c00680010106000c09282e5024200741178231009205b403c40038462) (ReplayFast.packedGroup 0 0x94006800700f20124000800309be001400f8231008e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12327 : (runProg 5 (evenMask 217) (s12327,get4 s12327 0) p12327).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h39 h56 h60 h76 h80 h88 h98 h103 h104 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4637 u39 39) u60 60) u103 103) u124 124)
  have u81 := (R (R (R (R Z4638 u39 39) u60 60) u103 103) u124 124)
  have u33 := (R (R (R (R Z4639 u39 39) u60 60) u103 103) u124 124)
  have u97 := (R (R (R (R Z4640 u39 39) u60 60) u103 103) u124 124)
  have u72 := (R (R (R (R (R Z4880 u8 8) u39 39) u60 60) u103 103) u124 124)
  have u84 := (R (R (R (R (R Z5394 u20 20) u39 39) u60 60) u103 103) u124 124)
  have u68 := (R u84 (R u76 (R u72 Z184 72) 76) 84)
  have u71 := (R (R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88) u104 104)
  have u70 := (R (R (R (R u72 (R Z405 u68 68) 72) u80 80) u88 88) u104 104)
  have u66 := (R u98 (R u70 (R u65 Z68 65) 70) 98)
  have u69 := (R u71 (R u70 (R u65 Z221 65) 70) 71)
  have u6 := (R u70 Z247 70)
  have u7 := (R u71 Z300 71)
  have good : Claims4 f s12327 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1828,Z3209,(R Z6026 u68 68)⟩,⟨(R (R u76 (R Z612 u68 68) 76) u80 80),(R u76 Z2275 76),Z3582,Z6582⟩,⟨(R (R Z1222 u8 8) u20 20),(R u113 Z2508 113),(R (R Z5145 u60 60) u124 124),(R Z7489 u88 88)⟩,⟨(R u29 Z1501 29),Z2787,(R (R Z5622 u60 60) u124 124),Z7844⟩⟩,⟨⟨(R u65 Z129 65),(R u98 (R u70 Z1968 70) 98),Z3274,(R Z6356 u88 88)⟩,⟨(R u16 Z787 16),(R u109 Z2325 109),Z3710,Z6654⟩,⟨Z1345,(R u113 Z2553 113),Z5238,(R Z7542 u104 104)⟩,⟨(R u29 Z1554 29),(R u56 Z2853 56),(R (R (R (R Z5729 u39 39) u60 60) u103 103) u124 124),(R u29 Z1554 29)⟩⟩,⟨⟨Z406,Z2165,Z3339,Z6428⟩,⟨(R u84 Z1030 84),(R u109 Z2362 109),Z3829,(R (R Z6794 u68 68) u88 88)⟩,⟨Z1395,(R u113 Z2603 113),Z5301,(R (R Z7665 u88 88) u104 104)⟩,⟨(R u93 Z1594 93),Z2978,(R (R Z5804 u60 60) u124 124),(R u93 Z1594 93)⟩⟩,⟨⟨Z531,Z2233,Z3498,(R Z6474 u88 88)⟩,⟨(R u70 Z1140 70),Z2435,Z3881,(R (R Z6861 u68 68) u104 104)⟩,⟨(R u84 (R u76 Z1456 76) 84),(R u113 Z2713 113),(R (R Z5529 u60 60) u124 124),Z7789⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),Z3051,(R Z5966 u68 68),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1838,Z3242,Z6212⟩,⟨(R u45 (R u29 Z628 29) 45),(R u76 Z2286 76),Z3591,Z6596⟩,⟨(R u93 Z1287 93),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R (R (R Z5169 u39 39) u60 60) u103 103) u124 124),(R Z7505 u88 88)⟩,⟨(R u29 Z1507 29),(R (R Z2836 u103 103) u120 120),(R (R Z5635 u60 60) u124 124),(R u29 Z1507 29)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z2052 u8 8) u39 39),(R u56 Z3284 56),(R Z6372 u104 104)⟩,⟨(R (R Z906 u17 17) u20 20),(R u45 Z2331 45),Z3756,Z6668⟩,⟨Z1355,(R u113 Z2557 113),(R (R Z5255 u60 60) u124 124),Z7553⟩,⟨(R u29 Z1564 29),(R u56 Z2858 56),(R (R Z5744 u60 60) u124 124),(R u29 Z1564 29)⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z2182 98),Z3355,Z6438⟩,⟨(R (R u84 (R Z1041 u68 68) 84) u88 88),(R u45 Z2383 45),Z3857,(R (R (R Z6821 u68 68) u88 88) u104 104)⟩,⟨Z1410,(R u113 Z2613 113),(R (R Z5311 u60 60) u124 124),(R Z7678 u88 88)⟩,⟨Z1624,(R Z2995 u124 124),(R (R (R (R Z5825 u39 39) u60 60) u103 103) u124 124),Z1624⟩⟩,⟨⟨(R u76 Z542 76),Z2238,Z3506,(R Z6485 u88 88)⟩,⟨Z1149,Z2467,Z3885,(R Z6879 u68 68)⟩,⟨(R u93 Z1486 93),Z2734,(R (R Z5556 u60 60) u124 124),(R Z7799 u104 104)⟩,⟨(R Z1789 u33 33),(R u109 (R u93 Z3147 93) 109),(R (R Z5984 u68 68) u88 88),(R Z1789 u33 33)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u98 Z1858 98),Z3261,(R Z6248 u88 88)⟩,⟨(R u109 (R u93 Z663 93) 109),(R u109 Z2314 109),Z3619,(R Z6612 u104 104)⟩,⟨Z1309,(R u49 Z2526 49),(R (R Z5184 u60 60) u124 124),(R Z7509 u88 88)⟩,⟨(R u93 Z1528 93),(R u56 Z2841 56),(R (R Z5669 u60 60) u124 124),(R u93 Z1528 93)⟩⟩,⟨⟨(R u72 (R u70 Z287 70) 72),(R u109 Z2122 109),(R (R Z3311 u120 120) u124 124),(R Z6404 u88 88)⟩,⟨(R (R Z959 u17 17) u20 20),(R u45 Z2335 45),Z3763,Z6684⟩,⟨Z1368,(R u49 Z2578 49),Z5279,Z7625⟩,⟨(R u29 Z1569 29),(R u56 Z2866 56),(R (R Z5751 u60 60) u124 124),(R u29 Z1569 29)⟩⟩,⟨⟨(R Z483 u12 12),Z2198,Z3427,Z6448⟩,⟨(R (R Z1091 u69 69) u81 81),(R u45 Z2395 45),Z3873,(R Z6849 u68 68)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R u113 Z2617 113),(R (R Z5451 u60 60) u124 124),(R Z7685 u88 88)⟩,⟨(R Z1654 u88 88),Z3015,(R (R (R (R Z5836 u39 39) u60 60) u103 103) u124 124),(R Z1654 u88 88)⟩⟩,⟨⟨(R u76 Z546 76),Z2253,Z3534,Z6500⟩,⟨(R u71 Z1190 71),(R (R Z2485 u80 80) u104 104),(R (R Z5070 u60 60) u124 124),Z7285⟩,⟨(R u93 Z1490 93),(R u56 Z2750 56),(R (R Z5574 u60 60) u124 124),(R Z7808 u104 104)⟩,⟨(R Z1815 u97 97),Z3181,(R (R Z6000 u68 68) u104 104),(R Z1815 u97 97)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1948 u6 6),Z3267,Z6280⟩,⟨(R Z750 u7 7),(R u109 Z2320 109),Z3651,Z6632⟩,⟨Z1322,(R u113 Z2549 113),Z5208,(R Z7531 u104 104)⟩,⟨(R u93 Z1533 93),(R u56 Z2847 56),Z5697,(R u93 Z1533 93)⟩⟩,⟨⟨(R u72 (R u71 Z331 71) 72),(R Z2157 u34 34),(R (R Z3315 u120 120) u124 124),(R Z6418 u104 104)⟩,⟨Z979,(R u109 Z2357 109),Z3800,Z6708⟩,⟨Z1382,(R u49 Z2589 49),Z5292,(R (R Z7660 u88 88) u104 104)⟩,⟨(R u93 Z1583 93),(R u113 Z2933 113),(R (R Z5787 u60 60) u124 124),(R u93 Z1583 93)⟩⟩,⟨⟨(R u76 Z497 76),Z2223,Z3460,(R (R Z6462 u88 88) u104 104)⟩,⟨(R Z1119 u6 6),(R u109 Z2412 109),Z3877,(R (R Z6856 u68 68) u104 104)⟩,⟨(R u84 (R u76 Z1447 76) 84),(R u84 Z2670 84),Z5498,(R Z7771 u104 104)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z3047 u124 124),(R (R Z5866 u60 60) u124 124),(R (R Z1658 u80 80) u88 88)⟩⟩,⟨⟨(R u76 Z594 76),Z2269,Z3566,Z6532⟩,⟨Z1203,(R u49 Z2492 49),(R (R Z5112 u60 60) u124 124),(R Z7334 u88 88)⟩,⟨(R u93 Z1495 93),Z2780,(R (R Z5595 u60 60) u124 124),Z7819⟩,⟨Z1824,Z3198,(R Z6014 u68 68),Z1824⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),Z1835,Z3211,(R Z6028 u68 68)⟩,⟨(R (R u76 (R Z613 u68 68) 76) u80 80),(R u76 Z2277 76),Z3585,Z6586⟩,⟨(R u29 Z1255 29),(R u113 Z2511 113),(R (R Z5162 u60 60) u124 124),(R Z7493 u104 104)⟩,⟨(R u29 Z1502 29),(R u56 Z2796 56),(R (R Z5626 u39 39) u103 103),Z7846⟩⟩,⟨⟨(R u65 Z130 65),(R u98 (R u70 Z1969 70) 98),(R u56 Z3278 56),Z6366⟩,⟨(R u16 Z793 16),(R u109 Z2326 109),Z3722,Z6656⟩,⟨Z1348,(R u113 (R u98 Z2554 98) 113),Z5241,(R Z7543 u104 104)⟩,⟨(R u29 Z1555 29),(R u56 Z2855 56),(R (R Z5731 u39 39) u103 103),(R u29 Z1555 29)⟩⟩,⟨⟨(R u1 Z408 1),(R u98 Z2176 98),Z3351,Z6430⟩,⟨(R (R u84 (R Z1036 u68 68) 84) u88 88),(R u109 Z2363 109),Z3830,(R (R Z6798 u68 68) u104 104)⟩,⟨Z1406,(R u113 Z2604 113),Z5302,(R Z7671 u88 88)⟩,⟨(R u93 Z1595 93),Z2991,Z5806,(R u93 Z1595 93)⟩⟩,⟨⟨(R Z536 u12 12),Z2235,Z3500,(R Z6476 u88 88)⟩,⟨(R u70 Z1141 70),Z2452,Z3882,(R Z6863 u68 68)⟩,⟨(R u29 Z1483 29),(R u113 Z2714 113),(R (R Z5534 u39 39) u103 103),Z7792⟩,⟨(R u98 (R (R Z1763 u66 66) u97 97) 98),(R u45 (R u29 Z3115 29) 45),(R Z5978 u68 68),(R u98 (R (R Z1763 u66 66) u97 97) 98)⟩⟩⟩,⟨⟨⟨Z88,(R u98 Z1846 98),Z3258,Z6228⟩,⟨(R u45 (R u29 Z634 29) 45),(R u45 Z2302 45),Z3596,Z6600⟩,⟨(R u93 Z1292 93),Z2522,(R (R Z5175 u60 60) u124 124),(R Z7506 u88 88)⟩,⟨(R u29 Z1508 29),(R (R Z2837 u103 103) u120 120),(R (R Z5640 u60 60) u124 124),(R u29 Z1508 29)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),(R u45 Z2084 45),Z3293,Z6374⟩,⟨(R (R Z907 u17 17) u20 20),(R u45 Z2332 45),Z3758,Z6672⟩,⟨Z1356,(R u113 (R u98 Z2558 98) 113),(R (R Z5265 u60 60) u124 124),Z7559⟩,⟨(R u29 Z1565 29),(R u56 Z2859 56),Z5745,(R u29 Z1565 29)⟩⟩,⟨⟨(R u65 Z447 65),Z2185,Z3357,Z6440⟩,⟨(R u29 Z1044 29),(R u45 Z2385 45),Z3861,(R (R Z6822 u68 68) u88 88)⟩,⟨Z1411,(R u113 Z2614 113),(R (R Z5428 u60 60) u124 124),(R Z7680 u88 88)⟩,⟨(R u16 Z1626 16),(R Z2996 u124 124),(R (R Z5827 u39 39) u103 103),(R u16 Z1626 16)⟩⟩,⟨⟨(R u76 Z543 76),Z2241,Z3527,(R Z6487 u88 88)⟩,⟨Z1155,(R Z2482 u104 104),Z3886,(R Z7203 u88 88)⟩,⟨(R u93 Z1487 93),(R u56 Z2738 56),(R (R Z5560 u39 39) u103 103),(R Z7801 u104 104)⟩,⟨(R (R Z1812 u97 97) u103 103),(R u109 (R u93 Z3150 93) 109),(R Z5994 u68 68),(R (R Z1812 u97 97) u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1869 u68 68) u104 104),Z3263,Z6252⟩,⟨(R Z696 u6 6),(R u109 Z2316 109),Z3620,(R Z6616 u104 104)⟩,⟨Z1311,(R u49 Z2527 49),(R (R Z5190 u60 60) u124 124),(R Z7510 u88 88)⟩,⟨(R u93 Z1529 93),(R u56 Z2843 56),(R (R Z5677 u60 60) u124 124),(R u93 Z1529 93)⟩⟩,⟨⟨(R u72 (R u70 Z288 70) 72),(R Z2133 u97 97),(R (R Z3312 u120 120) u124 124),Z6408⟩,⟨(R (R Z960 u17 17) u20 20),(R u45 Z2337 45),Z3767,Z6696⟩,⟨Z1369,(R u49 Z2579 49),(R (R Z5282 u60 60) u124 124),(R (R Z7652 u88 88) u104 104)⟩,⟨(R u93 Z1580 93),Z2893,(R (R (R (R Z5765 u39 39) u60 60) u103 103) u124 124),(R u93 Z1580 93)⟩⟩,⟨⟨(R u76 Z486 76),Z2199,Z3452,(R Z6452 u88 88)⟩,⟨Z1095,(R u45 Z2398 45),Z3874,(R Z6850 u68 68)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),Z2628,(R (R Z5478 u60 60) u124 124),Z7725⟩,⟨(R Z1655 u80 80),Z3018,(R (R Z5851 u60 60) u124 124),(R Z1655 u80 80)⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z2266 u12 12) u60 60),Z3540,Z6512⟩,⟨(R u71 Z1193 71),(R (R Z2486 u80 80) u104 104),Z5071,(R Z7308 u88 88)⟩,⟨(R u93 Z1491 93),Z2754,Z5576,(R Z7810 u104 104)⟩,⟨(R (R Z1817 u97 97) u103 103),Z3182,(R Z6002 u68 68),(R (R Z1817 u97 97) u103 103)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u98 Z1956 98),Z3268,Z6288⟩,⟨(R Z773 u80 80),(R u109 Z2321 109),Z3677,Z6634⟩,⟨Z1323,(R u113 Z2550 113),Z5211,(R Z7539 u104 104)⟩,⟨(R u93 Z1535 93),(R u56 Z2849 56),(R (R Z5705 u60 60) u124 124),(R u93 Z1535 93)⟩⟩,⟨⟨(R u72 (R u71 Z332 71) 72),(R Z2158 u34 34),Z3331,(R Z6420 u104 104)⟩,⟨(R Z988 u81 81),(R u109 Z2358 109),Z3823,Z6712⟩,⟨Z1383,(R u49 Z2590 49),(R (R Z5295 u60 60) u124 124),(R (R Z7661 u88 88) u104 104)⟩,⟨(R u93 Z1590 93),(R u113 Z2934 113),(R (R (R (R Z5793 u39 39) u60 60) u103 103) u124 124),(R u93 Z1590 93)⟩⟩,⟨⟨(R u76 Z498 76),Z2224,Z3471,(R (R Z6464 u88 88) u104 104)⟩,⟨(R Z1120 u6 6),(R u109 Z2420 109),Z3878,(R (R Z6857 u68 68) u104 104)⟩,⟨(R u84 Z1450 84),(R (R Z2675 u120 120) u124 124),(R (R Z5507 u60 60) u124 124),(R Z7772 u104 104)⟩,⟨(R u98 Z1749 98),(R Z3048 u124 124),(R (R Z5867 u60 60) u124 124),(R u98 Z1749 98)⟩⟩,⟨⟨(R u76 Z595 76),Z2270,Z3574,(R Z6570 u104 104)⟩,⟨(R u56 Z1205 56),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z5124 u60 60) u124 124),(R Z7336 u88 88)⟩,⟨(R u93 Z1497 93),(R Z2781 u120 120),(R (R Z5605 u60 60) u124 124),Z7825⟩,⟨Z1825,Z3205,(R Z6016 u68 68),Z1825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z1836,Z3234,Z6178⟩,⟨(R (R u76 (R Z616 u68 68) 76) u80 80),(R u76 Z2281 76),Z3586,Z6588⟩,⟨(R u93 Z1281 93),(R u113 Z2512 113),(R (R Z5165 u39 39) u103 103),(R Z7503 u88 88)⟩,⟨(R u29 Z1504 29),(R (R Z2834 u103 103) u120 120),(R (R (R (R Z5629 u39 39) u60 60) u103 103) u124 124),Z7851⟩⟩,⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R u56 Z2044 56),(R u56 Z3279 56),Z6368⟩,⟨(R u16 (R (R Z802 u8 8) u12 12) 16),(R u109 Z2328 109),Z3729,Z6660⟩,⟨Z1349,(R u113 Z2555 113),(R (R Z5244 u60 60) u124 124),(R Z7544 u104 104)⟩,⟨(R u29 Z1556 29),(R u56 Z2856 56),(R (R Z5740 u60 60) u124 124),(R u29 Z1556 29)⟩⟩,⟨⟨(R u65 Z434 65),(R u98 Z2177 98),Z3352,Z6434⟩,⟨(R (R u84 (R Z1038 u68 68) 84) u88 88),(R u109 Z2364 109),Z3832,(R Z6809 u68 68)⟩,⟨Z1407,(R u113 Z2605 113),(R (R Z5304 u60 60) u124 124),(R Z7673 u88 88)⟩,⟨Z1606,(R Z2993 u124 124),(R (R Z5814 u60 60) u124 124),Z1606⟩⟩,⟨⟨(R u76 Z539 76),Z2236,Z3503,(R Z6480 u88 88)⟩,⟨(R Z1143 u88 88),(R u16 Z2453 16),Z3883,(R Z6865 u68 68)⟩,⟨(R u93 Z1484 93),(R u113 Z2719 113),(R (R Z5539 u60 60) u124 124),(R Z7797 u104 104)⟩,⟨Z1765,(R u45 (R u29 Z3121 29) 45),(R Z5980 u68 68),Z1765⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u98 Z1847 98),Z3259,Z6232⟩,⟨(R u109 (R u93 Z654 93) 109),(R u45 Z2303 45),Z3613,(R Z6608 u104 104)⟩,⟨(R Z1304 u81 81),(R u49 Z2523 49),(R (R Z5180 u60 60) u124 124),(R Z7507 u88 88)⟩,⟨(R u29 Z1509 29),(R (R Z2838 u103 103) u120 120),(R (R Z5651 u60 60) u124 124),(R u29 Z1509 29)⟩⟩,⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),(R u109 Z2110 109),Z3294,Z6378⟩,⟨(R u84 Z920 84),(R u45 Z2333 45),Z3759,Z6680⟩,⟨Z1360,Z2575,(R (R Z5274 u60 60) u124 124),Z7562⟩,⟨(R u29 Z1566 29),(R u56 Z2861 56),Z5746,(R u29 Z1566 29)⟩⟩,⟨⟨Z455,Z2189,Z3359,Z6444⟩,⟨(R u93 Z1070 93),(R u45 Z2386 45),Z3866,(R (R Z6827 u68 68) u88 88)⟩,⟨Z1413,(R u113 Z2615 113),(R (R Z5435 u39 39) u103 103),(R Z7683 u88 88)⟩,⟨Z1628,(R Z2998 u124 124),(R (R (R (R Z5829 u39 39) u60 60) u103 103) u124 124),Z1628⟩⟩,⟨⟨(R u76 Z544 76),Z2242,Z3531,(R Z6488 u88 88)⟩,⟨Z1170,(R (R Z2483 u80 80) u104 104),Z5066,(R Z7207 u104 104)⟩,⟨(R u93 Z1488 93),(R u56 Z2748 56),(R (R (R (R Z5563 u39 39) u60 60) u103 103) u124 124),(R Z7803 u104 104)⟩,⟨(R (R Z1813 u97 97) u103 103),(R u109 (R u93 Z3151 93) 109),(R Z5996 u68 68),(R (R Z1813 u97 97) u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z1920 u69 69) u97 97) u103 103),Z3264,Z6272⟩,⟨(R Z720 u80 80),(R u109 Z2317 109),Z3642,(R Z6620 u104 104)⟩,⟨Z1315,(R u49 Z2529 49),(R (R Z5191 u60 60) u124 124),(R Z7511 u88 88)⟩,⟨(R u93 Z1530 93),(R u56 Z2844 56),(R (R (R (R Z5684 u39 39) u60 60) u103 103) u124 124),(R u93 Z1530 93)⟩⟩,⟨⟨(R u72 (R u70 Z289 70) 72),Z2136,(R Z3313 u124 124),Z6414⟩,⟨(R u84 Z967 84),(R u45 Z2339 45),Z3793,Z6700⟩,⟨Z1370,(R u49 Z2587 49),Z5283,(R Z7653 u88 88)⟩,⟨(R u93 Z1581 93),(R u113 Z2921 113),(R (R Z5776 u60 60) u124 124),(R u93 Z1581 93)⟩⟩,⟨⟨(R u76 Z488 76),Z2209,Z3456,(R Z6458 u88 88)⟩,⟨Z1108,(R u109 Z2409 109),Z3875,(R Z6851 u68 68)⟩,⟨(R u76 Z1442 76),(R (R Z2652 u20 20) u60 60),(R (R (R (R Z5485 u39 39) u60 60) u103 103) u124 124),(R Z7769 u104 104)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z3023 u60 60),(R (R Z5854 u60 60) u124 124),(R (R Z1656 u80 80) u88 88)⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z2267 u12 12) u60 60),Z3547,Z6520⟩,⟨(R u71 Z1194 71),(R (R Z2487 u80 80) u104 104),(R (R Z5094 u39 39) u103 103),(R Z7312 u104 104)⟩,⟨(R u93 Z1492 93),Z2769,(R (R Z5578 u60 60) u124 124),(R Z7813 u104 104)⟩,⟨Z1818,Z3183,(R Z6008 u68 68),Z1818⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u98 (R u70 Z1957 70) 98),(R u56 Z3272 56),Z6350⟩,⟨(R u16 Z780 16),(R u109 Z2323 109),Z3691,Z6648⟩,⟨Z1327,(R u113 (R u98 Z2551 98) 113),(R (R Z5219 u60 60) u124 124),(R Z7540 u104 104)⟩,⟨(R u93 Z1536 93),(R u56 Z2850 56),(R (R Z5706 u60 60) u124 124),(R u93 Z1536 93)⟩⟩,⟨⟨(R u72 (R u71 Z334 71) 72),Z2159,Z3335,Z6424⟩,⟨(R u84 Z1019 84),(R u109 Z2359 109),Z3826,(R Z6766 u68 68)⟩,⟨Z1390,(R u49 Z2591 49),Z5296,(R (R Z7662 u88 88) u104 104)⟩,⟨(R u93 Z1591 93),Z2942,(R (R Z5799 u60 60) u124 124),(R u93 Z1591 93)⟩⟩,⟨⟨(R u76 Z501 76),Z2225,Z3489,(R Z6468 u88 88)⟩,⟨(R u70 Z1127 70),(R u109 Z2421 109),Z3879,(R (R Z6858 u68 68) u104 104)⟩,⟨(R u76 Z1451 76),(R u49 Z2682 49),(R (R Z5518 u60 60) u124 124),Z7776⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),(R Z3049 u124 124),Z5868,(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩⟩,⟨⟨(R u76 Z601 76),(R u76 Z2272 76),Z3575,(R Z6572 u104 104)⟩,⟨(R u56 Z1210 56),(R u113 Z2506 113),Z5125,(R Z7341 u88 88)⟩,⟨(R u93 Z1498 93),(R Z2782 u120 120),(R (R Z5614 u60 60) u124 124),Z7833⟩,⟨Z1826,Z3207,(R Z6022 u68 68),Z1826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z1837,Z3235,Z6184⟩,⟨(R (R u76 (R Z617 u68 68) 76) u80 80),(R u76 Z2283 76),Z3589,Z6592⟩,⟨(R u93 Z1286 93),(R u113 Z2515 113),(R (R Z5166 u39 39) u103 103),(R (R Z7504 u88 88) u104 104)⟩,⟨(R u29 Z1505 29),(R Z2835 u120 120),(R (R Z5630 u39 39) u103 103),(R u29 Z1505 29)⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),(R u56 Z2047 56),Z3280,(R Z6370 u104 104)⟩,⟨Z883,(R u45 Z2330 45),Z3732,Z6662⟩,⟨Z1354,(R u113 (R u98 Z2556 98) 113),Z5245,(R Z7545 u104 104)⟩,⟨(R u29 Z1557 29),(R u56 Z2857 56),Z5742,(R u29 Z1557 29)⟩⟩,⟨⟨(R u65 Z440 65),Z2178,Z3353,Z6436⟩,⟨(R (R u84 (R Z1040 u68 68) 84) u88 88),(R u109 Z2365 109),Z3854,(R (R Z6820 u68 68) u88 88)⟩,⟨Z1408,(R u113 Z2612 113),(R (R Z5310 u60 60) u124 124),(R Z7674 u88 88)⟩,⟨(R u16 Z1623 16),(R Z2994 u124 124),(R (R Z5815 u60 60) u124 124),(R u16 Z1623 16)⟩⟩,⟨⟨(R u76 Z541 76),Z2237,Z3505,(R Z6484 u88 88)⟩,⟨Z1148,Z2456,Z3884,(R Z6876 u68 68)⟩,⟨(R u93 Z1485 93),(R u113 Z2720 113),Z5541,(R Z7798 u104 104)⟩,⟨(R (R Z1788 u33 33) u39 39),(R u109 (R u93 Z3141 93) 109),(R (R Z5982 u68 68) u88 88),(R (R Z1788 u33 33) u39 39)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1852,Z3260,Z6244⟩,⟨(R u109 (R u93 Z660 93) 109),(R u109 Z2313 109),Z3615,(R Z6610 u104 104)⟩,⟨Z1307,(R u49 Z2524 49),Z5182,(R Z7508 u88 88)⟩,⟨(R u93 Z1527 93),(R Z2839 u103 103),(R (R Z5660 u60 60) u124 124),(R u93 Z1527 93)⟩⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),(R u109 Z2116 109),Z3306,Z6400⟩,⟨(R (R Z934 u66 66) u81 81),(R u45 Z2334 45),Z3762,Z6682⟩,⟨Z1362,(R u49 Z2577 49),Z5278,(R Z7576 u88 88)⟩,⟨(R u29 Z1568 29),(R u56 Z2864 56),(R (R Z5750 u60 60) u124 124),(R u29 Z1568 29)⟩⟩,⟨⟨Z478,Z2197,Z3417,Z6446⟩,⟨(R u93 Z1077 93),(R u45 Z2394 45),Z3868,(R (R Z6848 u68 68) u104 104)⟩,⟨Z1414,(R u113 Z2616 113),(R (R Z5440 u60 60) u124 124),(R Z7684 u88 88)⟩,⟨(R (R Z1653 u80 80) u88 88),Z2999,(R (R (R (R Z5835 u39 39) u60 60) u103 103) u124 124),(R (R Z1653 u80 80) u88 88)⟩⟩,⟨⟨(R u76 Z545 76),Z2243,Z3533,(R Z6492 u88 88)⟩,⟨(R Z1172 u7 7),(R Z2484 u80 80),Z5067,(R Z7270 u104 104)⟩,⟨(R u93 Z1489 93),(R u56 Z2749 56),(R (R Z5569 u60 60) u124 124),(R Z7804 u104 104)⟩,⟨(R (R Z1814 u97 97) u103 103),Z3180,(R (R Z5998 u68 68) u104 104),(R (R Z1814 u97 97) u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1924,(R u56 Z3266 56),Z6274⟩,⟨Z724,(R u109 Z2318 109),Z3649,(R Z6628 u104 104)⟩,⟨Z1321,(R u49 Z2531 49),Z5192,(R Z7514 u104 104)⟩,⟨(R u93 Z1532 93),(R u56 Z2846 56),(R (R Z5695 u60 60) u124 124),(R u93 Z1532 93)⟩⟩,⟨⟨(R u70 (R (R Z298 u66 66) u69 69) 70),Z2152,(R Z3314 u120 120),Z6416⟩,⟨(R u84 Z970 84),(R u109 Z2356 109),Z3799,Z6704⟩,⟨Z1380,(R u49 Z2588 49),(R (R (R (R Z5289 u39 39) u60 60) u103 103) u124 124),(R Z7658 u88 88)⟩,⟨(R u93 Z1582 93),(R u113 Z2927 113),(R (R Z5786 u60 60) u124 124),(R u93 Z1582 93)⟩⟩,⟨⟨(R u76 Z489 76),Z2212,Z3458,(R Z6460 u88 88)⟩,⟨Z1117,(R u109 Z2411 109),Z3876,(R Z6852 u68 68)⟩,⟨(R u76 Z1445 76),(R u84 Z2664 84),(R (R Z5496 u60 60) u124 124),(R Z7770 u104 104)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z3046 u124 124),(R (R Z5861 u60 60) u124 124),(R (R Z1657 u80 80) u88 88)⟩⟩,⟨⟨Z564,(R (R Z2268 u12 12) u60 60),Z3550,Z6528⟩,⟨(R Z1196 u88 88),(R u49 Z2490 49),(R (R Z5099 u60 60) u124 124),Z7323⟩,⟨(R u93 Z1494 93),Z2778,(R (R Z5585 u60 60) u124 124),(R Z7815 u104 104)⟩,⟨Z1823,Z3195,(R Z6010 u68 68),Z1823⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z1967 98),(R u56 Z3273 56),(R Z6354 u88 88)⟩,⟨(R u16 Z781 16),(R u109 Z2324 109),Z3708,Z6652⟩,⟨Z1330,(R u113 Z2552 113),(R (R Z5232 u60 60) u124 124),(R Z7541 u104 104)⟩,⟨Z1552,(R u56 Z2852 56),(R (R Z5714 u60 60) u124 124),Z1552⟩⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),(R u98 Z2164 98),Z3337,Z6426⟩,⟨(R u84 Z1024 84),(R u109 Z2361 109),Z3827,(R Z6770 u68 68)⟩,⟨Z1393,(R u113 Z2602 113),(R (R Z5300 u60 60) u124 124),(R (R Z7663 u88 88) u104 104)⟩,⟨(R u93 Z1592 93),Z2965,Z5800,(R u93 Z1592 93)⟩⟩,⟨⟨Z512,Z2230,Z3493,(R Z6472 u88 88)⟩,⟨(R u70 Z1131 70),(R u109 Z2424 109),Z3880,(R (R Z6859 u68 68) u104 104)⟩,⟨(R u84 (R u76 Z1453 76) 84),(R u113 Z2708 113),Z5526,Z7778⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),(R Z3050 u124 124),(R (R Z5872 u60 60) u124 124),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩⟩,⟨⟨(R u76 Z607 76),Z2273,Z3581,Z6580⟩,⟨(R u56 Z1216 56),(R u113 Z2507 113),(R (R Z5135 u60 60) u124 124),Z7390⟩,⟨(R u93 Z1499 93),(R Z2783 u120 120),(R (R Z5617 u39 39) u103 103),Z7835⟩,⟨Z1827,Z3208,(R Z6024 u68 68),Z1827⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12327 ok12327)
