import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s34287 : Store4 := (node (node (node (node (node (node (lf 1161938600137375748) (lf 3408159) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 3825508361) (lf 95667712540696) (lf 3825508361) (lf 3825508361)) (node (lf 106115624304824) (lf 7822320312737077985344) (lf 106115624304824) (lf 106115624304824)) (node (lf 1843297) (lf 7674728322658879438870) (lf 1843297) (lf 1843297))) (node (node (lf 13624270987) (lf 3318163) (lf 13624270987) (lf 13624270987)) (node (lf 97318524477583) (lf 8855247889082935050268) (lf 97318524477583) (lf 97318524477583)) (node (lf 119310502125705) (lf 7674512142180183867400) (lf 119310502125705) (lf 119310502125705)) (node (lf 7584161865) (lf 130856380121176) (lf 7584161865) (lf 7584161865))) (node (node (lf 117108525670533) (lf 116558433779736) (lf 117108525670533) (lf 117108525670533)) (node (lf 134702322573461) (lf 7822284265248361283614) (lf 134702322573461) (lf 134702322573461)) (node (lf 131956429430984) (lf 7969822176946659196936) (lf 131956429430984) (lf 131956429430984)) (node (lf 62129722695761) (lf 108862791794726) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 972878684850667656) (lf 123157516910646) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953526425) (lf 100067235512366) (lf 12953526425) (lf 12953526425)) (node (lf 1777753) (lf 7969669061156398088212) (lf 1777753) (lf 1777753)) (node (lf 140204310323415) (lf 129754720993336) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 9463472261) (lf 3277107) (lf 9463472261) (lf 9463472261)) (node (lf 15771984011) (lf 7822284261949826400280) (lf 15771984011) (lf 15771984011)) (node (lf 117111478853765) (lf 8855392024062220468288) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892581) (lf 129753378816036) (lf 1892581) (lf 1892581))) (node (node (lf 918828891447050372) (lf 3211625) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3288719405) (lf 7896107269240841109532) (lf 3288719405) (lf 3288719405)) (node (lf 7181279307) (lf 9002686722688942260232) (lf 7181279307) (lf 7181279307)) (node (lf 1071986469458493610) (lf 9002758795676143108132) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 47830836371463) (lf 94568603549726) (lf 47830836371463) (lf 47830836371463)) (node (lf 1499191) (lf 139648580960286) (lf 1499191) (lf 1499191)) (node (lf 12544308436063486623764) (lf 9076689871766028861448) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 132506789224625) (lf 7674674293757002055728) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1288081174635470870) (lf 139651399532616) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 4362575925) (lf 7379517383576880857140) (lf 4362575925) (lf 4362575925)) (node (lf 119311441764553) (lf 7674638249566820237332) (lf 119311441764553) (lf 119311441764553)) (node (lf 135256306548920) (lf 130855037943876) (lf 135256306548920) (lf 135256306548920)))) (node (node (node (lf 2617434119) (lf 3408193) (lf 2617434119) (lf 2617434119)) (node (lf 97318390292621) (lf 116558433779736) (lf 97318390292621) (lf 97318390292621)) (node (lf 126458200129735) (lf 9371900862525073948744) (lf 126458200129735) (lf 126458200129735)) (node (lf 16443580645) (lf 118759067680816) (lf 16443580645) (lf 16443580645))) (node (node (lf 3422724115) (lf 3482023) (lf 3422724115) (lf 3422724115)) (node (lf 1080969475564880044) (lf 6420241643651337650206) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 114912724082885) (lf 6493992579054663139336) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507057627309) (lf 9002902910864219226148) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 118208171532423) (lf 109962706092076) (lf 118208171532423) (lf 118208171532423)) (node (lf 135802102669463) (lf 100067101294636) (lf 135802102669463) (lf 135802102669463)) (node (lf 9003002017000365523092) (lf 130851011411976) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1108019665060905138) (lf 108863462883376) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 125905692565637) (lf 139654083887216) (lf 125905692565637) (lf 125905692565637)) (node (lf 864795044384964764) (lf 139650057355316) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 123709622395033) (lf 118757188632596) (lf 123709622395033) (lf 123709622395033)) (node (lf 140204243271870) (lf 9076843033735778336848) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 9740205143286557491204) (lf 3293515) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8707709976289488437388) (lf 7822131141761518780444) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48933703852101) (lf 139652204838996) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449927719) (lf 127556503011396) (lf 7449927719) (lf 7449927719))) (node (node (lf 46731190509573) (lf 3359103) (lf 46731190509573) (lf 46731190509573)) (node (lf 64324987412517) (lf 8855220868584682405918) (lf 64324987412517) (lf 64324987412517)) (node (lf 8707854109071898083468) (lf 8707610875103090622472) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192058031) (lf 134151425392676) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 31337759285257) (lf 123156980039726) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953558553) (lf 8855355984270085161004) (lf 35737953558553) (lf 35737953558553)) (node (lf 122610110881943) (lf 101164465455116) (lf 122610110881943) (lf 122610110881943)) (node (lf 69826975260727) (lf 107764488110136) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 126455515504774) (lf 7379409281792660979736) (lf 126455515504774) (lf 126455515504774)) (node (lf 12819292335) (lf 9371846809433940754486) (lf 12819292335) (lf 12819292335)) (node (lf 14832804045) (lf 7969732112650693017622) (lf 14832804045) (lf 14832804045)) (node (lf 3547567) (lf 130857453863016) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3309861) (lf 1138823) (lf 1138823)) (node (lf 7046897713) (lf 9371756720948718764056) (lf 7046897713) (lf 7046897713)) (node (lf 1613893) (lf 112163071557696) (lf 1613893) (lf 1613893)) (node (lf 193520556818512) (lf 8560181045397803286550) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 24740957888517) (lf 3473761) (lf 24740957888517) (lf 24740957888517)) (node (lf 96218744414351) (lf 100066027552796) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912455598217) (lf 9076464691784659927048) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257865) (lf 1900648) (lf 15638257865) (lf 15638257865))) (node (node (lf 7822122132367603810436) (lf 86871887822876) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 134702591025317) (lf 109961766567966) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309199059) (lf 101164197019656) (lf 16309199059) (lf 16309199059)) (node (lf 13577312605488510795824) (lf 8707836071577133973542) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 156134677913620) (lf 112163071557696) (lf 156134677913620) (lf 156134677913620)) (node (lf 516147) (lf 7527136368864564609070) (lf 516147) (lf 516147)) (node (lf 53332287348809) (lf 96766955749396) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577896681) (lf 7969885260326791331908) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 10000375941) (lf 3359031) (lf 10000375941) (lf 10000375941)) (node (lf 59926672416811) (lf 9371810764144247308312) (lf 59926672416811) (lf 59926672416811)) (node (lf 954875284611965060) (lf 9371909865326282195008) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1990887) (lf 101166210285606) (lf 1990887) (lf 1990887))) (node (node (lf 25840603750411) (lf 3195245) (lf 25840603750411) (lf 25840603750411)) (node (lf 7583703087) (lf 8855355975473992138780) (lf 7583703087) (lf 7583703087)) (node (lf 13758980235) (lf 91268592222216) (lf 13758980235) (lf 13758980235)) (node (lf 7584194661) (lf 8560081973902582349860) (lf 7584194661) (lf 7584194661))) (node (node (lf 100615582834835) (lf 105563719991326) (lf 100615582834835) (lf 100615582834835)) (node (lf 65424767508519) (lf 8855401012569777553438) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704470319301) (lf 8707800026287440527368) (lf 134704470319301) (lf 134704470319301)) (node (lf 1085498367919390896) (lf 8781478938181588418608) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 122606218043535) (lf 131955086458956) (lf 122606218043535) (lf 122606218043535)) (node (lf 4094074925) (lf 9371765743541136310324) (lf 4094074925) (lf 4094074925)) (node (lf 15101272279) (lf 7674674278363839266836) (lf 15101272279) (lf 15101272279)) (node (lf 25502318700) (lf 9076734941847163109446) (lf 25502318700) (lf 25502318700)))) (node (node (node (lf 10134560903) (lf 3547567) (lf 10134560903) (lf 10134560903)) (node (lf 97318390243469) (lf 8855392002071987912728) (lf 97318390243469) (lf 97318390243469)) (node (lf 126458200121478) (lf 9372026963314640552008) (lf 126458200121478) (lf 126458200121478)) (node (lf 15906676933) (lf 1441840) (lf 15906676933) (lf 15906676933))) (node (node (lf 14161191059) (lf 3211639) (lf 14161191059) (lf 14161191059)) (node (lf 3691421747) (lf 7379472335485979164702) (lf 3691421747) (lf 3691421747)) (node (lf 112713566560397) (lf 8560027915313891016712) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080994218401956012) (lf 8707836070477622345764) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 7895918115861830975622) (lf 117659287601196) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135801968320663) (lf 9371765739143089799212) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106587159) (lf 91268860657676) (lf 48934106587159) (lf 48934106587159)) (node (lf 7852564533) (lf 8560262124484747264048) (lf 7852564533) (lf 7852564533))) (node (node (lf 125355869642884) (lf 6715317487938654404632) (lf 125355869642884) (lf 125355869642884)) (node (lf 4362592287) (lf 7379562420672666271798) (lf 4362592287) (lf 4362592287)) (node (lf 778323) (lf 90170020102166) (lf 778323) (lf 778323)) (node (lf 3162371) (lf 134154378182736) (lf 3162371) (lf 3162371)))) (node (node (node (lf 900803497552822404) (lf 3424597) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 61026184060971) (lf 6715389547731715719196) (lf 61026184060971) (lf 61026184060971)) (node (lf 48933166948361) (lf 9372026971011221946454) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040927463) (lf 114362497499206) (lf 16040927463) (lf 16040927463))) (node (node (lf 99516071190675) (lf 3506559) (lf 99516071190675) (lf 99516071190675)) (node (lf 64325255864341) (lf 7527082316872943042590) (lf 64325255864341) (lf 64325255864341)) (node (lf 62128917192781) (lf 6789194527430081380360) (lf 62128917192781) (lf 62128917192781)) (node (lf 1144046262788374758) (lf 8560081975002093977638) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10330573028832560988180) (lf 105565196386356) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 3825639449) (lf 131952938975276) (lf 3825639449) (lf 3825639449)) (node (lf 135804116164807) (lf 8707908114877520871436) (lf 135804116164807) (lf 135804116164807)) (node (lf 13798700558169410289718) (lf 108863999754296) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 3825524773) (lf 7895918115857467949080) (lf 3825524773) (lf 3825524773)) (node (lf 17114325167) (lf 9371864823832450269238) (lf 17114325167) (lf 17114325167)) (node (lf 6510338135) (lf 6789149499130388987926) (lf 6510338135) (lf 6510338135)) (lf 3326223)))) (node (node (node (node (lf 1089541) (lf 3326247) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 100065759117336) (lf 1400875) (lf 1400875)) (node (lf 11953940565911115726917) (lf 9371864829330008408128) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 1013431976714764496) (lf 9076843001849941131286) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 112710479093899) (lf 3162467) (lf 112710479093899) (lf 112710479093899)) (node (lf 131404458745999) (lf 7527136358968959959068) (lf 131404458745999) (lf 131404458745999)) (node (lf 119311039013001) (lf 6124994647185017716744) (lf 119311039013001) (lf 119311039013001)) (node (lf 16175145161) (lf 1998964) (lf 16175145161) (lf 16175145161))) (node (node (lf 7822230220957885309060) (lf 100066027552796) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 134702859460757) (lf 9371846796239801221150) (lf 134702859460757) (lf 134702859460757)) (node (lf 1089988771796639890) (lf 8560172030501967134728) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 132507192107217) (lf 9076843010646034153510) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 103364630315148) (lf 131954281152576) (lf 103364630315148) (lf 103364630315148)) (node (lf 1564861) (lf 9371864819434403758126) (lf 1564861) (lf 1564861)) (node (lf 53332287332377) (lf 114359142055956) (lf 53332287332377) (lf 53332287332377)) (node (lf 16577798329) (lf 8560226106682844512324) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 13221666949) (lf 3359035) (lf 13221666949) (lf 13221666949)) (node (lf 59926672416781) (lf 7896107267041817853976) (lf 59926672416781) (lf 59926672416781)) (node (lf 1630279) (lf 8855355999663247949896) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 127554489745446) (lf 7315726437) (lf 7315726437))) (node (node (lf 96217938911367) (lf 3342701) (lf 96217938911367) (lf 96217938911367)) (node (lf 62126769446957) (lf 131951865233436) (lf 62126769446957) (lf 62126769446957)) (node (lf 44535388921925) (lf 108860778528776) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315693613) (lf 8707691955289546227748) (lf 7315693613) (lf 7315693613))) (node (node (lf 118208171548823) (lf 116558836432926) (lf 118208171548823) (lf 118208171548823)) (node (lf 93694038668630720082395158) (lf 7527055302971760164908) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311307415701) (lf 8707836055084459556872) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986913395) (lf 7674728336952530599984) (lf 7986913395) (lf 7986913395))) (node (node (lf 122058542669966) (lf 1835104) (lf 122058542669966) (lf 122058542669966)) (node (lf 499757) (lf 7896107282434980642868) (lf 499757) (lf 499757)) (node (lf 14564384921) (lf 7674737328758622568468) (lf 14564384921) (lf 14564384921)) (node (lf 208914994790460) (lf 9076843028238220197958) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 11208351879) (lf 3293509) (lf 11208351879) (lf 11208351879)) (node (lf 103915460010125) (lf 9372026936926361485336) (lf 103915460010125) (lf 103915460010125)) (node (lf 57729259987013) (lf 139651667968076) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369543845) (lf 118759604551736) (lf 15369543845) (lf 15369543845))) (node (node (lf 945853788350218387) (lf 3219847) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 16308936883) (lf 7895981169550786134046) (lf 16308936883) (lf 16308936883)) (node (lf 130306960629957) (lf 90169080578056) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826572574767) (lf 8707908128071660404772) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7896026205551422750854) (lf 98967723868206) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076626847213796245654) (lf 7896071249239915102252) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426781003847) (lf 1146892) (lf 65426781003847) (lf 65426781003847)) (node (lf 16443662517) (lf 118759067680816) (lf 16443662517) (lf 16443662517))) (node (node (lf 6912598055) (lf 85772107743256) (lf 6912598055) (lf 6912598055)) (node (lf 8523341879) (lf 7896071254737473241142) (lf 8523341879) (lf 8523341879)) (node (lf 1810635) (lf 114359276273686) (lf 1810635) (lf 1810635)) (node (lf 3227907) (lf 127557845188696) (lf 3227907) (lf 3227907)))) (node (node (node (lf 109961364447364) (lf 3490135) (lf 109961364447364) (lf 109961364447364)) (node (lf 61026049810447) (lf 94568469331996) (lf 61026049810447) (lf 61026049810447)) (node (lf 57729796874249) (lf 8559919828922833928200) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577847527) (lf 1622086) (lf 16577847527) (lf 16577847527))) (node (node (lf 117110136283283) (lf 94568200896536) (lf 117110136283283) (lf 117110136283283)) (node (lf 93091568025198314593337364) (lf 100066161770526) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1513271053890756684) (lf 7969786148149640167432) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 1144045712696983726) (lf 7231952430489609371686) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 119307280507017) (lf 116560312827956) (lf 119307280507017) (lf 119307280507017)) (node (lf 101717107974297) (lf 9371900847131911159852) (lf 101717107974297) (lf 101717107974297)) (node (lf 122609976533143) (lf 1163278) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114783975) (lf 114361557975096) (lf 17114783975) (lf 17114783975))) (node (node (lf 3288653833) (lf 7084324427007554584600) (lf 3288653833) (lf 3288653833)) (node (lf 11806208975238779568176) (lf 139650191573046) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6376054815) (lf 7969786155846221561878) (lf 6376054815) (lf 6376054815)) (lf 3424537)))) (node (node (node (node (lf 4630618117) (lf 3457325) (lf 4630618117) (lf 4630618117)) (node (lf 11611234443) (lf 9371765728147973521432) (lf 11611234443) (lf 11611234443)) (node (lf 117111747322053) (lf 131954281152576) (lf 117111747322053) (lf 117111747322053)) (node (lf 123709958062288) (lf 108862657576996) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 112711552835717) (lf 3309923) (lf 112711552835717) (lf 112711552835717)) (node (lf 8781505959783715651726) (lf 8855301932278463594524) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8560226109437932765320) (lf 7674521149379438624776) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449960523) (lf 7305658340891777351716) (lf 7449960523) (lf 7449960523))) (node (node (lf 47830836387863) (lf 1277980) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002857885867424759956) (lf 9371864810638310735902) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48933972254741) (lf 7674737322161552801800) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507191877809) (lf 134151559610406) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 990895282651824268) (lf 116561655005256) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1564843) (lf 131953073193006) (lf 1564843) (lf 1564843)) (node (lf 12691760790363645214744) (lf 7305649324896429572116) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16443449529) (lf 127556503011396) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 4764803079) (lf 3506491) (lf 4764803079) (lf 4764803079)) (node (lf 90673421184014633310388236) (lf 7822338305145354944536) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1468229559387742214) (lf 139651399532616) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 7852564549) (lf 101166881374256) (lf 7852564549) (lf 7852564549))) (node (node (lf 95668115988618) (lf 3309935) (lf 95668115988618) (lf 95668115988618)) (node (lf 132504104607919) (lf 9371900838335818137628) (lf 132504104607919) (lf 132504104607919)) (node (lf 59928551710733) (lf 130851011411976) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507057873069) (lf 9002893903664964468772) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 100615985488019) (lf 95669054717996) (lf 100615985488019) (lf 100615985488019)) (node (lf 93696104730989123407757334) (lf 7822230229749414133804) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002018649834406084) (lf 9003056017858387312648) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443662515) (lf 7674737344151785357360) (lf 16443662515) (lf 16443662515))) (node (node (lf 3557072901) (lf 131955623329876) (lf 3557072901) (lf 3557072901)) (node (lf 12953559197) (lf 8855355988668131672116) (lf 12953559197) (lf 12953559197)) (node (lf 14564368585) (lf 7969930269934786052116) (lf 14564368585) (lf 14564368585)) (node (lf 1720444884563509310) (lf 8560262142076933308496) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 13356032135) (lf 3342663) (lf 13356032135) (lf 13356032135)) (node (lf 8707709976289488486564) (lf 7084261378811794538524) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535120453641) (lf 8855401037858544992332) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274567) (lf 1507384) (lf 7047274567) (lf 7047274567))) (node (node (lf 29139004497941) (lf 3441021) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482805) (lf 7084333437505344225310) (lf 1482805) (lf 1482805)) (node (lf 8117504253868195217548) (lf 7305658325498614562824) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13503521126143666995246) (lf 127554355527716) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 48929945346069) (lf 112161863598126) (lf 48929945346069) (lf 48929945346069)) (node (lf 35737953558581) (lf 8265042159511796252716) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311441748167) (lf 7969786150348663422988) (lf 119311441748167) (lf 119311441748167)) (node (lf 134705544077493) (lf 7305793459875714990136) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 127005875364007) (lf 9371648634557661675544) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953575607) (lf 109963377180726) (lf 12953575607) (lf 12953575607)) (node (lf 122060556353738) (lf 135249997512726) (lf 122060556353738) (lf 122060556353738)) (node (lf 3350935) (lf 130856380121176) (lf 3350935) (lf 3350935)))) (node (node (node (lf 5033287691) (lf 3359067) (lf 5033287691) (lf 5033287691)) (node (lf 97318524510375) (lf 9371720694350722990108) (lf 97318524510375) (lf 97318524510375)) (node (lf 128106595147973) (lf 81372987424776) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781927) (lf 130855843250256) (lf 16577781927) (lf 16577781927))) (node (node (lf 99516071190661) (lf 105563317338136) (lf 99516071190661) (lf 99516071190661)) (node (lf 101716973740181) (lf 9371765731446508404766) (lf 101716973740181) (lf 101716973740181)) (node (lf 132506252353737) (lf 96766150443016) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856946225) (lf 9002893904764476096550) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 828746454143238280) (lf 109963377180726) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416639129) (lf 98967723868206) (lf 12416639129) (lf 12416639129)) (node (lf 9076798002144061571222) (lf 8707908115977032499214) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781943) (lf 118759604551736) (lf 16577781943) (lf 16577781943))) (node (node (lf 7046750217) (lf 7822194189957278826520) (lf 7046750217) (lf 7046750217)) (node (lf 1441187619047669808) (lf 8855401025763917086774) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15101321375) (lf 7969822184643240591382) (lf 15101321375) (lf 15101321375)) (lf 3473693))))) (node (node (node (node (node (lf 1106053) (lf 3440927) (lf 1106053) (lf 1106053)) (node (lf 7046897701) (lf 7084360455804573614104) (lf 7046897701) (lf 7046897701)) (node (lf 106115624304816) (lf 7896107289032050409536) (lf 106115624304816) (lf 106115624304816)) (node (lf 1585320401457315920) (lf 8560172038198548529174) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 909820592747806859) (lf 3375457) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 131403519221927) (lf 7084369465202851627036) (lf 131403519221927) (lf 131403519221927)) (node (lf 128106595147913) (lf 7969660047360073564168) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282160193960349040712) (lf 134154915053656) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 117110136348821) (lf 117657945423896) (lf 117110136348821) (lf 117110136348821)) (node (lf 103916265447589) (lf 7896071241543333707806) (lf 103916265447589) (lf 103916265447589)) (node (lf 1080987069898653896) (lf 8560117987306438590472) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129722695729) (lf 8560226090190170095654) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 972878684850651272) (lf 131953610063926) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 516157) (lf 7822239238048180518958) (lf 516157) (lf 516157)) (node (lf 53332287348821) (lf 9002686729286012026900) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204310323383) (lf 130854232637496) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 10000343173) (lf 3375413) (lf 10000343173) (lf 10000343173)) (node (lf 1053937981860438154) (lf 7896071238244798824472) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 125908377247941) (lf 9371900858127027437632) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925349) (lf 130852890460196) (lf 1925349) (lf 1925349))) (node (node (lf 918828892453707914) (lf 3228009) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 35737416622125) (lf 8855337961075482624028) (lf 35737416622125) (lf 35737416622125)) (node (lf 5167996939) (lf 9076473698983914684424) (lf 5167996939) (lf 5167996939)) (node (lf 1941613) (lf 91270471270436) (lf 1941613) (lf 1941613))) (node (node (lf 47832447049751) (lf 95668115193886) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772796951) (lf 7896161313535881281566) (lf 31339772796951) (lf 31339772796951)) (node (lf 12544308434414017740820) (lf 108860778528776) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1085498367919587536) (lf 7969822198936891752496) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1288081174635470862) (lf 1671244) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 4362575917) (lf 7527091336166825705524) (lf 4362575917) (lf 4362575917)) (node (lf 14564384981) (lf 8707655917696434176020) (lf 14564384981) (lf 14564384981)) (node (lf 1108019664322756792) (lf 134153572876356) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 4764917767) (lf 3440961) (lf 4764917767) (lf 4764917767)) (node (lf 95119232770189) (lf 117657945423896) (lf 95119232770189) (lf 95119232770189)) (node (lf 117661167575174) (lf 8855401035659521736776) (lf 117661167575174) (lf 117661167575174)) (node (lf 15638241477) (lf 127555160834096) (lf 15638241477) (lf 15638241477))) (node (node (lf 3422740499) (lf 3178869) (lf 3422740499) (lf 3422740499)) (node (lf 131954281685166) (lf 6641602572536254922782) (lf 131954281685166) (lf 131954281685166)) (node (lf 130306155323595) (lf 6789140484234552836104) (lf 130306155323595) (lf 130306155323595)) (node (lf 130307497500845) (lf 9076689887159191650340) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 118209782210711) (lf 112161729380396) (lf 118209782210711) (lf 118209782210711)) (node (lf 100617327796375) (lf 7822239236948668891180) (lf 100617327796375) (lf 100617327796375)) (node (lf 9003002018649834291348) (lf 134149546344456) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007157) (lf 7969930285327948841008) (lf 2007157) (lf 2007157))) (node (node (lf 125906229436549) (lf 5829873772398985314328) (lf 125906229436549) (lf 125906229436549)) (node (lf 1564735) (lf 8855392017465150701620) (lf 1564735) (lf 1564735)) (node (lf 15101272217) (lf 8707908119275567382548) (lf 15101272217) (lf 15101272217)) (node (lf 140204243140798) (lf 127557308317776) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 110511187370119) (lf 3178833) (lf 110511187370119) (lf 110511187370119)) (node (lf 1433647) (lf 7895918118056491204636) (lf 1433647) (lf 1433647)) (node (lf 57729796874309) (lf 139652339056726) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986798663) (lf 129755526299716) (lf 7986798663) (lf 7986798663))) (node (node (lf 46732801187861) (lf 3383707) (lf 46732801187861) (lf 46732801187861)) (node (lf 64324987412501) (lf 9371729702649489375262) (lf 64324987412501) (lf 64324987412501)) (node (lf 1712209) (lf 9002758780282980319240) (lf 1712209) (lf 1712209)) (node (lf 140203907735727) (lf 6789194543922755797030) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 48929945329673) (lf 131953073193006) (lf 48929945329673) (lf 48929945329673)) (node (lf 3825655833) (lf 9371864818334892130348) (lf 3825655833) (lf 3825655833)) (node (lf 135804250415303) (lf 107761535320076) (lf 135804250415303) (lf 135804250415303)) (node (lf 69826975162455) (lf 7969885253729721565240) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 126456052375686) (lf 7526983234382605828120) (lf 126456052375686) (lf 126456052375686)) (node (lf 12819292319) (lf 7822338321638029361206) (lf 12819292319) (lf 12819292319)) (node (lf 14832803997) (lf 8560027923010472411158) (lf 14832803997) (lf 14832803997)) (node (lf 3326217) (lf 9003083094431732973676) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204359) (lf 3326245) (lf 1204359) (lf 1204359)) (node (lf 7046832137) (lf 7084369463003828371480) (lf 7046832137) (lf 7046832137)) (node (lf 46734412161093) (lf 7822338327135587500096) (lf 46734412161093) (lf 46734412161093)) (node (lf 193520556769360) (lf 7969930271034297679894) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 42334217805837) (lf 3490145) (lf 42334217805837) (lf 42334217805837)) (node (lf 131403384971431) (lf 7822239228152575868956) (lf 131403384971431) (lf 131403384971431)) (node (lf 128107668906181) (lf 81372987424776) (lf 128107668906181) (lf 128107668906181)) (node (lf 16175145189) (lf 135255768875116) (lf 16175145189) (lf 16175145189))) (node (node (lf 7822230220957885309074) (lf 94568469331996) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 134702591025301) (lf 7822320294045380313118) (lf 134702591025301) (lf 134702591025301)) (node (lf 14295916691) (lf 7305793433487435923464) (lf 14295916691) (lf 14295916691)) (node (lf 13577312605488242360368) (lf 118758396592166) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 156134677913612) (lf 1572928) (lf 156134677913612) (lf 156134677913612)) (node (lf 516139) (lf 109962840309806) (lf 516139) (lf 516139)) (node (lf 53332287348761) (lf 101165002326036) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577896665) (lf 8560181070686570725444) (lf 16577896665) (lf 16577896665)))) (node (node (node (lf 11074117765) (lf 3408183) (lf 11074117765) (lf 11074117765)) (node (lf 59926403964941) (lf 7527172385566955733016) (lf 59926403964941) (lf 59926403964941)) (node (lf 1026932878649892996) (lf 8855446067257749012544) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1990891) (lf 108862791794726) (lf 1990891) (lf 1990891))) (node (node (lf 25840603750407) (lf 3244397) (lf 25840603750407) (lf 25840603750407)) (node (lf 62126769446959) (lf 9371864809538799108124) (lf 62126769446959) (lf 62126769446959)) (node (lf 15772246155) (lf 96766150443016) (lf 15772246155) (lf 15772246155)) (node (lf 7584194637) (lf 8707655926492527198244) (lf 7584194637) (lf 7584194637))) (node (node (lf 118207768879251) (lf 109961766567966) (lf 118207768879251) (lf 118207768879251)) (node (lf 65424767508503) (lf 9371909846634584522782) (lf 65424767508503) (lf 65424767508503)) (node (lf 117112149942421) (lf 9076734907762302648328) (lf 117112149942421) (lf 117112149942421)) (node (lf 1085498367650955440) (lf 9076626843361478115376) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 104464276177038) (lf 139651667968076) (lf 104464276177038) (lf 104464276177038)) (node (lf 4094074909) (lf 7527136372163099492404) (lf 4094074909) (lf 4094074909)) (node (lf 123709622509721) (lf 7969822183543728963604) (lf 123709622509721) (lf 123709622509721)) (node (lf 208914994790460) (lf 114362497499206) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 11208302727) (lf 3178821) (lf 11208302727) (lf 11208302727)) (node (lf 130304007577765) (lf 9371900836136794882072) (lf 130304007577765) (lf 130304007577765)) (node (lf 1646665) (lf 116561923440716) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 107764488110136) (lf 15906676901) (lf 15906676901))) (node (node (lf 12013723795) (lf 3252619) (lf 12013723795) (lf 12013723795)) (node (lf 11289920813158069854226) (lf 7527046288075924013086) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 121510062301381) (lf 8707601867903835865096) (lf 121510062301381) (lf 121510062301381)) (node (lf 1080994217999302828) (lf 9002983975657512042532) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 7896026205551489900690) (lf 123156845821996) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 7010591510958326464662) (lf 7527136367765052981292) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426915254343) (lf 96766418878476) (lf 65426915254343) (lf 65426915254343)) (node (lf 7852433461) (lf 8707836077074692112432) (lf 7852433461) (lf 7852433461))) (node (node (lf 125356406513796) (lf 7084252369413516525592) (lf 125356406513796) (lf 125356406513796)) (node (lf 8523358271) (lf 7527136373262611120182) (lf 8523358271) (lf 8523358271)) (node (lf 190221820510282) (lf 101165136543766) (lf 190221820510282) (lf 190221820510282)) (node (lf 3187075) (lf 135253889826896) (lf 3187075) (lf 3187075)))) (node (node (node (lf 109960357789828) (lf 3539285) (lf 109960357789828) (lf 109960357789828)) (node (lf 26941189316623) (lf 7084324429206577840156) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729259970569) (lf 5460866824533992112136) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577798375) (lf 118760544075846) (lf 16577798375) (lf 16577798375))) (node (node (lf 117108257235091) (lf 3539327) (lf 117108257235091) (lf 117108257235091)) (node (lf 64324987297813) (lf 98966650126366) (lf 64324987297813) (lf 64324987297813)) (node (lf 62128917192777) (lf 7231916385199915925512) (lf 62128917192777) (lf 62128917192777)) (node (lf 1080995317913796782) (lf 8707655927592038826022) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 84122774184073) (lf 109963242962996) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362543129) (lf 139649520484396) (lf 4362543129) (lf 4362543129)) (node (lf 118211661586583) (lf 127552744914956) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783987) (lf 8560226100085774745656) (lf 17114783987) (lf 17114783987))) (node (node (lf 2617548809) (lf 8855148807692109463576) (lf 2617548809) (lf 2617548809)) (node (lf 17114325151) (lf 116560447045686) (lf 17114325151) (lf 17114325151)) (node (lf 8523620447) (lf 8560036930209727168534) (lf 8523620447) (lf 8523620447)) (lf 3277077)))) (node (node (node (node (lf 4630585349) (lf 3424553) (lf 4630585349) (lf 4630585349)) (node (lf 3154485291) (lf 7822239225953552613400) (lf 3154485291) (lf 3154485291)) (node (lf 11953940561512800755716) (lf 116561118134336) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1013431976714764496) (lf 91270471270436) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 112711552835723) (lf 3195235) (lf 112711552835723) (lf 112711552835723)) (node (lf 7010555477762724118670) (lf 105563585773596) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128107132035209) (lf 6789077433839769534472) (lf 128107132035209) (lf 128107132035209)) (node (lf 1080992019110461640) (lf 2015350) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1237015) (lf 105563585773596) (lf 1237015) (lf 1237015)) (node (lf 134702322458773) (lf 112160789856286) (lf 134702322458773) (lf 134702322458773)) (node (lf 1744981) (lf 8707745983091911983112) (lf 1744981) (lf 1744981)) (node (lf 132507192107185) (lf 127554489745446) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 120956816359564) (lf 139650862661696) (lf 120956816359564) (lf 120956816359564)) (node (lf 1548467) (lf 116559910174766) (lf 1548467) (lf 1548467)) (node (lf 48933972287513) (lf 118757188632596) (lf 48933972287513) (lf 48933972287513)) (node (lf 16577667257) (lf 114362363281476) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 13221798021) (lf 3391803) (lf 13221798021) (lf 13221798021)) (node (lf 59926403915789) (lf 8855337958876459368472) (lf 59926403915789) (lf 59926403915789)) (node (lf 47833655336967) (lf 9371864833728054919240) (lf 47833655336967) (lf 47833655336967)) (node (lf 7852597349) (lf 129753513033766) (lf 7852597349) (lf 7852597349))) (node (node (lf 783713206178758790) (lf 3162479) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 7583834161) (lf 139648446742556) (lf 7583834161) (lf 7583834161)) (node (lf 59928820162635) (lf 114358336749576) (lf 59928820162635) (lf 59928820162635)) (node (lf 7315497005) (lf 9002839860469435924516) (lf 7315497005) (lf 7315497005))) (node (node (lf 100615582834823) (lf 123155906297886) (lf 100615582834823) (lf 100615582834823)) (node (lf 93696104730989123407855654) (lf 7084360466799689891884) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134705007206597) (lf 9076770936559321677832) (lf 134705007206597) (lf 134705007206597)) (node (lf 7852679251) (lf 7969876242132420296752) (lf 7852679251) (lf 7852679251))) (node (node (lf 999903581552427150) (lf 1966192) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 499741) (lf 8855337974269622157364) (lf 499741) (lf 499741)) (node (lf 123709622493385) (lf 8560181044298291658772) (lf 123709622493385) (lf 123709622493385)) (node (lf 2089087) (lf 127556637229126) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13355835527) (lf 3342661) (lf 13355835527) (lf 13355835527)) (node (lf 130304812884133) (lf 6346391615862070296604) (lf 130304812884133) (lf 130304812884133)) (node (lf 40136939708425) (lf 7896161338824648720460) (lf 40136939708425) (lf 40136939708425)) (node (lf 9003074085041038983332) (lf 127555697705016) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1220629) (lf 3375485) (lf 1220629) (lf 1220629)) (node (lf 12282388627) (lf 8855211861385427648542) (lf 12282388627) (lf 12282388627)) (node (lf 121509793800333) (lf 6494001586253917896712) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826438324271) (lf 8781695104366632828964) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1253401) (lf 100067235512366) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651826838) (lf 9371810775139363586092) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426781003799) (lf 7969732107153134878732) (lf 65426781003799) (lf 65426781003799)) (node (lf 16443547861) (lf 8707908134668730171440) (lf 16443547861) (lf 16443547861))) (node (node (lf 6912663591) (lf 7822122132363240767512) (lf 6912663591) (lf 6912663591)) (node (lf 4228243487) (lf 8855301946572114755638) (lf 4228243487) (lf 4228243487)) (node (lf 1827027) (lf 118757322850326) (lf 1827027) (lf 1827027)) (node (lf 3260675) (lf 8781713147352444665944) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1006739467) (lf 3211609) (lf 1006739467) (lf 1006739467)) (node (lf 61026049777679) (lf 7822194192156302082076) (lf 61026049777679) (lf 61026049777679)) (node (lf 57730333745161) (lf 76974940848136) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911047) (lf 118761215164496) (lf 16040911047) (lf 16040911047))) (node (node (lf 86321931657349) (lf 95667712540696) (lf 86321931657349) (lf 86321931657349)) (node (lf 93091568025196665124454420) (lf 7822239229252087496734) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123709085556937) (lf 8560081958509419560968) (lf 123709085556937) (lf 123709085556937)) (node (lf 1974385) (lf 8560118003799113007142) (lf 1974385) (lf 1974385))) (node (node (lf 101715094446217) (lf 131953475846196) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416639157) (lf 9371909854331165917228) (lf 12416639157) (lf 12416639157)) (node (lf 135804116066455) (lf 90169483231246) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783959) (lf 8560262128882793775160) (lf 17114783959) (lf 17114783959))) (node (node (lf 7046832167) (lf 7379472332187444281368) (lf 7046832167) (lf 7046832167)) (node (lf 11806208975238779568176) (lf 7896161326730020814902) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 8523603999) (lf 9076590800270807924758) (lf 8523603999) (lf 8523603999)) (lf 3375389)))) (node (node (node (node (lf 2483200005) (lf 3359023) (lf 2483200005) (lf 2483200005)) (node (lf 15772000427) (lf 7379562404179991855128) (lf 15772000427) (lf 15772000427)) (node (lf 125907840344261) (lf 139650862661696) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709823844560) (lf 114360215797796) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 112711552966797) (lf 3342691) (lf 112711552966797) (lf 112711552966797)) (node (lf 8781505959783715618958) (lf 9371810766343270563868) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8560262138234951729288) (lf 7969669054559328321544) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040960235) (lf 7969741127546529169444) (lf 16040960235) (lf 16040960235))) (node (node (lf 47832447000599) (lf 116558702215196) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002839869819446395028) (lf 116558836432926) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327403610133) (lf 7969885227341442498568) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507057856721) (lf 135251071254566) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1302559) (lf 117661166649416) (lf 1302559) (lf 1302559)) (node (lf 1466539) (lf 139649654702126) (lf 1466539) (lf 1466539)) (node (lf 12691792317210438467608) (lf 7305658332095684329492) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 15638143161) (lf 8781713136357328388164) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 1543626759) (lf 3522875) (lf 1543626759) (lf 1543626759)) (node (lf 90673421238059478307651596) (lf 7896125281440327368728) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 127008023060679) (lf 7896161336625625464904) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852564517) (lf 107763951239216) (lf 7852564517) (lf 7852564517))) (node (node (lf 95668115988614) (lf 3342703) (lf 95668115988614) (lf 95668115988614)) (node (lf 132504104607917) (lf 8855401011470265925660) (lf 132504104607917) (lf 132504104607917)) (node (lf 59928820162629) (lf 134149546344456) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307900154029) (lf 107763145932836) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 118208171532435) (lf 98967589650476) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015777091735) (lf 9371756731943835041836) (lf 105015777091735) (lf 105015777091735)) (node (lf 8117540287063797563540) (lf 9076842994153359736840) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577880275) (lf 7969885249331675054128) (lf 16577880275) (lf 16577880275))) (node (node (lf 10773348927599370608644) (lf 139652204838996) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 12685058221) (lf 9371864822732938641460) (lf 12685058221) (lf 12685058221)) (node (lf 119311307448473) (lf 8560226080294565445652) (lf 119311307448473) (lf 119311307448473)) (node (lf 1720444884026638398) (lf 8707836094666878156880) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 1122313) (lf 3457353) (lf 1122313) (lf 1122313)) (node (lf 8707655931444491223180) (lf 7379409283991684235292) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57730333745223) (lf 9371909871923351961676) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274535) (lf 108864805060676) (lf 7047274535) (lf 7047274535))) (node (node (lf 46731190542357) (lf 3473789) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339638579221) (lf 7527055295275178770462) (lf 31339638579221) (lf 31339638579221)) (node (lf 8707800064226900869260) (lf 7674593206973476683784) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140203907735787) (lf 9003074047650059616292) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 31337759301641) (lf 1425454) (lf 31337759301641) (lf 31337759301641)) (node (lf 3825655861) (lf 8855337969871575646252) (lf 3825655861) (lf 3825655861)) (node (lf 135804250415315) (lf 8707655913298387664908) (lf 135804250415315) (lf 135804250415315)) (node (lf 1103514964915290292) (lf 7674728341350577111096) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 127005338427527) (lf 6346391613663047041048) (lf 127005338427527) (lf 127005338427527)) (node (lf 12953575599) (lf 7896107283534492270646) (lf 12953575599) (lf 12953575599)) (node (lf 15101305045) (lf 1228822) (lf 15101305045) (lf 15101305045)) (node (lf 3416479) (lf 134154915053656) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9597722763) (lf 3391835) (lf 9597722763) (lf 9597722763)) (node (lf 97318524510351) (lf 6715398554930970476572) (lf 97318524510351) (lf 97318524510351)) (node (lf 110514274869385) (lf 6789068426640514777096) (lf 110514274869385) (lf 110514274869385)) (node (lf 15503777959) (lf 1704016) (lf 15503777959) (lf 15503777959))) (node (node (lf 117108257235077) (lf 109961363914776) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702591025331) (lf 7379562407478526738462) (lf 134702591025331) (lf 134702591025331)) (node (lf 123159329734856) (lf 7231952413996934955016) (lf 123159329734856) (lf 123159329734856)) (node (lf 62129856913489) (lf 107763280150566) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 972861642219094152) (lf 112162400469046) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115288703129) (lf 7084369475098456277038) (lf 106115288703129) (lf 106115288703129)) (node (lf 9076770979996205891734) (lf 82473304375316) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577650871) (lf 8707908139066776682552) (lf 16577650871) (lf 16577650871))) (node (node (lf 3825606693) (lf 7895981166252251250712) (lf 3825606693) (lf 3825606693)) (node (lf 1441187618913452080) (lf 9371909859828724056118) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 17114587351) (lf 8707691947592964833302) (lf 17114587351) (lf 17114587351)) (lf 3490077))))) (node (node (node (node (node (lf 1138821) (lf 3490079) (lf 1138821) (lf 1138821)) (node (lf 7046733833) (lf 98966247473176) (lf 7046733833) (lf 7046733833)) (node (lf 106115624272048) (lf 8855337980866691924032) (lf 106115624272048) (lf 106115624272048)) (node (lf 1585320401457315920) (lf 107762206408726) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1155085) (lf 3408225) (lf 1155085) (lf 1155085)) (node (lf 131404458762415) (lf 7379517370382741323804) (lf 131404458762415) (lf 131404458762415)) (node (lf 119311039013061) (lf 8559955857719852957704) (lf 119311039013061) (lf 119311039013061)) (node (lf 16175145191) (lf 135254426697816) (lf 16175145191) (lf 16175145191))) (node (node (lf 117110136283269) (lf 131951596797976) (lf 117110136283269) (lf 117110136283269)) (node (lf 103916265447573) (lf 8855301933377975222302) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839167571) (lf 8707691939896383438856) (lf 5839167571) (lf 5839167571)) (node (lf 62129722499121) (lf 114360350015526) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1286173) (lf 139650191573046) (lf 1286173) (lf 1286173)) (node (lf 499763) (lf 7896026214343152943150) (lf 499763) (lf 499763)) (node (lf 48934106603593) (lf 82473304375316) (lf 48934106603593) (lf 48934106603593)) (node (lf 140204310192311) (lf 134152767569976) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 11074084997) (lf 3391797) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 8265006119719660945432) (lf 1417261) (lf 1417261)) (node (lf 117111747289221) (lf 8265105220901695832128) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990885) (lf 1343524) (lf 1990885) (lf 1990885))) (node (node (lf 918828892453707908) (lf 3309929) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 62125695688749) (lf 9371846795140289593372) (lf 62125695688749) (lf 62125695688749)) (node (lf 1486246156249423882) (lf 82472499068936) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 7584194667) (lf 6789194542823244169252) (lf 7584194667) (lf 7584194667))) (node (node (lf 84023517546404981246148614) (lf 98966650126366) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 65424767508531) (lf 8855392005370522796062) (lf 65424767508531) (lf 65424767508531)) (node (lf 119311307530437) (lf 7969930263337716285448) (lf 119311307530437) (lf 119311307530437)) (node (lf 1085498367919587504) (lf 8560118009296671146032) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10551960982613777367054) (lf 116561923440716) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4362575901) (lf 100067638165556) (lf 4362575901) (lf 4362575901)) (node (lf 119311441764505) (lf 7231952420594004721684) (lf 119311441764505) (lf 119311441764505)) (node (lf 135255501242552) (lf 7969930297422576746566) (lf 135255501242552) (lf 135255501242552)))) (node (node (node (lf 4765048839) (lf 3506497) (lf 4765048839) (lf 4765048839)) (node (lf 130303739125925) (lf 131951596797976) (lf 130303739125925) (lf 130303739125925)) (node (lf 126457260597382) (lf 9371909869724328706120) (lf 126457260597382) (lf 126457260597382)) (node (lf 15638241445) (lf 129754184122416) (lf 15638241445) (lf 15638241445))) (node (node (lf 10134659219) (lf 3195253) (lf 10134659219) (lf 10134659219)) (node (lf 131954281685164) (lf 6715389548831227346974) (lf 131954281685164) (lf 131954281685164)) (node (lf 114912724082829) (lf 7305649318299359805448) (lf 114912724082829) (lf 114912724082829)) (node (lf 1080994218402152652) (lf 108862657576996) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 118209782145159) (lf 1409068) (lf 118209782145159) (lf 118209782145159)) (node (lf 135801968418967) (lf 7896026213243641315372) (lf 135801968418967) (lf 135801968418967)) (node (lf 1761367) (lf 8707538819708075819020) (lf 1761367) (lf 1761367)) (node (lf 7852679253) (lf 8560226095687728234544) (lf 7852679253) (lf 7852679253))) (node (node (lf 98967590576260) (lf 6346382606463792283672) (lf 98967590576260) (lf 98967590576260)) (node (lf 4362592311) (lf 8855401024664405458996) (lf 4362592311) (lf 4362592311)) (node (lf 14564270233) (lf 9003074038853966594068) (lf 14564270233) (lf 14564270233)) (node (lf 140203706269886) (lf 129756331606096) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 110511187370117) (lf 3293521) (lf 110511187370117) (lf 110511187370117)) (node (lf 26941189349415) (lf 8855148809891132719132) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535120437257) (lf 8855401042256591503444) (lf 44535120437257) (lf 44535120437257)) (node (lf 6912794663) (lf 134153572876356) (lf 6912794663) (lf 6912794663))) (node (node (lf 83418980840614172431630340) (lf 3408255) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339638464533) (lf 6715425577628246376478) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750395977) (lf 9076545756577952743432) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773485231) (lf 7305703377987562766374) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 48932092846101) (lf 139649654702126) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362543157) (lf 116559775957036) (lf 4362543157) (lf 4362543157)) (node (lf 119311441649815) (lf 8707836057283482812428) (lf 119311441649815) (lf 119311441649815)) (node (lf 69826975162423) (lf 8560181064089500958776) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1035927981531652230) (lf 86871619387416) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 17114325175) (lf 7896125297933001785398) (lf 17114325175) (lf 17114325175)) (node (lf 14832738461) (lf 9076536757075279380502) (lf 14832738461) (lf 14832738461)) (node (lf 3178765) (lf 130857722298476) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204363) (lf 3162407) (lf 1204363) (lf 1204363)) (node (lf 7046897673) (lf 7379517368183718068248) (lf 7046897673) (lf 7046897673)) (node (lf 55531042086981) (lf 7896125303430559924288) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025179345) (lf 8560226081394077073430) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 9887797121270128132100) (lf 3514795) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 131403384971407) (lf 9371765730346996776988) (lf 131403384971407) (lf 131403384971407)) (node (lf 119310502109321) (lf 82472499068936) (lf 119310502109321) (lf 119310502109321)) (node (lf 132506789388489) (lf 1933420) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7822230218758660702340) (lf 95667980976156) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103915996881045) (lf 7896107270340352737310) (lf 103915996881045) (lf 103915996881045)) (node (lf 16309215443) (lf 7674728314962298044424) (lf 16309215443) (lf 16309215443)) (node (lf 13577312604388730732592) (lf 8707908129171172032550) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1279055281468375052) (lf 116561118134336) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 417835) (lf 7896125293534955274286) (lf 417835) (lf 417835)) (node (lf 48934106505241) (lf 107762072190996) (lf 48934106505241) (lf 48934106505241)) (node (lf 16577896633) (lf 108864805060676) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 13221601413) (lf 3424567) (lf 13221601413) (lf 13221601413)) (node (lf 26941055082509) (lf 109961363914776) (lf 26941055082509) (lf 26941055082509)) (node (lf 1026937276696404100) (lf 9372026958916594040896) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 133056612319460) (lf 114360350015526) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 1215997189164187654) (lf 3260781) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 4362477613) (lf 116558702215196) (lf 4362477613) (lf 4362477613)) (node (lf 128656552321162) (lf 101164197019656) (lf 128656552321162) (lf 128656552321162)) (node (lf 7584194605) (lf 96768029491236) (lf 7584194605) (lf 7584194605))) (node (node (lf 87421443301511) (lf 112160789856286) (lf 87421443301511) (lf 87421443301511)) (node (lf 65424633258007) (lf 9372026940224896368670) (lf 65424633258007) (lf 65424633258007)) (node (lf 121510599237781) (lf 114358336749576) (lf 121510599237781) (lf 121510599237781)) (node (lf 1085497268139327664) (lf 101166881374256) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 122056462221454) (lf 1736788) (lf 122056462221454) (lf 122056462221454)) (node (lf 499765) (lf 8855301945472603127860) (lf 499765) (lf 499765)) (node (lf 14564384969) (lf 8560117993903508357140) (lf 14564384969) (lf 14564384969)) (node (lf 25502318652) (lf 8560262136579375169606) (lf 25502318652) (lf 25502318652)))) (node (node (node (lf 13355786375) (lf 3195205) (lf 13355786375) (lf 13355786375)) (node (lf 103915728511117) (lf 8855401009271242670104) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535120453701) (lf 117661435084876) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547845) (lf 108863999754296) (lf 16443547845) (lf 16443547845))) (node (node (lf 14161207443) (lf 3449251) (lf 14161207443) (lf 14161207443)) (node (lf 12282405043) (lf 94568603549726) (lf 12282405043) (lf 12282405043)) (node (lf 130306155323589) (lf 9002749773083725561864) (lf 130306155323589) (lf 130306155323589)) (node (lf 1957999) (lf 9076770951952484466724) (lf 1957999) (lf 1957999))) (node (node (lf 7896026202252887867526) (lf 131952938975276) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651925158) (lf 105564659515436) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106488855) (lf 127552744914956) (lf 48934106488855) (lf 48934106488855)) (node (lf 13724904574675183108148) (lf 8781623053369664536624) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1026919682631049348) (lf 7379400274593406222360) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 4228309039) (lf 105565330604086) (lf 4228309039) (lf 4228309039)) (node (lf 1827037) (lf 107762206408726) (lf 1827037) (lf 1827037)) (node (lf 3195139) (lf 8707908156658962727000) (lf 3195139) (lf 3195139)))) (node (node (node (lf 900803497552822404) (lf 3359063) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 61026184060943) (lf 7379472334386467536924) (lf 61026184060943) (lf 61026184060943)) (node (lf 57730333810761) (lf 76974940848136) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638257863) (lf 127556637229126) (lf 15638257863) (lf 15638257863))) (node (node (lf 99516339626131) (lf 85772107743256) (lf 99516339626131) (lf 99516339626131)) (node (lf 93089501971846011145191444) (lf 7084369466302363254814) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12396716473473078755400) (lf 7305703361494888349704) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1144046262788374702) (lf 9076590809066900946982) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 101715094462613) (lf 112162266251316) (lf 101715094462613) (lf 101715094462613)) (node (lf 11511056563710617616408) (lf 7896161321232462676012) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 135804116164759) (lf 8781713105571002810380) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577880279) (lf 8781587028970692018232) (lf 16577880279) (lf 16577880279))) (node (node (lf 7046750245) (lf 9371657641756916432920) (lf 7046750245) (lf 7046750245)) (node (lf 9371810785588483047582) (lf 117659958689846) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6510338079) (lf 91269531746326) (lf 6510338079) (lf 6510338079)) (lf 3211543)))) (node (node (node (node (lf 1409392645) (lf 3244331) (lf 1409392645) (lf 1409392645)) (node (lf 10994736874783114616842) (lf 7896026202248525037592) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 11953940565910847266820) (lf 117660629778496) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 123709958095064) (lf 96768029491236) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 95118293049477) (lf 3228003) (lf 95118293049477) (lf 95118293049477)) (node (lf 8781505959783715651750) (lf 7822284264148849655836) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8560262142083443769540) (lf 7231799291609604079624) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449976939) (lf 6494001601647080685604) (lf 7449976939) (lf 7449976939))) (node (node (lf 17044108140563) (lf 109961632350236) (lf 17044108140563) (lf 17044108140563)) (node (lf 6936804533563976614036) (lf 7896125284738862252062) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327403610195) (lf 9076680864566774104072) (lf 64327403610195) (lf 64327403610195)) (node (lf 132507192074449) (lf 9003074048749571244070) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 120958896808084) (lf 112163608428616) (lf 120958896808084) (lf 120958896808084)) (node (lf 1548459) (lf 117659421818926) (lf 1548459) (lf 1548459)) (node (lf 53332287234073) (lf 134150351650836) (lf 53332287234073) (lf 53332287234073)) (node (lf 16443580633) (lf 8560262135479863541828) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 1105927) (lf 3440955) (lf 1105927) (lf 1105927)) (node (lf 90671650296583557193433100) (lf 9371846792941266337816) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1468229558448218118) (lf 116561655005256) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 7047258181) (lf 130853024677926) (lf 7047258181) (lf 7047258181))) (node (node (lf 86871016292486) (lf 3211631) (lf 86871016292486) (lf 86871016292486)) (node (lf 106114751783085) (lf 7896161312436369653788) (lf 106114751783085) (lf 106114751783085)) (node (lf 44535388921869) (lf 118756383326216) (lf 44535388921869) (lf 44535388921869)) (node (lf 110016382146554406048989228) (lf 101166076067876) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 118207768879239) (lf 131951999451166) (lf 118207768879239) (lf 118207768879239)) (node (lf 93696104730989123407855638) (lf 7527082324569524437036) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510330671253) (lf 118756383326216) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577896691) (lf 8560172052492199690288) (lf 16577896691) (lf 16577896691))) (node (node (lf 1351717) (lf 2080894) (lf 1351717) (lf 1351717)) (node (lf 12953559221) (lf 9371846808334429126708) (lf 12953559221) (lf 12953559221)) (node (lf 15101272277) (lf 8707754996888236507156) (lf 15101272277) (lf 15101272277)) (node (lf 1720444884563640414) (lf 129755660517446) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 11208417415) (lf 3162439) (lf 11208417415) (lf 11208417415)) (node (lf 130303739076749) (lf 6420178592157042720796) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933703852103) (lf 8855392030659290234956) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892455) (lf 130854232637496) (lf 1892455) (lf 1892455))) (node (node (lf 29139004465171) (lf 3391869) (lf 29139004465171) (lf 29139004465171)) (node (lf 16308953267) (lf 9371720695450234617886) (lf 16308953267) (lf 16308953267)) (node (lf 130305886822541) (lf 6789149491433807593480) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826438291503) (lf 9003056033251550101540) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 13745439023113) (lf 105564793733166) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653868811560468630) (lf 109962706092076) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426780905495) (lf 90169349013516) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443547829) (lf 127555160834096) (lf 16443547829) (lf 16443547829))) (node (node (lf 10847144912193109417990) (lf 7895909108658213191704) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8523341871) (lf 9371810780636921724982) (lf 8523341871) (lf 8523341871)) (node (lf 1827019) (lf 127553416003606) (lf 1827019) (lf 1827019)) (node (lf 3293443) (lf 9003074076237361938520) (lf 3293443) (lf 3293443)))) (node (node (node (lf 5033271307) (lf 3277145) (lf 5033271307) (lf 5033271307)) (node (lf 91277957943850287122169894) (lf 7895981168451274506268) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 99135754527527676485861384) (lf 5460875831733246869512) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911015) (lf 127557308317776) (lf 16040911015) (lf 16040911015))) (node (node (lf 99516339658901) (lf 98966247473176) (lf 99516339658901) (lf 99516339658901)) (node (lf 93091568025198314593222676) (lf 7896026205547059920926) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 132505178579145) (lf 8707655911099364409352) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856946281) (lf 8707691956389057855526) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 119307280490633) (lf 139650057355316) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115288719513) (lf 7084360467899201519662) (lf 106115288719513) (lf 106115288719513)) (node (lf 9076798002144061571270) (lf 101164599672846) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114783927) (lf 9002983986652628320312) (lf 17114783927) (lf 17114783927))) (node (node (lf 3825524745) (lf 7527046284777389129752) (lf 3825524745) (lf 3825524745)) (node (lf 1441187619047702584) (lf 8855392018564662329398) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101321431) (lf 7305739397988488773654) (lf 15101321431) (lf 15101321431)) (lf 3391773)))) (node (node (node (node (lf 4630683653) (lf 3457327) (lf 4630683653) (lf 4630683653)) (node (lf 11745452171) (lf 7527136356769936703512) (lf 11745452171) (lf 11745452171)) (node (lf 112713432342661) (lf 7896161332227578953792) (lf 112713432342661) (lf 112713432342661)) (node (lf 942187) (lf 118758262374436) (lf 942187) (lf 942187))) (node (node (lf 774704907278172292) (lf 3424615) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8781505959233624260750) (lf 109961632350236) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8560262142083443769480) (lf 8559964864919107715080) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040943819) (lf 8560036937906308562980) (lf 16040943819) (lf 16040943819))) (node (node (lf 30238650327059) (lf 131951865233436) (lf 30238650327059) (lf 30238650327059)) (node (lf 9002857884217955877012) (lf 117658348077086) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327135043605) (lf 8560181037701221892104) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507057856689) (lf 7231952435987167510576) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1288063580368977934) (lf 123158724870216) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 104466222563498) (lf 9372026949020989390894) (lf 104466222563498) (lf 104466222563498)) (node (lf 12691792317210304249880) (lf 6789194534027151147028) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 135256306680024) (lf 9003074065242245660740) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 2617368583) (lf 3350935) (lf 2617368583) (lf 2617368583)) (node (lf 90673421238059478307602444) (lf 8855355973274968883224) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 118210990497927) (lf 8265096218100487585864) (lf 118210990497927) (lf 118210990497927)) (node (lf 6778560549) (lf 108863462883376) (lf 6778560549) (lf 6778560549))) (node (node (lf 1204243) (lf 3408241) (lf 1204243) (lf 1204243)) (node (lf 105564995961004) (lf 9371909845535072895004) (lf 105564995961004) (lf 105564995961004)) (node (lf 59928820162573) (lf 1114120) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057823949) (lf 7969885242734605287460) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 118209782145171) (lf 100067101294636) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107859607) (lf 7084369473998944649260) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002018649834406036) (lf 127552476479496) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577880243) (lf 8560181059691454447664) (lf 16577880243) (lf 16577880243))) (node (node (lf 99517413499013) (lf 131956428636256) (lf 99517413499013) (lf 99517413499013)) (node (lf 12685058205) (lf 116560312827956) (lf 12685058205) (lf 12685058205)) (node (lf 14564368537) (lf 8707836061681529323540) (lf 14564368537) (lf 14564368537)) (node (lf 14093884494345342271550) (lf 9002983999846767853648) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 4899020805) (lf 3162443) (lf 4899020805) (lf 4899020805)) (node (lf 8707709976289488486540) (lf 7526983236581629083676) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933166964745) (lf 117661971955796) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986864231) (lf 114362363281476) (lf 7986864231) (lf 7986864231))) (node (node (lf 46732801155093) (lf 3506557) (lf 46732801155093) (lf 46732801155093)) (node (lf 64325255864371) (lf 95668115193886) (lf 64325255864371) (lf 64325255864371)) (node (lf 8707854109071898132620) (lf 7969741112153366380552) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192090799) (lf 129753378816036) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 48929945346057) (lf 116559910174766) (lf 48929945346057) (lf 48929945346057)) (node (lf 31339772813337) (lf 9371846803936382615596) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311441748119) (lf 8707691942095406694412) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023543) (lf 8560172056890246201400) (lf 2023543) (lf 2023543))) (node (node (lf 100067236438150) (lf 6715326495137909162008) (lf 100067236438150) (lf 100067236438150)) (node (lf 12953575583) (lf 8265042165009354391606) (lf 12953575583) (lf 12953575583)) (node (lf 15101305037) (lf 6125057705276382412822) (lf 15101305037) (lf 15101305037)) (node (lf 3482023) (lf 8781713156148537688168) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13624254603) (lf 3490139) (lf 13624254603) (lf 13624254603)) (node (lf 131403519221931) (lf 7084333436405832597532) (lf 131403519221931) (lf 131403519221931)) (node (lf 128107132035271) (lf 7231790284410349322248) (lf 128107132035271) (lf 128107132035271)) (node (lf 9076870068535266164902) (lf 127557845188696) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117110136316053) (lf 112160387203096) (lf 117110136316053) (lf 117110136316053)) (node (lf 99517816152213) (lf 7527136360068471586846) (lf 99517816152213) (lf 99517816152213)) (node (lf 131955422757064) (lf 7305739390291907379208) (lf 131955422757064) (lf 131955422757064)) (node (lf 62129856913457) (lf 8560181054193896308774) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 972878684850667668) (lf 1490998) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953526453) (lf 7379517380278345973806) (lf 12953526453) (lf 12953526453)) (node (lf 9076798002144061472918) (lf 6789077440436839301140) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204310421719) (lf 8781695115361749106744) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 3288637449) (lf 8855211858086892765208) (lf 3288637449) (lf 3288637449)) (node (lf 869299194305118384) (lf 9372026953419035902006) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 14967038111) (lf 8781478923887937257494) (lf 14967038111) (lf 14967038111)) (lf 3522845))))) (node (node (node (node (node (lf 1204357) (lf 3178789) (lf 1204357) (lf 1204357)) (node (lf 3825606665) (lf 8855247886883911794712) (lf 3825606665) (lf 3825606665)) (node (lf 106115490054320) (lf 9371846814931498893376) (lf 106115490054320) (lf 106115490054320)) (node (lf 193520556818520) (lf 7674737329858134196246) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 24740957888523) (lf 3440993) (lf 24740957888523) (lf 24740957888523)) (node (lf 131403519221903) (lf 7527091322972686172188) (lf 131403519221903) (lf 131403519221903)) (node (lf 128107132035269) (lf 8781316786604770230280) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789404873) (lf 1769560) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 6641530511650192507012) (lf 139648178307096) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101716973625493) (lf 9371810767442782191646) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430150867) (lf 9002839845076273135624) (lf 14430150867) (lf 14430150867)) (node (lf 62129454063665) (lf 8560262118987189125158) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1279055281468375052) (lf 109964048269376) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 499755) (lf 9371765740242601426990) (lf 499755) (lf 499755)) (node (lf 48934106603545) (lf 90169885884436) (lf 48934106603545) (lf 48934106603545)) (node (lf 9372058511608756486326) (lf 7674737355146901635140) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 13221568645) (lf 3424565) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131661) (lf 8855301930079440338968) (lf 26941055131661) (lf 26941055131661)) (node (lf 1026937276964864197) (lf 8855401031261475225664) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1925351) (lf 96768163708966) (lf 1925351) (lf 1925351))) (node (node (lf 1171471) (lf 3178861) (lf 1171471) (lf 1171471)) (node (lf 4362477615) (lf 7896125283639350624284) (lf 4362477615) (lf 4362477615)) (node (lf 15772262603) (lf 90169080578056) (lf 15772262603) (lf 15772262603)) (node (lf 7315742765) (lf 7969786163542802956324) (lf 7315742765) (lf 7315742765))) (node (node (lf 87421443301523) (lf 100066161770526) (lf 87421443301523) (lf 87421443301523)) (node (lf 31339772698647) (lf 9371900839435329765406) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311307530389) (lf 8560226073697495678984) (lf 119311307530389) (lf 119311307530389)) (node (lf 8892402629997261095088) (lf 8707691961886615994416) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 105014031999119) (lf 123158993305676) (lf 105014031999119) (lf 105014031999119)) (node (lf 532541) (lf 8855256909476329340980) (lf 532541) (lf 532541)) (node (lf 123709622509769) (lf 7305739396888977145876) (lf 123709622509769) (lf 123709622509769)) (node (lf 134155989614776) (lf 8560226107782356140102) (lf 134155989614776) (lf 134155989614776)))) (node (node (node (lf 9597689991) (lf 3522881) (lf 9597689991) (lf 9597689991)) (node (lf 103915728511141) (lf 139648178307096) (lf 103915728511141) (lf 103915728511141)) (node (lf 1035945575462789254) (lf 8855446071655795523656) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16443613413) (lf 130853695766576) (lf 16443613413) (lf 16443613413))) (node (node (lf 12013707411) (lf 3277173) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 7084324430306089467934) (lf 1466419) (lf 1466419)) (node (lf 130305886871749) (lf 7969732104954111623176) (lf 130305886871749) (lf 130305886871749)) (node (lf 1080994218402152620) (lf 8560262117887677497380) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 6715326495144419672198) (lf 116559775957036) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015642742935) (lf 8855256905078282829868) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426915254355) (lf 90169349013516) (lf 65426915254355) (lf 65426915254355)) (node (lf 7852679221) (lf 114361021104176) (lf 7852679221) (lf 7852679221))) (node (node (lf 125356406571173) (lf 6641530511643681980440) (lf 125356406571173) (lf 125356406571173)) (node (lf 4362592303) (lf 9372026952319524274228) (lf 4362592303) (lf 4362592303)) (node (lf 8265118743802991411352) (lf 129752305074196) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 1148553160883421374) (lf 130855843250256) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 83572078723204) (lf 3391829) (lf 83572078723204) (lf 83572078723204)) (node (lf 26941189349391) (lf 9371657643955939688476) (lf 26941189349391) (lf 26941189349391)) (node (lf 57730333745221) (lf 9372026969911710318676) (lf 57730333745221) (lf 57730333745221)) (node (lf 108203214782563847118569510) (lf 1605700) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 86321931657363) (lf 3441023) (lf 86321931657363) (lf 86321931657363)) (node (lf 64325255864357) (lf 7084360459103108497438) (lf 64325255864357) (lf 64325255864357)) (node (lf 62127843418185) (lf 91268592222216) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203773452463) (lf 7969786164642314584102) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 48932092846089) (lf 100067638165556) (lf 48932092846089) (lf 48932092846089)) (node (lf 35737953542169) (lf 117659287601196) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804250415255) (lf 118756651761676) (lf 135804250415255) (lf 135804250415255)) (node (lf 69826975031351) (lf 9002902921859335503928) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 3288653861) (lf 7822131139562495524888) (lf 3288653861) (lf 3288653861)) (node (lf 12819226783) (lf 8855355989767643299894) (lf 12819226783) (lf 12819226783)) (node (lf 1826911) (lf 90170020102166) (lf 1826911) (lf 1826911)) (node (lf 3244303) (lf 134156257230956) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 80273610948740) (lf 3211559) (lf 80273610948740) (lf 80273610948740)) (node (lf 10920940892388130586632) (lf 7527091320773662916632) (lf 10920940892388130586632) (lf 10920940892388130586632)) (node (lf 46734412128261) (lf 8855355995265201438784) (lf 46734412128261) (lf 46734412128261)) (node (lf 123709890961617) (lf 8707908120375079010326) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 95118293049483) (lf 3539297) (lf 95118293049483) (lf 95118293049483)) (node (lf 131403384938639) (lf 7379562406379015110684) (lf 131403384938639) (lf 131403384938639)) (node (lf 128106595131529) (lf 6051207670890045292552) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241481) (lf 1949806) (lf 15638241481) (lf 15638241481))) (node (node (lf 7822230220957683957892) (lf 98966515908636) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 134702859460773) (lf 8855337962174994251806) (lf 134702859460773) (lf 134702859460773)) (node (lf 14430134419) (lf 7969876220142187741192) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107241) (lf 9003056034351061729318) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 103914386137229) (lf 123158187999296) (lf 103914386137229) (lf 103914386137229)) (node (lf 1414164371881738282) (lf 8855355985369596788782) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 53332287332425) (lf 108861583835156) (lf 53332287332425) (lf 53332287332425)) (node (lf 16577798361) (lf 7969930296323065118788) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 11074183301) (lf 3277113) (lf 11074183301) (lf 11074183301)) (node (lf 59926672416805) (lf 7822320290746845429784) (lf 59926672416805) (lf 59926672416805)) (node (lf 1026937276964839556) (lf 7896125307828606435400) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1876069) (lf 118758396592166) (lf 1876069) (lf 1876069))) (node (node (lf 96217938911371) (lf 3309933) (lf 96217938911371) (lf 96217938911371)) (node (lf 7583703085) (lf 117658213859356) (lf 7583703085) (lf 7583703085)) (node (lf 1679437) (lf 107761266884616) (lf 1679437) (lf 1679437)) (node (lf 7315693645) (lf 8560118002699601379364) (lf 7315693645) (lf 7315693645))) (node (node (lf 100615985504407) (lf 1294366) (lf 100615985504407) (lf 100615985504407)) (node (lf 65424633159703) (lf 6715398563727063498796) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704738771141) (lf 8560262102494514708488) (lf 134704738771141) (lf 134704738771141)) (node (lf 1990771) (lf 7305793455477668479024) (lf 1990771) (lf 1990771))) (node (node (lf 122058542669974) (lf 1753174) (lf 122058542669974) (lf 122058542669974)) (node (lf 4094009373) (lf 109963242962996) (lf 4094009373) (lf 4094009373)) (node (lf 119311441666201) (lf 101165002326036) (lf 119311441666201) (lf 119311441666201)) (node (lf 25502253116) (lf 118760544075846) (lf 25502253116) (lf 25502253116)))) (node (node (node (lf 10134610055) (lf 3260741) (lf 10134610055) (lf 10134610055)) (node (lf 130304812916909) (lf 9371909843336049639448) (lf 130304812916909) (lf 130304812916909)) (node (lf 48933166964805) (lf 131955086458956) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443547813) (lf 114361557975096) (lf 16443547813) (lf 16443547813))) (node (node (lf 14161436819) (lf 3187075) (lf 14161436819) (lf 14161436819)) (node (lf 12148170899) (lf 7822194193255813709854) (lf 12148170899) (lf 12148170899)) (node (lf 114912724033677) (lf 9076536749378697986056) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826572574823) (lf 118758262374436) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7896026205551489900678) (lf 139649520484396) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076653869361651925142) (lf 7822284272944942678060) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426915254295) (lf 129751768203276) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443662549) (lf 9076770958549554233392) (lf 16443662549) (lf 16443662549))) (node (node (lf 3691372583) (lf 7526974227183351070744) (lf 3691372583) (lf 3691372583)) (node (lf 4228309023) (lf 7822284278442500816950) (lf 4228309023) (lf 4228309023)) (node (lf 1810643) (lf 108861718052886) (lf 1810643) (lf 1810643)) (node (lf 3219847) (lf 8781695132953935151192) (lf 3219847) (lf 3219847)))) (node (node (node (lf 109961364447366) (lf 3408215) (lf 109961364447366) (lf 109961364447366)) (node (lf 25841409253391) (lf 7527046286976412385308) (lf 25841409253391) (lf 25841409253391)) (node (lf 48933703852041) (lf 6124949611188743929864) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638257831) (lf 135253218738246) (lf 15638257831) (lf 15638257831))) (node (node (lf 117108525670547) (lf 86871619387416) (lf 117108525670547) (lf 117108525670547)) (node (lf 93091568025198314593337380) (lf 7527091324072197799966) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1513271052884082760) (lf 7674638242969750470664) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 1144046262788341934) (lf 96768163708966) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 101715094462601) (lf 1474612) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288719541) (lf 8855392013067104190508) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804653068487) (lf 129751768203276) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577880247) (lf 9002947957855609290808) (lf 16577880247) (lf 16577880247))) (node (node (lf 3825606695) (lf 6715389545532692463640) (lf 3825606695) (lf 3825606695)) (node (lf 1581121) (lf 131953610063926) (lf 1581121) (lf 1581121)) (node (lf 8523604055) (lf 7305703369191469744150) (lf 8523604055) (lf 8523604055)) (lf 3277079)))) (node (node (node (node (lf 2483134469) (lf 3391789) (lf 2483134469) (lf 2483134469)) (node (lf 11745468587) (lf 8855256894083166552088) (lf 11745468587) (lf 11745468587)) (node (lf 11953940565911115702276) (lf 123158187999296) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 123709958095056) (lf 101166076067876) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 112710479093893) (lf 3260771) (lf 112710479093893) (lf 112710479093893)) (node (lf 8781442908838841073806) (lf 7896071240443822080028) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 7969930299079227113608) (lf 7305586267904576503816) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315742795) (lf 6789149506826970382372) (lf 7315742795) (lf 7315742795))) (node (node (lf 30238650343447) (lf 112160655638556) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002857885867424759972) (lf 8855355976573503766558) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327403610181) (lf 107761266884616) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507192074417) (lf 129753513033766) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 120958896808076) (lf 1638472) (lf 120958896808076) (lf 120958896808076)) (node (lf 1564851) (lf 123156980039726) (lf 1564851) (lf 1564851)) (node (lf 12691792317210438565960) (lf 1212436) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16443580601) (lf 118760409858116) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 2617319431) (lf 3473723) (lf 2617319431) (lf 2617319431)) (node (lf 90673421238059478307651620) (lf 112160387203096) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12027736550504451858438) (lf 131954818023496) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 7852630117) (lf 1359910) (lf 7852630117) (lf 7852630117))) (node (node (lf 95667109314694) (lf 3285391) (lf 95667109314694) (lf 95667109314694)) (node (lf 132503030849709) (lf 8855392004271011168284) (lf 132503030849709) (lf 132503030849709)) (node (lf 59928551710789) (lf 127552476479496) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057873101) (lf 7305793448880598712356) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 118209782161559) (lf 139648580960286) (lf 118209782161559) (lf 118209782161559)) (node (lf 93696104703966975552176150) (lf 98967589650476) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134704470204565) (lf 8707908112678497615880) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662547) (lf 107763951239216) (lf 16443662547) (lf 16443662547))) (node (node (lf 3557138469) (lf 123159530176596) (lf 3557138469) (lf 3557138469)) (node (lf 12953559213) (lf 7896125296833490157620) (lf 12953559213) (lf 12953559213)) (node (lf 123709622493337) (lf 8781541973183208931348) (lf 123709622493337) (lf 123709622493337)) (node (lf 1720444884563640382) (lf 134153707094086) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 13355901063) (lf 3260743) (lf 13355901063) (lf 13355901063)) (node (lf 6936768500368374268044) (lf 6715326497336932417564) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729796874311) (lf 9371900864724097204300) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449944167) (lf 134152767569976) (lf 7449944167) (lf 7449944167))) (node (node (lf 46731190509587) (lf 3416479) (lf 46731190509587) (lf 46731190509587)) (node (lf 1089971177462849682) (lf 6715398556030482104350) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 8707854109071898132676) (lf 7231871349203642138632) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13503584177088541573222) (lf 9076843009546522525732) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 31337759301653) (lf 109962840309806) (lf 31337759301653) (lf 31337759301653)) (node (lf 1515577) (lf 7896107278036934131756) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151126) (lf 8560036924712169029644) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443416757) (lf 9003074054247129382960) (lf 16443416757) (lf 16443416757))) (node (node (lf 100617059360903) (lf 8855139800492854706200) (lf 100617059360903) (lf 100617059360903)) (node (lf 8523341855) (lf 7527172402059630149686) (lf 8523341855) (lf 8523341855)) (node (lf 1728715) (lf 130851950936086) (lf 1728715) (lf 1728715)) (node (lf 3326211) (lf 129756868477016) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2885804043) (lf 3293529) (lf 2885804043) (lf 2885804043)) (node (lf 91277957943850287122169870) (lf 8855211860285916020764) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912455614661) (lf 5534689829625983565832) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781959) (lf 129756331606096) (lf 16577781959) (lf 16577781959))) (node (node (lf 117108525703317) (lf 100065759117336) (lf 117108525703317) (lf 117108525703317)) (node (lf 101716973740197) (lf 8855256897381701435422) (lf 101716973740197) (lf 101716973740197)) (node (lf 132506252353741) (lf 9076590792574226530312) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856946257) (lf 101166210285606) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 119309428007049) (lf 105565330604086) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953526455) (lf 7527082325669036064814) (lf 12953526455) (lf 12953526455)) (node (lf 8191327264458147414166) (lf 107761669537806) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577781975) (lf 9076770962947600744504) (lf 16577781975) (lf 16577781975))) (node (node (lf 7046897703) (lf 94568200896536) (lf 7046897703) (lf 7046897703)) (node (lf 1441187619047702576) (lf 9371900852629469298742) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 17114603743) (lf 7674674279463350894614) (lf 17114603743) (lf 17114603743)) (lf 3440925)))) (node (node (node (node (lf 4630814725) (lf 3195187) (lf 4630814725) (lf 4630814725)) (node (lf 15772016811) (lf 105563317338136) (lf 15772016811) (lf 15772016811)) (node (lf 125908377215173) (lf 8265096213702441074752) (lf 125908377215173) (lf 125908377215173)) (node (lf 1594336947366314084) (lf 127554355527716) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 918820095354028164) (lf 3178857) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1450033) (lf 7822320292945868685340) (lf 1450033) (lf 1450033)) (node (lf 8560262142083443753096) (lf 8707538817509052563464) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040943787) (lf 8707610890496253411364) (lf 16040943787) (lf 16040943787))) (node (node (lf 47830836371475) (lf 139648446742556) (lf 47830836371475) (lf 47830836371475)) (node (lf 9002857885867424645268) (lf 131951999451166) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12544308436063486623812) (lf 9002902895471056437256) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 132507057660081) (lf 7305739412282139934768) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1288081172555022350) (lf 131954818023496) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1548349) (lf 7084369478396991160372) (lf 1548349) (lf 1548349)) (node (lf 123709622509781) (lf 7305703368091958116372) (lf 123709622509781) (lf 123709622509781)) (node (lf 135256306679992) (lf 129755526299716) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 4764852231) (lf 3375425) (lf 4764852231) (lf 4764852231)) (node (lf 97318390292645) (lf 9371864807339775852568) (lf 97318390292645) (lf 97318390292645)) (node (lf 127008023044231) (lf 8855392028460266979400) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906709733) (lf 114361021104176) (lf 15906709733) (lf 15906709733))) (node (node (lf 1543675923) (lf 3457393) (lf 1543675923) (lf 1543675923)) (node (lf 131953275027628) (lf 9372026939125384740892) (lf 131953275027628) (lf 131953275027628)) (node (lf 59928551661581) (lf 6125057697579801018376) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823917) (lf 8560181053094384680996) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 100615985488007) (lf 105564659515436) (lf 100615985488007) (lf 100615985488007)) (node (lf 135802102669479) (lf 7527091331768779194412) (lf 135802102669479) (lf 135802102669479)) (node (lf 9002984002601856041108) (lf 129751499767816) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16309182643) (lf 9076689893756261417008) (lf 16309182643) (lf 16309182643))) (node (node (lf 125906229502117) (lf 139653010145376) (lf 125906229502117) (lf 125906229502117)) (node (lf 12684992669) (lf 131953475846196) (lf 12684992669) (lf 12684992669)) (node (lf 15101272265) (lf 9002983966861419020308) (lf 15101272265) (lf 15101272265)) (node (lf 140204243271902) (lf 118761215164496) (lf 140204243271902) (lf 140204243271902)))) (node (node (node (lf 4899151881) (lf 3244363) (lf 4899151881) (lf 4899151881)) (node (lf 8707709974640019669132) (lf 86871887822876) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729259986953) (lf 131955623329876) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927751) (lf 118760409858116) (lf 7449927751) (lf 7449927751))) (node (node (lf 29139004465157) (lf 3539325) (lf 29139004465157) (lf 29139004465157)) (node (lf 29140480991253) (lf 7895990176750040891422) (lf 29140480991253) (lf 29140480991253)) (node (lf 8707854107422429315212) (lf 8560036922513145774088) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203907735783) (lf 130852890460196) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 48932092846103) (lf 117659421818926) (lf 48932092846103) (lf 48932092846103)) (node (lf 4362543159) (lf 7896125292435443646508) (lf 4362543159) (lf 4362543159)) (node (lf 122610110881991) (lf 9002839847275296391180) (lf 122610110881991) (lf 122610110881991)) (node (lf 69826975260759) (lf 9002893914660080746552) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 126456052433063) (lf 7084261376612771282968) (lf 126456052433063) (lf 126456052433063)) (node (lf 17114341567) (lf 8855337975369133785142) (lf 17114341567) (lf 17114341567)) (node (lf 15101304989) (lf 7305649325995941199894) (lf 15101304989) (lf 15101304989)) (node (lf 3514795) (lf 129757942218856) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11476787339) (lf 3539291) (lf 11476787339) (lf 11476787339)) (node (lf 105015240155303) (lf 7527055294175667142684) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912455614601) (lf 7305577260705321746440) (lf 114912455614601) (lf 114912455614601)) (node (lf 1908841) (lf 129756868477016) (lf 1908841) (lf 1908841))) (node (node (lf 99516339626117) (lf 1245208) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702322573477) (lf 105563719991326) (lf 134702322573477) (lf 134702322573477)) (node (lf 131956429430988) (lf 7674674271766769500168) (lf 131956429430988) (lf 131956429430988)) (node (lf 62129856716849) (lf 9002902911963730853926) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7969822186296669536392) (lf 116560447045686) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12416622745) (lf 7527091332868290822190) (lf 12416622745) (lf 12416622745)) (node (lf 9076798001593970114710) (lf 7674521155976508391444) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310421687) (lf 9003074058645175894072) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 7046832165) (lf 9371720692151699734552) (lf 7046832165) (lf 7046832165)) (node (lf 869299194305118384) (lf 109964048269376) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 17114587295) (lf 101165136543766) (lf 17114587295) (lf 17114587295)) (lf 3359007))))))
set_option maxRecDepth 524288 in
private def p34287 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe4c1fe42f9860a0be41ce484d909a146446888730b39134e14090a28993134c26485d88ad315a42ec516b8cbe10d28b4c76b0c59459e23c8692a2cb2344449861ea2c70cfc0f151618d361baa84dc16d21351c3e38786690dd5457e3fa8800a2bb087c1ce515b831e043a8acc0130af9122e018848aa14f19bc853448b891610b2331c6630a9610da8abc17700dd45561f585ff035d454e1268241073915862ea84d684fb09f4391455d8ac215742ec457d8c72145c20a457b8af6174c2be508580b242128a8c5a5229f141c2bc514d8a3210521a9c17121bd0d461a8839706a5452e010910e8fcf232c3f35149800e000c0a35147800605223f7c8b70fdd45160298444863f1dcc3ba814a86370c7c1c9831aa28717ac1eb87b922833fec0d0513f8bb644f62fa8612a0c30164830513b826217f42bc513981ee178c29e45638ac61102599c3a707622cca89bc3e50f85053e0a78d8b02c639420a7c16102ce364a0a5c14f0016052a299c7750a6544d689a91371c3e08047295137840a083470b5135996e32b41018ca6a2673a4471282eb1b2d44c601581c4a25f0f242f690c2a25b0da41ad8365141544ae8958d931ca2055c6e9512ba256362c0af8d7aa25705940ac8dcaa2530314083512789f244962df86188d970034048900c8d931b2c31186c8892318542488616a247236c40cc8c1103144860c980c52019447e32881cc8a5714ac2ec511d80f6027288dc391223317e40d8511787c20d2a884c0c50291205e8848816a22b0314086511382060c62888c07b016d443e03d80a0a21b0e74885c73d05ad442646b88e4a03f407c2ec510381de440a30dc5db0bba10ba30cc61b0b9a1862883c8eb10770e3c424883aa20b0cd4473882d919a20b2881c5e3032944062fc8612a1ff01ec04f50fd8a121d02462c8d1118943ee03d80b4a1f3086400750f787b60ff2022c045086d231e45b88c6a1eb0b341ce50f380620422878c6750c5943be066855d0a2121964408864a1db215443150eb8016003405a50e98a3e2364434c8cd10d1439e24690e5804e10b2829d053037523561e383f28fb723543ed90e3910a181a3d5c3a70f5521564678854a1c343848718e3103ce387a871c1ff03e6384a870ce151c8607b471350df809201a286ec90311ee048c47750db875a1eaa86cc6eb042e0e7286bc7370bb143560628108814b17fc1f587c48147028c00280a48ddf0f8c37750c3a186181a869c5e108321362868c5fb0f0a1f0a867c7c1067e0a6a866c3cf022e0682865c69109ea1cb2864c3df0ed61f0a84ec3c72139431e1d886b30f5d431630490c387ee4306445888d108942fe2fb8406a17b1aac384440787be1f12202c6070223146c0c4410b8216001c0884071880e0e44202406f80e2000c03747cf806210a23e6c0010f9e1f3285dc69d095942c602b90b0a1731dac3e185d30e8142de30490b58f7642ce4708882a06f0ad481b47f1919a1fc2858c57320dd42be1f487c6a15b190c21350ab8c8a1a4a854c67b03c1429e19e81e2a14b0de43d2453387ca1f02294c5290a661762851c66f03c142863ab87a2a13f0b341a6509d874e0fda84dc0c5029920be45b882ea133141c2ec50978c921344213509588f2423a459c8cf1165424e3288033085521464408850a12311f4847c66d0889202e063839c8fb31f64405508d84fe09e41ce4875916e21d282cc08101691ffe82c87fea0f341e43ff508b8d9a0a62844c69b0dd1421e0f286750cf21f1a842c67b0889420e33c81e2a10303140a3507f89e6184a83ec5df0ff541ee1df83faa0f3238c4415077820203bc007507581d603ec0075073842e0a621fdc5e307f541c62f0853aa0df19dc224506da0b61822835c67b089141a633d81e4a0cf177427984d8a0cb141c2a047eb916e1faa455c8cb1155418e2ee84d8a0c319ec0f1486d91c621b282fc7f51109417646b8816a0b7400c442505991c6234a438c88d10e1415e2f290558772065a829c85111022022828c3b7205d16662cc904f909a23444394ff18bca3fc2826c827119a1fda825d04120931a6c3635047904e233446c5045842e0a52821c6290c561ba2820c6210c461ba281fc7df11b940f604286a3205d22fe08284250a851f763ee88bea0770ebc80b503991c2234a81bc3b707f940d61aa903387360a72818c097032d40be10b825c901b2034467884aa05b0e5414e502b808e01ac00280b4a053013c05a5027a0220fd2812c8410feb235c3fa5023a0220fca810c0b10361407e06681ae904b235c412501d8a0a155a45ec099037a097a386c8bd0e19406e06987430a79406633980570889405e35687aea02b0b34809c21707760e72808d0031081403e1de80f5032940360cb8193077a0432448c0fd03051bbe09781ae8ddb193421640bb8dda189c37740b98172002405d484791d60fcc3f0c7e1108d1f2e3e588910c3d402e0998180903b230440e500981fa05f240dc8e31035401e062800ea00b141c29e47098e121ebc45ec8bd2007235c46a5001808e02d27ffc83f1ffb238c3ff4ffb91d22016446880491c3238c4704ff9810a09727fbc39306993fd61da83fc9fe72384471883e9fe3026c3fdc3bf032d1f7e3ef87fa87f703dc0ca43f987f60e0c1fc4fef874a06227f6c5ed079206827f5c4a709ad3fa61b083c507f1) (ReplayFast.packedGroup 6 0x4a3e2fb927ca51b040c0ca528b86fa01c2944d0390f594a1e2fa85a90c29441e88387bca50b0f6c20152838bbe472a940c7670f7149e62fa9278a4ff0ea404580e3031949f62da927b8bb6185293cc59f0c2949de8209250a4eb19bc0ef487190e223a2939c677231949c625685d89feb0f641b78ff4a4df00bc0e2526d86ee01c2935c3d7034a1ee4934c1130eba0d3a933c645038d49962ef9054a4c7177c0cb526180ae110a92fc3d906ea100292ec16b2211401e32288d7804a0722241c48311ad207e0279006903b031c16b41e580a2079213bc3cd04ee207440f525b8bee1f0a92cc053235d105628e84149137014444d517f8c5245fa92bc7150d25495601581c8a4a7193c0e352518cd21a4a8b3c64322cd48f6328923ca46f00bc91b524f8bfa06c239cc73905ad456e014915aa42719440199212a49b000c0e4524b805e193c18981caa49300b421452478ca200cc217524580fa42ea111c69f0445490e2ec80c90a21490614082bea47f0c240e5523d806610b22afc55f0ab217628ddc477237548ee29887cea473190c24391ba9da700c476951bb805a46ea91bc645060e072a84ac059212948d602b908ea46718f420947e58cda1f92918c721090e1a4a917c4a70d4148b63368692a28b0b341a747e588fa45123e4c055242902363e487e5011948ae32781ca9d873b0c0355229859a0f841a752278b9a15e2912c3bb205d488e09580d0a44300940259214a43f19140e4521d8ba6184a90dc04900cd48663ab853ea42f05ac03352158cde1914909c1e303c2072c80a81c8a42319440e5520f854623c2906c39904b9482e24987210d254826013848900d5481e32881c8a40b09240e45203809205bc0335201804a07128ffc04b00cd47f6026848300d545f6026917ca3f7009c247806aa3f303d48fbc3bd0bca0652270c287016d136e26d85d109c13796360872683cb0a3c33a81e491370a3c44d4de19bc215346f2452d87c60d3a293c52d0a4d47d61ba83fca3e7181c41b8884a3e30b3418a51ef8cf207828f6c2d521f947ae10f862ca3d31d5c3aa842e9d87171403345378a6e10ba6efcec31bbd12c6258885ca3cf0f7420151e58eae14e28f1c5d30a7547862f291caa3bf013403351c987ca0e72331c6630a9647228eed0430f0d476e3fa8fee8c6718cc341484d909a21228ecc6730891475e08f87c8a3ab0fac8e9c5ff036118e607880d0882b18e420a47d18fa202b28e8c027239f190c21551cd8baa185a8e5c3b903293b361ee81aa9bcb15547664de19bc2152c6f251c990ae21d42cd51c7859e03428e2c04b00d5470e33a81e3001e1f9e16980d08fa31f9c3e851858bc2453629d90cf8bae136281ac5d50c2540c6025889c9d8715342a78ec2a04317e40d64dc99c3238742a68dc89da714dc37648e3809a110a46bc04d112d23462ff81b2919f12a404148cd87c240d2465c7070dfe3b4a113c22705b62052460c04900d51cd63d387350f4922fe2ef8192916f174c29e489d8506226e33a81e08fd71fac00048998cf6111a44bc66d088d22561f290ce911b0084033488b808e019a440c669230921fe2f088be90fb1794818487b87ce4082424c46722991ff642487fc9073223441c483d911a222a3ebc83d0fad1fa641e87e88fc720f43f14833910220ca3eac8810fa921de440887690b7230442d4667919a199a413c8cd104d204e4668812906f235c41b481591ae205242ec8e310b920a647188288fa722dc3e944a59196129210ac8cb04290b2e46882ca906b233c41a47c9919e1f22333c89d0ccd187e44d861e90f3226430f4861912e187a42fc8950c3d172e43f85ca90bb21e42e5483990fa172a41bc87b0b95129642f84a4906b2174252483390c212921c7c839071d208641a838e903f20dc1c7481590660e3a165c81f05951f4e41082ca842b205410a40018fa600023e8c7d100011f263e480008fab1f5400047d78fae00028e0c62b0d8d45ae3398440807f00fc8b5513f8b3e44fa81bc3db206d46fe33790aaa37b0ecc3d6508380aa420a8c9c6772325429e02a90a689a7014426950d187ca4342834c05920d146ee267842aa3730e6c1cc834ca36f141c2ba4261824e003a12dc25b072a0982827c77b0f4516762be904f0b3946d60268448a3671bd4341514d803a45328d8c00d013946be3398444a35b1a6c36251ab8586404c162501587c24052408c83d102146a625484dca34f009c2468352a34b053400680b6a34717ec85751a1810202da8cfc6710d3618b28cec067000a02da841c34921050cfe19f919b8cf2077a365c5e50d95158e33b856290cf235c433514d8c6a45328ccd0d70bb241ae06685108a6b0164835452b8a6a14aa21ac6590869465e19e9060a32b01f42ec51638cf2458a2b4c56f0ad1149e29385d8a327015c2b98446916b1a54449c6d90c3e22d44688892a323178429e518f8cda46360268444a16f17ac85b518b8cba462634a91878ed2459446451858e2e1a4a454c8d11151122e321848aa30717dc30b448b8a62122a418c8e310620e3a8c0c3df080545fe31586eaa2ef05d48bb517d8cda120c222517b8ef60d428bcc16b00d9150e01180668a7f14fc2e78542a2ef008c03651758ef615ea8b9c5e3032545c631186eaa2df175c2ea8574a2db0e6c1494873872a0a4a182c3d90696)) (q (ReplayFast.packedGroup 6 0x505610d86a0a40b00ac902528d877a4a32a09c1230be20682a08c5d709ad503e35587aea81b03f429f540b883214faa04c36b07f1501e316940303b20d32a02c39b04bd45963a29164a8071dbc3bc862c8a5b0b342965401877a06529ffc3bb056e06fc10b8258a7fb1b74370862ca7af124c8e25371874e4dc2426c46710991b2e00286caa71b1d5c9c653578c9a4d5a973c3d525cd4f262f193d6a36717a49e446578cae46ca99dc5072675067e2f8819e9ff717cc7fd529587564a52918c64324614dde1d79376a7cf17cc9f3528187a24a029e2c5bd27894efe1d9818aa46701349df5167803e48ca8acc66d22cd10562349158803b007420a525d80924972946c5e325194fee1ee9118a7f3408c86d53f787720fea29bc64d0a6d481e0199206a3a3123c8e8489980b2226288fc033223d467e1ef8407233e1f0a9fac3dd26bd4fce2748608a7e317e42db8614a7df0fd48129376a7db06540cb807b20ed4fae0808198a71b0b34081938ca7d317cc46988df1ffa23843f081a3262e09b484e53e787ae1ee2959c3b30fea400c0c492b323794f9606d93e387660622940c5ef25014f862eb80850a82034c0c353df8ede1de49ba51378bee44da9eec5dd09ee18429abc4270bca4d5a9edc5f31ffa23840d0832b0f714f662f58606a7af040c3ab853ca5a70efc96953d58eea0d3a9e9c5e90c0d4f4637180a4a79f0d7c1fc40e580e6005407253cd8be204640d053cb8c0e42ce85987b8a793160c80e53c78bfe0fac3e153c58b9a174c96bc75725ad4f0e09783e306954aae14a829900f64aaa9e0c3e90dc61f028b4c77122d123461f585ff014a1f0c36f916889a30fac4684339898e13442ec433786720e2419b53bf88fe4e8229bc0310a6d46ce31891b2a31f123c8c753bd809203140b5814ca427012c33c9212a777000c222537d8c7e4df29dcc05121f54e162439384a76f4edc47a80db121d4ede07180dd11d941b683687aea76b0dcc1bf814a84ab00ac12a53b380664e9a9d8c71d0cde4e4a12ac64b04aa07229d7c78d0af14eb638e863f24594eae33886eaa753189c36353a784964c4291fc64f247d4e9639084fca74724ec045896ca7430084035539f850e02e29cec5b909394e6e2f981a2a7330ecc3d753979ffe0fd2854c05921514e5642083f08fd7251404589a281cb1fac07253938c7e1a4a9c0c649004e12249c05391804605f2387c69b0e1d4e3e9c79391127e0a944c8539185460aac4a6538f9272258c1588954a71b0dcc18c538b811624e29c4c03122514e1e34d90f0a70b19249c05383837a095a9c0c4cd08554dfe3378692a6fb1c6c3494413a0a6104a9bdc5ed070d4de61e483f4833f04640cf53778116062a9bac6b70d7a18b29b9c6490c8e14e29b8d0270f5d4dbe2fe877b028615e2421c82d10854db634e85d8a6d7178c04085d8a433041490c5369827605040075367843a0a629b2c3e30bfa050c0d7536387c604bc0d553618bfa04c40d6535f8bfa04c40d7535da0be181a9add05f0c114d66343843b09294d5e3268ed3085a4d5604b8198a6a7175c2ea8578870f068c11ed0790c0d08e611e838704714cee2d2933aa6a3140426d534f9f22349c2298fa6a69b11942318d3ca6973e4c68b84711f31156e2ad85d8a69303d418d534799963b440fc8e9ea68b191c36393438c561d6a1c6c64f03990bce1c682f2a6830fa414dc7730bf61f0a14bc29b07320a5a99fc0f722e54c4e1de9312a67b4a8c86353358dc64cd299dc0f70a754ce609a8180a66f17dc99ac3e90f894cce2ef900ea6633fcc3dc46138bea16ac309532f87be4c7a996c3df07f94cae28780d0a6530f6c15f5327804601aa992c3db26470e0498053218b9e15e298fc3b506f6100298ec05103b94c6e045823a90d321a446c53198da24c5e1eb85f30f750bbe41382eea62b0f7c200531381ea0642988c64b03914bee3c387a4a567034c959527f875e49fc3a587fd11be4bea987c0c9261b1cec288530b876a1002845c0a721154c261be8400838f192c0e353078eea1f0a982c81510560cc2981c3b9253149e62ed9278a6030ee420052ff87b60ae420152fd84260a9411d52fb8d661ec297cc74b25a14bde3718532a22f170c30c486990d2148243cc1d7222d1f563ea8878a5eb1afc35c862ca5e70f2c3dc52f186ca23528fac3d923e94bbe1d6874b0f594bb636890bca5d70aec8c052e986ca0acc1f952e78da21eea972c2cd06314b8e80887aca5c3192421652df9072237296ed0230f594b6e3ae811306a14b6680887aea5af03f429e52d38bbe4b4a96ac5f70c294b4e83e81950052023c073800ea5a30eb482387aca59f20b440152cd8c9a10aa965c67503bd4b262fb8612a58f142c06852c583d63ba2435c7fd10d54b0e1c083fca583097495d8256a57f0f7c1db92bd8702100295dc64b03954ae61d992b78d461eba942c3b7056a4a1295ac5070aed4ace3a18318a5630aec95452af8bea16ac30a5035a06a1372956c0fd06314aae028800e8f531aac3d452a9870201c2953c5c3254b13f430c52a391ba20f430152a1860e00bc0e5529f80ae42028eec67123b94a761ec837707f94a6e2fc86eea20f1d9c1649106a5330f641bb84009ff70f5c3dc8ffb03454a5e33b8440a52b03640c45047a08e0bc2949c5070a714a461fe839904b1) (q (ReplayFast.packedGroup 6 0x2c402481aaab4303d492a9312ab3f174c0d9545d8ce25174007559d843a0244467559b8c8a190418d55998d9a029c14b55978b42141cacac41920e104fe09f8878ab27191c36341c381fe070c18d5591a9961eeaac7c3bd2852040c92a558da59e0cc2ac5c3152aca0722ac4c04721f553562e294d48f7b1d9c3de5587859a1d543a89406ab0b141c2d095838bc2106429c421191c20844366931684230f3c7fe88e127360cb4053883104220a62ac0c13f0272003aabfd57700aa0a4aabec3cf294555ee2f09550865b0f442f993e7065a0682abcc02900560c6aabbc299052655d633a81e2a133178484c557387d65252ab8c003016d088e03f8222aadf2234010800901394d562f283bd26a955b628785d8aad70e8c1fb55699006559e3f88168a8c34a341de85e523f221f43659461280153ae1f194eaa2271d5c88955618eae178cab05255aaca495418a54d38e86534a934c5f307ae3ff44709268a60f0f949835565862a193c18c55638eba15faa0cc2cd283155860819550aabf1aac3d8555d862e192ca39555b9032236c3d8555989ea1c8aaabc8e127cd55561e583f6aaa7013c0a355518b464012aa7c5c50d221e9aaa6c7170f4d552e80891bcaa930f740d855478bc2135aaa2c5fd028606caaa1c7df11d152f6a5e834eaa83335465f820319bd1ade36d86b6aa1f543c6568e2903f2394a962c18302f216c40a84ea9822605a274ad02507e933061d2818a915722ac75492c519e522ae66081f9040a3a52451c8ab114554fe1d2953d81b60622a9dc1ed1c5154e60ed829caa6f011c0258292aa6b04cc43c552187760bdca904cc1998207b466954ed877606f4a76553387ba1002a98c5d5011e020aa97c207041607c47794cd783de335aa96c50d0eda1d44a3a552b839e38da651c7670236328a8a0c3d70be6450498b43299c6e0ca472c55298b6215eaa93c4511a315496166834aaa47102c7cb5503810a540aa90c2450739547e0d7804f036154761dd80ff012a0642a8dc067111a008c0c8551991a6238494055178ba606baa8ac02100d1539ea738ce6a97b19e4a5e5111808e444290dd1492435544e2f883d72502048c8a05511aa2208040fa8e12aa2332a4653c1e9194d543ea8781f703ea32daa87ce31041a32a273fce7f1d021bd473e550d85fa0e72a85c8290fe54676023919caa1316c483455079dee339c1008ea2aa0b080c70955038fbe4efaa80c3bb037a03fc18a54ff839e0d8c66a54fd859a1dd41a654fb80920532a7cc02104ad53de965919b0f8153d6003814ca91f17fca4754f38096078a7a6cf4d1e921bd47a554f18eea4f1aa77c5171ec14ffe2f792e68d7f1afc9ff54ed812a095a80ec587203953ae3bd8143069d50a62f19428a9d312f43d75069a33641a40ee80550af5539e66881ed1a7953961e2836107e9538e1678316a9c30e9c3d654df8eba4f9aa6ec0bb1d1d1ade35b922ea9b7481c18d54d98eae03f418d54d78ce21e1aa6ac6910939234605286db11a1534e0da8316a10f0fac2ff9086a9a30e6412f54cf8b9e15daa66c047009e05eaa65d42111d55326830857aa98f04d421e857aa4d34f9c93481a0a98b173c2eb84dea98721041fb54b7879652da845d31721164e6aa60c3e90bfe029414381b0a97f40fc9df5485856e5212a5ec05103c14b8e97183f6a977086c1ce54b9877606fc3aa8316a96f234c46f94b5a7b65082a38c69128e109860968260a967011c035542f813650baa58d489031152be3ae93c6a95b06fc3aa831aa9570af439454a9824e4b1aa53c7250e561b0427d54a59ffe0682460c183118205f22d2c5a50a0e44e2a51c2c7106152861679012a9330ecca4c8188a93f1a3c3aa87a2a8ef02c4a3b549d837a03e418d535581fe4d52a4dc1cf1c51526681f91bca92f06f487f5495836201eca22549387761afc0df825ea92317fc377548f873a06c403f9444a91b03b407f800ea1e30f941668691217214cc3ba94670db643c41a6548ba40e0c52a44d02507ed521e20c84daa2270ef48895485a7821dc4371853307d2085ca2f51d389525112843d08700a2474aa41c35f07e145c63109170a90319d4a3fc05503c151f61ce821b0dd546969e38775234951ee05a829ca8f30e6c1ca8316a8ef02bc007547585a21d02a39c317063200bc0e450b985a21d4485c54718b8a1e8aa37d0830539468e3b991a2a8db0b3c007546b897639eaa34ce8904063892a33c7550f3d51962dc87a6a8c7178420c94110a7150be2f281988f0703f4a17477f8f061dfaa30c0ed001d517e14a94550531517610e829ca8a70654a298196a8b747ac1ce54598056487aa2bc05122c5515602881e2a8a700a40505451832e0654014910ea89f40941fc544d85a20e72a02d4050639512e1ce9449843618b2a23d397219951160d781b1009e02daa21cfff07e15106016842ea34b17fc1f593c7035e06c43b9804f234950fe006814ca87b1cec316543b89fe39ea8dac49f236a1252a1cd2d907f150de1608e48a86b106426b5433858a3922a18d3c727560292a17c4190b7614faa16c2f7073950ae2ff83eb0f8d50a60818198a84f1b9c316477f8efe18b29f6c5e327d9509610d922ea81716e4a055423878a409aa10c7e107e9507e2f881a2a83b0efc04d825ca8371b94917541987c60e72a0bc11302f9) (ReplayFast.packedGroup 6 0x3dcab5cc6410c8a0c5ab5bd68913113c1e0f8820b1e0d5aa6b548428ad6b190c21656b3957216444ec4c1dad6628842c58c1cad6716442c18a22ad630f2c97156afa48e0c5ab56c94f12ca0a8c4c95405806650129f7c3af27dd5aae477859112614f2e2f593caad530ef407f802d032154bea9796a903e6082466a56a9aa5e337c0f78d02ad4f0ef4a36948d06315a962f284d6ad470e9c9bc56a1822608f2b4fd093063518e61678638ad3b192c46b5223859e488ab4dc3c907ed5a66903854092bf254ca09895ead0f0c1cb43569792420ab4494553baa76385a189d2070a760c4c29c5695930e0a9c4ab569386360c641dd81c8a8970eeca2556918fea4ddab47cfa51f72117c69255418c92109aa20c649288150b61ab83f4a393013483cc02500d53bce83c81a0847b17b411e81a09d8f0094a594303860650b2757c2cd23913a6e74d8ec71d5e07b410295409d8f3a6c10681f72a813abe66181f91d2d3a6e74d8eaf03d20804aa04eaf9de607ac6814e9b9d5e3a740fa8cc8998f3b1c66381ed040a3372663ccc703f23a6a763cec71a5e07ac7835405877600b4018940495b359dc56c568d87360e5418e4ee9ad1a3b8c774820d19a55a36b468cf303ee33a2b46c1f903ea3c92b45c6290a215a264ac82a3128559c6b3a9670ad0f424c184853ead0b51b41ce5683907a1822b38d67112a95a06027804702fd59fe3a192e3874e4b8ab3ec923054e24a256ccad905422b1a753d003218d35666ac82331d4d59ee2f683c90c1241e40d15679a72e068ab3bc2a7055a2b021c3c5ed07920e1ab3ac2a7055a24e2b39c591133150fe004943eace30a8449f55bf8016000c087426f87a609ba97ec74f2b7d205e97e881725cd09d61508274aaa7554c0d94275842609d2b37d207038e44c426d566d8b7a41d40c1509ba1365892b35d2e72072503a137cffd105220c40ce826f066159a681c87aea687191c9a186c4accf04cc0eb8350accb44c49378190acc703dc0cc533b8bc64ceab30c5e3032d597e0278148839b447c0e6864b09ad554e8a9839c816702ccaa9510d84464432b2ec00d2c99596e04a80f3032159361f594f1053605328a9c3452c99426e9e383b92a660fac2ff81af0682547c8ea80a52c9a0e74111915303220a6c84d5571800a55c2b2cc16f035d559e1ef9566acaf001400180b4acab5704a7d5653804a019a059c00d001602caa1ed43d0bb159460f48e1aac9f126c280564d8196442ab25d4c125514b3e16483cf259d5926323875aac6b17940799634908f211c9405647874e0d6497788d5a0222352b22c7572559590e09180dea85f0efca1755e9876e0f6c15a95e8ac8307e477753eb8bc60efc04a93eaac7f43ecabb563d83da349a3dec3d10f79526e1ad949aac7717f48a755eb87c257aab1cc1b71c494ca69948400ac6f13fc70d55c38592570ab1ac097032558ce097817cac630e841fb562f874e1eba25dc4bb1861411e82390daac531db4b14562d8eda14342ba562b8eda1ddc97a56298eee4dd2132c2650661474e2ea91d2ac4f084c1d48814ac4b0ee48f3541d8d825072178c35d05e1588e82e881505c208daa27c77b0b461e82421c367289e4a52199c2c9078a573c4218332a8870d64a2155d7abae0622b10c4a7275558762f084df2c3a1372ae1c3ab2b86574ab0fc00d001602daaeec7732bb9587620c8500ac370edc94c433586ba0cd2826d04d252958661d580d92b924a523c2c78522a1585e0148106ac2b026412b56138e7e143c16b561181a60bb2ac8c3cb2b21583e23f8068ac1b57fc3dd560b8a0239eab04c00d000e027a845cffd11c2422ab03c74b01ba4b423dec5ef0f791fde0c491bd01a61fdab02c3ad281d580eae9903f25dd57fe1d995feac030d9c74a9294abff239447595fd851a5082afdc5b12bf31dec3d255f7a1461e92961c3dd2585570e07195c2abeb046c06f55f385a60d3aaeec5a3229d559e1db8402aa8b04640b44821845620c2177c2ef104152f61ca93b8a2b70e4c1a7510587c6551216fc0292362456a11ac2df04691fde3a195508faf559c3fb428d87665772111c28d04450c16097830481bf0f443b391052501035606a80df0fad4f0e9b1812f297a4f0aaf8c645039557be16a90fd8e9e43f28dcc279237157b601281caabd73ff447092690736422aaf4c217207a2394400908aabcf1b447c155e58ef604dc8bd90a92a51578e37b87aea90f13d4a4355e1ab2a175c86955df8e861e82aeec7f520060624aedc2e9237957663a9874f284d575e17591bcabab1d4c3d355d38756038c0c455d181c64be2ae7c3c507e940f61d987f5200640f2845c3d72115504e1e79412a07b4efc81e87aeab9b19ac3c355cb8fea0622908c033242157263fb882705d94b3e09185f1066a4b3c0d055c7857243daae2c047016d570e82682f0ab83001c0058066ab7f1d4c31655bd84ba0964015922aaa7754ec72955bb8baa06c2aabd557107d509e3729426a9eb56c4a7a80a0ab730e8c11d55b780060422adad0d52b1556ce18c802f062d4ee614c93b9052956c60048003014156be2f983d703414f6e1eb93daab5b00848e2539b87ae4e6aad2d1d507ce569420155ab884a0414838551b87ce546aad4c5e109be175c2a055a786d63962ad2c2870149568e01384daab430ef4ad0551baa36)))) (q (q (ReplayFast.packedGroup 6 0x1e1a1b6c7890f221914429868f00de5cb43a5836c90a71e44322863f00e2105415a83b7006a4a648cd4415882a1e243c886452e5d20be4cf84e513511f8eb988fe6882b00441b6868b0c7e19144a68411836e3b721b6c68b002225ca030d6e1274100d601a8ccb1a0a07a46704035806a08040fa8e9e806b3ac40f58ef48027081c1008eaa802318fc322868f0f220044ba38d3f00de1e4403887910c8a18fc00897471a7e269cba08f1680231e44322863f0f1e19ac3c4862f0c4a1a3c34586432e7e269c31189570d5a252494882b502a612bc1f7929300225d440098eb51a12007c8b381eb10a600d477b401380263c648b382012336213c6a18321105e0b9c1b6401399a23b8420a801303ea214c75180358fc6078401a80608023269c3c7866b0f121e4431786250c461a3c322868b0c7e190cb9f89570d5a25249489293056a0edc35284af2e5a5d04ba98f191d463b8428b97370822105cb92801123f95cde0a983ef1096213c41797370e8e0d6cba787caae6f25440e7836c9e33007c0f497371e32202428b8851082d5d4e75a8f851dee007c28b84171096214c3ec81bb0e8e1f2c0e9974f83a24a644a95737837607a41738f18ae575c9478081e91ed1579e1db85dd257a5cdcb9552938c8619143c88ebb1ec207a41008efb2e82345a4a4c6ad05be2504356894b0b12163c4a450b38bd642ca829c53f27ee03ec9a896e100d525264a39293129126762f0853892af1ab40378957133a5cd44784a2d803e145c173974e933b1ab44a0495780de1ab4948975312ae2674b3992931205255e94882b5095e5cdc3758a2d20a6059c4ab95e713415d4e15a806f2ea35d4423497399d7608047b049a7ae7e190c34586450d1e18bc3c887890f1e269cb9c50539a2e33446848d43003e145c208836920a55d4668b8cd11a12113c0f48d232152339a4d3c6ad0d564a9428189a72e9a3f2670d8f931f923c5400f85172e9f414c20b574d89d6265278ace1b1f920b9c7b84dc58a2e146478a8dc52e93008c8e24f159efe07a478a57398f221914347863f2e923c5c3c886450c7e1a3cba397391a7d5d2e02581e09e2f3e0476e81e91e2d5d26ba3806f1a7d5d1e76e82011f015d1644c877b20c1167628b859cae7f191434787910f1e5cfc037973d9ef25cf476757438c8a1e443c78f791d9e07ec10081e91a6a3c2c7a897418cd6012c8f786430c7e1a2c322868f0c4a1e443c4878f2b5a0ad426d82df0a015cfe32287910f1e3de476781e91e165cecb9ec2011a695cee34787912e731e3c9c8d08327224712b99cecf04023de2adbc00b2b6d0b7e2ee92a9057e5c9cb9692870c2a0f6cb9985d52646137cb7082df2742060a948c3b725215cae1ec972aae6f0edc1ef90bf07fe0ad43755735ae6a059c2348f60ae6b345c684844f02be348c8c98ca4ae674b5494c8786ae633f5c28b8f9eae5f0ed4b698400ae5b5b4c98f57278bb65c9ab95d2870f0d5ca62ee85610c215c9e29c85d30c294a4e2f09292ae4b3b142278ebaa7f30e8415886ad27f15c8e08b83cf047940162ed859f20095c861c0954eae3f001400180652cd9457e9f1915f03415c7694a915f279957d616495f4ae370ac4ab557198bd60e9c1e586091106221444788e120061f8497987ad07ea1d743a183570f454ab6166837125595c5e1f385ff23aa5c560d7812728ed5c4e1d382b10d5a4b64ab5571187d21f02b87c66d088121a6977874b10d15c361d58188834b0f5c0d248c987aa4f2a3b4c8c90ed15c2e3f083f8860b0dd418254fd86e653f2878c37321e15c261dc9532a95303aca54541b843e506a9c6c3bd27194fc62ed93f0a4d717cc935510787a2441ab83c3bd291a51b418e4c01ae0e30042c88a1aae0f16542c78a2096f70f445bd5223874a488ab82c77b0ae95c0e86393e9878e4fa285ac5eb216a181a5c3c3cb078e0f145c357019a1e118c69756ff87621eb2b7ec3af0315550eaa18feeadf752dc86356f9a18e29aaa6cc37f29b1488e74a818a9de303a49114cd799ae3bc40f88cfa99af081c66b56f78bd617b42f48b2aadeb07bc65456f38a62551a217c64d085d5bc68668984addf17ac2f68936addb17b487156eba07e431ab74c3c927995b9e02a91089ff34acc9df839b1ff15b96863893e92bf257c49156e380ae111ab70c00900060272779cef30c115b0e93488d2a88327fc2ca8b5c933700b421544d589aa5102481c90311f6162c4cd5673ad8659cab6fd0830ae95b7610281eb1e05088611086a09ee73dcc7a48cf1041a3c8ab6dc7552db55016a028428adb706fc3294f07ad8a3c1ab63c5eb21893c1e68796c71a5d33767838d2f03e63372b4fd69f0a815b662eb85d10a795b5e1d78188ad075a0c47450b3a1661822b6ac2ad129d5b4e1cb8391062d5b460068007014104260648108a92f0eec12c949704b95b3e1e590b6ad9b55e487f49038b2a240a87bc3b521ed01fe03f839cad970e6c166945e859f001c16780f12b1550a61de94288c73142c31c56419956590472156c988d63e3ab39d67311f554bea4681949dd354bc77456c5ad8a3e542298facad8f114468d56c588be11ac7c45555874e5552b61c5952d83163c48056bfaaf2443a481c5891205488e2879222ad7b431c49056bba126109c3e7864d06353dce7b98207041234ba7b9cd010416) (ReplayFast.packedGroup 6 0x33346e281e90ef641846714a07a64e012c0268eff03d23b024a4c5dd250d063625d87890f221914008878f0cd61a2c2be818d059a5b4c76781fb15010636767973d03d253cc785406d831a113c234878f0f121e4434786450d16190c00884bb0afa01b41af894917ea536450349498f121e44347864509760c6c3bd82cd062e252432186452e565d24691418d8f1e1e243c8868f0c8a1a2c31f8643002212ec2be806d074e0c6c069875d16b64d24a6c8ab706be2fd43bd8775059a319463394b90bde2dbc75c8fd725e608cc47287f503192d6e3c787890f221a3c322868b0c86004425d857d00da5b4c1af8a07059a52e41b589fd055a2a068d58f50940f0dac50b406dada63084a6c9219144e017c1b18bd30ef6309c2c68d3500da012402595248afb213c3c487910c861e3c347868b00223de4602857d187e255ea778f84909f1e4434786430f1e3aca2bec78f0c8612ec90c87890f22191418d810329b21a3c3458f790cd63d841d3831b01a6213c551857d2b9e40949f1457d8afa2f7c3bd8c42909f113c2348f691a120134036457d8afa213c3ba8bdf0b1a285a427cc490b1a29422bec5450c4a1d743d983cb0bde1e1c97982cd11d652e418b87e112920fcc7b482ad089e2d6a25dc78f0f121a2c321801109762eb42be884f0a7e034c3ae836b06be281c5d380f70ef61dd45408bc5178e214e2f7954325e5213e3c787890c8615f44d3868b0d1e12ec5d987910c7e3de47b08461089e11a47c08f711ed2328468492331772178426f457d8d1612ec0088bad0f1e1e4434786450c862f0c2be884f29de3de2427cbc317660d7c5d3877b178a16147cb8ecf2e6614740f48d351b825d24785457d8d161a3c25d8bb300222eb43c787890afa0d7c5d3877b12ae2f122bec68b0d1e12ec6df8bb289771e3c3c487910d1e1914345863f0c8600444298c0506ca12ec61f874b1f0912ee1b28f85134e144c1b28f791862311c25d8eb5037215f4427887518561d7476e85970bd65a0c9794c2b8a7e034c615858b0bd228cc07b8aa326b63fba623c3651f0130aeb938c4690a71e3c3c487910d1618fc321801110a63b2c61587910c8a190c3c7868f186219ac76d878f0d1600441ad82e717a61dec75c4c319ec20b9c75d4c2b98620d6c5e9877b184e3f6c2c49727185530c64d38f7918623d7c607844f08d21784aa38f671a0e48cc26f4ecb8f1e1e44347864306ca3ace7bc866b1d663d8275cc6430c8a3b3c75d972508d2120c6684dbf8c861e443c48f5f0f1e1e447bc844f08d23ae24abc5851fb5214e3c787890f221a3c322868b0c86004433589571df230843a5885306b62f4c3bd8c270b0a3b2c0f482e52e7a3c2cba48dbe90a73de422784691ece46344294ef98f1e1e243c8868b0c86004434789570cd60d9476dcf791d67113c2348eb29d731e243c8868f0cd63d9c8c68d069d6734248c68f6892af255c6108d5f86ca3d82650c4bf1a123dc47b492331ac130c67bf8f751ebe11842278469097e3dbc7b38d072466357a4abc74b1f2e3d7c2c2836506b6309c3bd8bd292930e441c9919311320d2a429ccfb0a2e341a1b6cf01089e3bea16fc0d30a7d00461b6878f0cd61e243c886250c461a3c322868b0c7e190c0088853186201bc4a497430b1e0b7c4de494990a60db43c787890f221a3c322868b0c86004461889491942102c4ab4ca180de3ae47af81e927223be24abc9490f121e44322878f0cd61894311868f0d16190c0088853186201bc1b689571ef23b3c0f4973b1e15255e037972d1772163c2c289bd18b2255c3bd8b6117ce06dc1ad8eb292931e243c886450f1e1a3c34586430022214c618806f2e5a1d2c4b9436d8f1e1e243c8868f0c8a1a2c321801110a630c4037836d2e5a1d2c5d9436d8f1e19ac3c487910c4a188c34786450d1618fc321801106da214c618806f2e5a2ecc4a489bd19425d0c281882f1f7932862c18c431f0a1dec1ad8bde929330c4037894905bf255c16f4c31ae7a3adc28b8c3119423b841008f849943334468381e919c6420c650815f030228ca618c517089e11a468f8cd11a0e07a48428ce2929330c43598b5b076e5cbc94c8bb317be1d2c1ad8e5690a70044321863f0d16191434787910f121e3c42989488977138caa3846109753adeb9c8d1692935cf44dc853f134e034c4a494d927ee5c9c4de8eb717662a8c1d681890fea221476d86090bd617a476ecc490ee6310a76dc4e32a8e20ba75bc9492e4e26f40c0919321063adc6e28cd10a0e14e42f08503105e336c0f48cfe9d6f11a422e8f5904023ada6e2cdc519a207a46844dc5aa0e345c44c844f1a4525264a48edb2e6a29342c48dc49db728cc621858b1b8b5c9c4de49498a0e14e42ed85e1137a140c417899f1f7e1654482485386da0044321863f0d16191434786230c4a1e443c4866b0f1e214c03789bd12ae5c9c16f894898ab0ee4b3049a78bae174429c494996de1acc62a485380221a2c4dc868f00de18041b680110c8618fc34587890f1e25241db905313521acc4a64415aa6601c41db82be86db00443458415076e214c4a4836d1371255e03795e7254d2526347806f0c8618943c887890cd61e3c29f80fb02d647f44a492b50a0e173429c436d90a61e3c3c487910d1e191431f864306da3f5476d8dc51f392526200929907be)) (q (ReplayFast.packedGroup 6 0x134e269846f08d23e4a269cf9708ca3efa209c78f0cd61e2401f806d002e12ec2098d351f5e42540fa8f0a8827112c01f878f0cd61e2403680170976104c23784d3007e10b421585e100da13c4260862f040e3d02317c569252d13c61038f4689a719ac03692311f5642540fa8f04882700fc216842b0bc219ac0368d23212a339c2699231275a104c1708ca689a74254673806d03de33e225dc44b0d261bcc107842d0856144c25784bb08aa11746a18d2d24724e14918871518e634fc67c8d41046218dc34a86b5115a231c0fd8cd12be2072416c83bb0e9a097439794488977083c69a84591f7e48c41038f50841f083c69a84531f2d083e227845d1a2d005e3c78017041e3a1c2278e66808301047cb844d1f7d010621884550081105eb928ece86db07a40fd836d1dcd083e335844b231a39c200bc44b002e083c20b4439894e137220bc03f085610b4335869300da47f48e2806f1e02105c80381e90871105e03685e10cd61e3c36081e903de10e47a095f12462105a107c0170896083c0364439a31e3b12107d1fd238a3c040f481ef1d8a0b847a04017802e083c22a92391cf5083e3c78e86802f112c01f842b095e10b42f0805b0cd61a4c379806d0f121e3c3ae867f08723f6c6b384bb1f7e134c14f88810e3a3f6426e8fd70cbe1a5425386370c5e1ad445388af116222cc43287d90db21b5c27883d50bd61ee44738813002e083c0e7940312f9005e00b82e7037518be1128233200e3b3a269c78f00da10e47a881ef03f63c2c9108ece8977482c9eb8f5103de3c2a21cc44b007e10ac216866b0d261e443c4878f08aa10e48e2806f296639ec90593810e2a130414b84bb01fa072c038825b2ce2392225dc5e1232255442e98509287a48bc1cd839906961f143c34439809247ea20bc4dd0bae4b5a209c03f0cd6137494b84a7064f1db431642e18492481a120c24928b10116332804480db1e4472c40419f26113c7d5403f8022190c322868f0f2219ac3c78241007e3adcb9e8469089e3714668877b03d2541c691805903c500fe3c787890c7e190c01f8f97048201b4322862f0cd63b3c7ed8fd703f607a400f82e70d561a943568f511e1606ec81894f3100e20247ec877b10a2120c20b8faf0e8a197c3e5403f848201b432186450d1e18bc3c887890cd60b84356803f1f463aec61881fb03d23cdc77d84d32b5a40c484194f31aee358c7d08e050ef600ec00b848303763e34403854d0cbe215421c403f80da0b8435686ab0482004432186450d1e18bc3c887890cd61e3c230844f1f92104c3bd94f32e563c647519193009a48cc3f291af007e35546b98de700823b7c00c832704e6198420b880d03a9104e227862f09063ae45168fb685c30044321863f0c8a1e443358f9f1e2e113c02581e31f6a1dec2414241909e00420e9c2eb1b5106e6a888e171c5207ac656403f9d763b8428b8ece802301b400886430c7e1914347862f0f221e24335878f0cfe12ec5ff81b9007e104c1af8ba0807f1e243c8868f0c8a18fc321801100da2ffc1d3862f0eba0d9401f8f611f0a3e0475a83cb0e8e1aac35292e922ce20fc42588e10f961b3c3db403f837201b433587890f221a3c322863f0c8600445ff862f05660d947968f611f0a3e0475a87470d561a948b3884b10aa1f2c01f8ef703a609042a287f8807f5154830919b1aea3da4141803f1f0509060f586651a12120c7b441b980da1e3c33587890f221a3c322868b0c7e190c008867f09762ffc3ba81b907c62ebc17082b306ca3cb47bc8f851f023ad44ab86ab0d5a0bac6208c3316ba36bc4d385e109be14e40148241049a0b0c2e980c928ee554a170c67f0eba1e243c8862f0d1e191431f864300da1e3c335801109762ffc5d783a707960d949748f611f0a3e0475a883f0e8e1aac35288e122ce1edc42586cf0f9506e63ba877b00da1e3c33587890f221a3c322863f0c86004433f84bb17fe1d740dc8bb510a62ec20dcc68f0eea1dec19087890f22191431f8643002201b45ff83a70eba281c3fc8b1105660d941e485f107f23d847c28f811d6a20fc42086ab03720b847fe9167102a06840d1884b00ee04848eb4a07874e0f2c503885314622c341b594cb27cd281e89983cb01a6281c07b885318761d2c15992e2940f0f2c4298aa105661f72429c2b3031912ee5ff82d90c5e1d7425d841306be0dac506877b0eea0b345188a3529720c5c1e585ef13e60ef43dc86ad139a23942bed0032731104e7b08f811d6a1aac356801f082512ee159831b01a65b4c9a494d909760f142be87dd874e52c22beca9f06be255c7bc44bb897615f43ee86ad10a629b454282cd2971214e7f787f510822214aaa8c350fc61fe63fc877b0eea31123fccbdb0ee62f823f1c58327a51f761d387af0fc6237454f870b8fbe3fba2becbdd187a0b343f194b90d5a2d6225dc4bb0ef62f6225dc4bb17b61dd41668c4529720f2cb898b56897712ec3ba85f7150a1f1436693e3074e1fe43fe87dd11be1c2ca0784e32e522f5a25dc6250eba1e1c16694b9031a2d7462086ad0fc506361e585ef26625552036c0110d16191434787910f121d7425d831b01a615f40368c0506d60d7c5198bdf26921dec3ba8aa31886214c624406d8c86399c2be87910c8a1e2425d831b0d1e190c036818d089e11a428b8a071a3e) (q (ReplayFast.packedGroup 6 0x12cc277883510c542963ba90a4a36f0e9c159969a81cb4f8c07293bea03f0fac80f48b78bea46da187d27d0b6a22da128c02b04a20c3c1c651ef888a189c25651db8bf61dcc3df47cb8f961d328ebc373213d46ae97084dd08513d7e2f58f5ea31f14144345179804e10a28b3d1ef069e0772753c3592b9d198e33794f2807300e422e866297173a9c42048ad915a2e2a76dc3671db5451e283859f0a7144ce1cd83950629433e3358d8b807e1a4a11cc1b7047130966e58cad183b05546c54a25983a289260fc007228d289660f8c250b0e2892860d641195232dc0f88e309953082c0f98ca8a12b1734807507986e248a2829c29f06ae57aa31ec2b3279d007e31e801f0fa941461d092e8a07f0f8c09783712289409e1669268a02f347c41f4fe78eba46ca7edc3a717674f6444787e117653f661e585eb1db93f5e9ec90c11f3d3f568ed88849f930e847e44d1f9ffa23847f68d1f25e53f261b383f49f6f0dcc9344fb5874e44ba7d1c387225e09b485a4fa18bee1efa7cfc3a517693e761f287c499eb0f6467a4f8586de427a7c1c5eb25cd1b3e1ea86ce9f030f7436b4f27875e54f267ac36f2289004e0098eab1d62081c6654013802634140fe8f268027004c0fd8cf49eff0f5c9e64d3f9a7e38927bac6910f493dbe99480709ed30f7c3e04f67877247d27afc7db0f5d3a9622b84711a153a5e28280dd10d1337e0fe81e703fe337a661ce971d4a07c46614f4f85764a2a796c375206d3c6608681989a87350c94a4f178c0213ea77dcd171df6348a782d669262d3bfe1e4971a9df7114469e4ef987ae42d2779d34d26953b861d7823103153b7e1dc83fc9b0305846c04edd874e430a76dd6e91ffe4de2765c1191bb53b161d3865e9d830f7c991482f905e13a4ba64ebb88be343275cc78f278d36be1f48dae9d6f43041fa4eb3ad222212751c5cd0a81255e1f5829a9147255c4514e6f9ffa504a732c39526591816302905f252938a62f085409c2f0f4cb8e4e0586c606dc16496189be30f8c09791449bcf1d5c2de940c9bb31c84280486b836e0ab47524521aba621ac2904dcfa5a2237c1c494208e3f137c38f84d89b8b13fc73b4dc1945a364a6dfc2a9115536be37182989ac70ed46b14d9587d64d7a6c6c2cd07ca4f526bbce4d195a117c7294d7587d651126b9c3a725b935ae1d6902325dd359e81281889ac70b341b783189aab0e9ca724d53859a0dbc1ec834a9a9b0f749844d4986fa4c2a6a1d05f0c1535061ea90b49a7f32f40f58e369a3f044c3ae857a9a0f0ed41be931499cf221480192ee99af0f94a7e4cd18bd64bca653c5551bf1328615a905098e71d6c3d34b5b96b63cea636c5f50aed22ee1ee924e8fd30dec87b40ad91761fa40564c478bf231162ef861498870f9c9af4c418b9a065261fc3b725d530f61168d6498775b1422e847308d23e2a61cc5fb0bb130de227845b1a2130d62338d1c986716c489d4c318bda0f3c7794c2b88d6549a5d6cbad27c52f761dd92ac97b75bac9bb4bd9856e48923fcc3b50ff12f5e155909c978f0f9c0d74bc5876a0b341b792b297870ed42014bb587960fd25d9c36b07e92ec61d98baf8fea400ca7493be975b40fc9cc4ba78e86034ca4c4ba1810a2d76a5f939896b73d3c2aa8df096b305bca7d4aa187724bfa542c5f90c292a061d89016946328c4519cdcf0a9e39ba518c54d0a963762516ca2d1b1a145c6ca4a2d8a361464732495783fe255a515c5bd0a7d281e0ff81fb1ca5255e45182031e41228e7b581fb1e89195e4518656918f1d5c3d348c38766409c9cc48b388f6238a458c373214122be0249216915b30e43688c36914f19a492b47cb8f96230a440c6950dea1ad2432ca2b0d6627ca2b2c56524c1212e91e84f3248d203627b87150146353440684f7014631b443284f70146212c27b80a303e63522432c4f909ee028c425884f03fe351a429c22f1aa5213e025907890971c646a548138c9a4012406c4f70e321c540518d6b0416352a403d43f28891fe61be95c68fcb13a4355906c8fb31ab435989a88f6f0ee40c8476d8bc2433c2a0472f929a0ab44c843f1a9ce08140fc8e1284df0f241d082c907e209bc41f46d7876e0aec20146cf8da242da330c6c10e51197e1e485ed218918ee1d886ad20d90046008866b0d2515be420884509e31fd4801883d09a710148de44bb81b64f8c82f87e2882f0f7c3e141bb8bf20f740d7401b803618ec0dd44138776404ca3e420f8092008c8bc40418ade4a5a00bc44b007e1e24335878f0d26005c00180410062009c107974503c2078c1b694030e361c5410f922f0d425b64856420f80da005c02080270f2200cc107436d86da104c7d784591f7d104e22e846f1f550db669a8d2d08aa348a107d50703ea329a020c017000619ac225878f041e11140208fab1f1a11847d7420f802e00fc335844b0d2601b43c78721041e00941b69745082e07ec25d436d802e083c01f866b08961a4c39080250f1e000c036841306da105a25dcf511e82113c79b44138cd61112107c66b0896005c001878f041e13c4222865e802f00fc335844b0d261e3c00b841309a61c843c4806d09761e44278865f2e8a198466b8f368cc311a478581f11ea1197e7c684691f5d13c601f866b0d261c840368d2319f24214b7a44d389a6345c69a84611a59) (ReplayFast.packedGroup 6 0x17f495a576f876a43d2bb6c74320065382bb5d4770365563ea148103077a563c1218314a72b0f2c10983a327295da610b839305a60964b7a802b001d5d9ebb38f9908a63ecabb3c46b08be3e32a85cffd11c2577274ad2952a160cd20c3ce95030d540e1d9906ca29b1784a4c91bd01a62374a81914caecb1a4427a849e8b931644977886911ba172441e9506aec7392c72984511c99508e1d3942329c15d86266954087170e2c1158229291352240c5575f87465742baec66b1d2559860078107021a023cb30575b805e57c297cc2c925f15d6610b829ca0670e5c81954ef908a20f441f88e1079617aca7792d8aeaf170c542520b8cd600fc9054245848a0722baac033247d5d4e80f85d72b2932fe0f781fb197d5d4627c8618a68f1dcca1546138bbe184a7ffd3471ffe3c340f58d369fff08140f68ce09fd343347ff8fe8ae9f073c6f6574d9082510e8018a80a6970e84a214ef3a6963bcc7e1846b1a593c4e0f48f12ae933c2c76781eb1a695d1e2fa85a927b95d1695192eeae87160c861574187763abab9fc4f322495cee87785d8ae7317e427b8616a5b73ff447095af25b64f9ab9bc5070b3e15e2b9ad207005e14fab99ce492e6332f40f88e36ae5b178c83b9550adbf4184b6f572ba596466c3df532b8e561a6c396513d8b4e44f21a3c1bd28d90d0e1a3834307391f4601d80730fa1310662081ae81670b4c995407f809e01fc05941a789264e8205bc651254101fe05b81a700fd11ee013804d08f601aab94c76f05aa0d3aaeac03f2ba95c960018442a17701f426290ba802f1e8400b87a6adeb0adc81744cb885610b426584c12dd714942ec56d9800e000c0a6543987620ac4a1c5547aa8e4a52b06c3cb0bd658328e1c1292385228e4518e1a8e17034c38588dcad97491c6d256c78dbe14ca3c2c5fb0f095b162a48836ad5316f429983790eea1b6c36f92fd0f415a761d388011ffa400c41f88832c5e0fdc3828608ab0f0e9441f88411ffa1fd47f68159031134066d581551a010cce1d08332a86b0dccac3501f8bc250d276dc5ff203d35361d08eda986f0ed46a6488188ba30da318c631110130ae2318c2aabeb0d74afa4785826e1e12a58c379296122be01188ae916f167c45b53278bfa4c9a3e3c3e90f8d4c2e003930a9f0b0f647c251478bb6451a6c6c3731b19006e175801a834b17cc0d255ed8c8a57b2a12c6bb2849588e1d496228fef0ecc3fb545d8cf25172a03c3e1280d0cce1ac8332abaf0eacaeb54f5a87e53d2ac3c3e12b0d441e2f79106a80b5504a02552f877a54bab48c3972d954b5e2de92d6ad074a34b54564586fe5912afdc3792bf51d0616a8740acd357ac41f564181ee50bab0cc3df0535581ea4a933eac03142c29d541d842e5072af3d4d9240e379a75bceb70c0d50861ab9420abcb0fa41ce423384664de2aeed39b04da4c5a66ac1e91c49330e164964283cf330c0f381fd19a9510e1e49443282557461e596c6ab73144493855ad8a4a43ba66cccd903da3472accc3792bc955a62c1823c8faf03643eb554b87660d7c1fa55478fea221497f53218b124f4a6a7d3210c21352e14f83f69a8f0f24b89478b8f261e2c18d43298bee4cd2119c83f1ffa2384a93422f86523a4a116c22d1a9e08cc6a3822f1a95404680883892c0d550e2f690ccaa7b552c1fa5527a736566498b55258bd61eeaa88c793278d541e2c8860684d3238441882690f7553f608b8ddaa9f71654b914331839e0cc2a1ac4f5286953be3dd86f70c113b8e6618ce903d63b8a129c50504a50fce46d88df10321f84adc838b07e5539e0d783e7016d40d61c083b91edd387e2ee903487e30fc4a738e3103d6387a06fc11301bd3af67128e5905ca3af29d7c5db0a0e4ebcaa854cba0061fd41d6828d2bae3ad2a5fc2c92ba1404697790111f913af617394989d0b176c2da86109bc328c47358e850aaa374a6efcde11bbe3af2a58c13722f54e5640a9394a8fb17ecaee545589e61862722c067197938860af8cb4845b08cc710822d1c8908ce11982311c290cd61648334a59f0d6496747c78dc61f1aa24d47723a950f64cb84eb13651f663ec8943281b1aac4a653d7948a13a451b4df7a7ae32646fb81611afd4f5e9eb8c8102b636a29ebc15702aa33fa9eac299270e0a4a9d6cc371a154e5ea3b8298813f0024001809e8faf1f5c9f15391a72e06829c4cde7212653629c2c2cd06e20c6288cc3e722314e0608c858b047935d62ff8d74a6b70f249a6c6b325b14cc62e18520a5d70ee42ef926325d60652994c1b12a3e4fb2993c50f027615e2985c00d00165a9a984c7810efa18b297fc58b27a54bae0dd802927f54b661d392d907ed1f6e2f587db25dd4ba61bf817ca5bb17dc20b40ad815a1b626b3c3a51ace3e7a968c7f520061fda949c53d271214e2948cffd1fd9495e2fd87bea49f0f2c919c3a12c0148c61e49569034148962ef9286a0371fd480193e320361eb2910c3cb279514862ef92d484a7038c2904245848a094c1ce50ed80ca018c00744ed8ef604dca94443588ae13b48768434805301ec014881ea43306c490bc391032d47f63138373059a18a43109406a3eb481cb4e84daa26f0c6c431d2072b5120d63ba91368fdb014c22146978d3619cc31642cba1ae14a43ad40c381860c8c16587ed024913be34b80790e0a))))) (q (q (q (ReplayFast.packedGroup 6 0x4d7c1e19361026217f4b2d91c7201e03d498985cf011e0b2c007858100a6558c9e552d786b21d2ca1147c78a0e178496b4781830201342bd477d856e085c2fd83e90dc61f1c3be8781302160d637191a2b06704ac00758319ea23f440f98f0aaa3b04ac073817ca5d3547497453398b5e4ce2c17d0f907394ce600790ed26714ba607a8ef12626023c00781350b624ba20c7c3bf0bc6168c3fd818f032960b604780830ba21feac15c08f2a5d60a61538950a5830efcb18829f258158c6b18898512ca26ecb238974ac6317ac3dc88eb0fc258c44b7513b8b62596c9b081312a524c9c89d80530b9e003c03d87fab04f06040be802329656096005800302193da68b486df1ed1608e2c88b6caeeb4ff439448cd83ae2332ba9d70905255c46a43901f2ea65b84bba5489874a5222b13d1692e2108d682e83a1078e084c11a96268fdf02540074125824a1fbc00058218ed6509abe2c50b2f8941ae06e81688e771cec835522986e648a2c0fc6790f0d60761d3828d26f11cf610b83e90e7a0e72bc0c885111e0a34bc0553187ce085c1df965b18825e64a3b82612a6206c2620c12701ce3102c0dc5c3188960661d5818aa38318948e05817804e060a008c7a1002e00443d358158d465312c09c4230a7d604697a93b92de95fc61e397f0acb70efcb2d580fa0724bbac06c3812b8d1fa615a87e8b0170e0481b58098c12416c86358078b762e827fcc7ff25dd195e3fa8ff88c6317b458e42478cae18c210ac21510bd08fe11f824707396016375942ab00703d40be58018d561ab45af57ff87960f145fd57fd8c6e1f2abfdd4c11c915fe610c958095bf0f241e38adea36346c40a457af876e5eba86dc74b21b54e5e15d932c97b30f9c36083bb042e0adc35f8bd9289a02649cb57f7879e045cbfac0db22bd4b262ee84f30b7e4b22bf9c15d1bb546d624a867723695d9692487cf117d588e20c85b92ec9518e2dc94628f57400cb1187aaa83b0adca0e57f1878a2e12bf7c3cd066953b615b8217077e0f9c35f944d29da4e5e9fe94a1272d5fb69aa83bd059a0dcc972813f26165234bf5d4772b395c2e442888f051a5c2abf4d4a1202a0532b2ec3eb0bfe547c8aa93352cba5112b12c2b92c495f9e042961caaa752ecaa9961f05ad5f962718ba0afc70eb43f24bc385762f0aa23c361288d5f86371853317d95f7e14f8748aeff5dfc3d654579742300a8c0c3db0dc60ae4b88918100e20e546d7945705295f7681e8884afb70b34959573586de5cd2becc09b194130be3488c2ea63b0ee494e41dda63a077402a8eccafaf170c96a578d836e0d6c75a530fa50649942ef85f7217e4b748c1852121765e3498785d8afab1d74be9ccf52dce3e12a6fc8e129bd5c561f3971522315f463a194e0902f1ab440b57cfa5ea5da2132c801100620544168264af9b0d9c90c54ad86fe52b2be4c3b71d5e0dbc3bf81bf28f15e3e2ef9756ae13032cbe44407877247542ff83eb187e101cb84909b2b4a088c17c978eaf970aac1e390c4af9301540a655d18b022e82a81c3b32a065744be3c6f92d9d02363fa900301191cf610b83e90dc60adc9e0904527721cf433c92f52de95df63a1977c811b0ecc9f1818b281e02fc00a808c865b0f5c7fe88e1065a20c2b9ac3b5059a4accbde5253838a494cb9a54ef8b7a484429f48b58fe6234c77093988e9317cc1eb83a107ee20fc47087bb0f72197497192d929de1d1c3a488b4af8b03bcaca57c3a9de5552759ceb327e55f0615a837d21ed5efe1c89268af7b200447293e72b5e1d740898cf4af5f0aec94e502787b20dbc81353098cee5eba92cd30924b15eee3f9888311a64efca748608af73044ca3e57b78c9a109abdac77b19e95ece3ab95848d1b1a3439657b18eae358abd7c4492162014c26857ad8f3e1a2c3a0862caf574bf43cf868b2bde18b2a6cc5bd06fe379ca6c87570ca21e84aa7916927121b6ca129206864f1ddc19357a78e864e12bb8c3a5024617c49c853ed826251f245dc3dd0bfa5e9c45d519582664daa0c7c18f0202465401493ed00a65dc20d9c5fd26d206ca3c1c7570f05533634887a52c52432aa1cc82f0c114dae0488097001d486635694389b9f0e9c6e794e088430d64a1142cb80f605eca668021001d01f62fe928d0a0e178c90c9551032a14ec0c987530722108416581af00fa4da290cc5fd0a0e03bc080919526d64da4007843d2ee146562fe85070bc606b490c919526d15ea61728e50a4b317ec28383eb26d250ac0d9963b0afe168492c57a7805206babd2c3c51d6d5e8e15d9624af4304c42d880f525d1235686382a311a9471e287813b01da471abcfc6df23b55e762e28f7491b7236c863579b81ee0fecb1a933f07260244a548261001e0e442de94cd03555e661f3947703555e5e1ab8400a2e741dc8b9579587720f749945793ab024ef2bc8cc3721355e3e1f585ff292a1eda19bc1cf066d5e3630685df2396499485f90bb0a4d5cde2fa9736af1741d400784250a755e262a793e6af0f177454257858882110c310800308555e0e2159146af031f847cf50e98e9643a2b92d7250851453616694ea974310648a6874328c6269c3518ba121a55dfe3a187af2efb1a8ca3157398bba5ce2bbdc6ab25b15de62a7818caeef1a8c650507f8bba41fabbac4a920e95dce3559398aee3) (ReplayFast.packedGroup 6 0x3fc44c584291de6508c4bc41c18b620efc09a812b0fde46bc8b7962d01064bd431698330382097a281c18f25d2063c2d8802f0ee636542fd83bf0a06531c277812b0fde3fc4b2d90f9306660b405c83e9215e1b9486c82870d8a40ba8a6c36506be259a281cff1031e16c40178d950a0620bc9ab942d0bda1824442888f20061f84c32962f2d461aac5f7835912e5063e017914d031e4b0401785fb077e1dcc868979f23b61b6c7f891870b9e1434c20819525ea18b434587552db61e742d687cea30f376c74985790afe16b48428e37065e25f20c7d2c1005e3fc430084ff0bf61dcc8c5818f230d4b06017811312ae0a6c1e18ff111fe61ac3008e87047a16b4495892d09f6139473d518b8b5a50f473d50d98c4243628c3d6730a054366312862305ae4362281c6011fe2140c4178e72a29b51f42d187730bf6141c2ba80570bc655849f583bf113603bcb30489b877e06523fdc7ef0321143e7f884fa89df16c43b985fb244e15e42879862831f15e43fd984080ef1a7404084ac80a3226c1aa402f9fe201dc8a6802f132626ac4d08975074e1394028850727d6168c99d89070b2a0d9c305888f0fc24de4ae7893726de2612028c975137617242c784ef2dde5d12017d14d00ee3fc4960802f00a24fac99d85a30bc6141c0c7913b932e165447f418f874e0f2c2f593d924423adc442875d06ae400ca7087430a72473c3d140518a8a01440c7910589da4214a58418fa5ae063ca169563074e17aca5b8f190c1213944cc92ef12d53c661e58883296a223a0c7c3a7079617ac9ec8eb72316610a028c3cb2ce64f6491090b5110a197480183a729d63d7ca7083210d2a18dc3989186805f063c2fe92c1229a01dc1df83a700a244ec3bd91050dde4dbc0a19175264e59cc2e780531fb23d7c3f7829f0d463c6412d802f033144ee8a692c100a20f2c03b94eb2a624d84b2d913b20d21d74a5997312c6153ae1d383cb0bd659cc9ec8eb73086223c3f0983a80a30e9c1e585eb077e16042d893d924423f647af8eb7111e1d7414f86a306ae1f84c1d9843220a050ca75835100a20e6c16987ef04b9610e4bf87db12cd60ee6aa982986b223d2960c5eb229a01dc7f88601130e25a44c483ad09ca1824442900330ca1eb42d187430b4a23e42ca84fb1ce5453603b8ff12ac245344c989ab137626841d3840b0b1e13943058889111e216c3f092c1126e44bc9bc8207041211d2960c07d25d226146aa8906a3174f6c441514d80ee55849608545229a0c8480a918b2b3259ca8a6c0772ac24532ab1c97f0b1e25e2aaac9970b1e26b2a16c9a50b1e26529abc92b0b1e24c28c5d3d9110a400c1e590b524425384b1787310c6e462a960c0771fe255849ab898d130e262420584e50c0213ec72e514d93164ba4b398515a7b2223c3f083cb074e619c1fa407d86e6453203bc3bf00fa0fec03b89b489df17f4377953125d226144b28975054e591a03bc07d044a4b04a16844b131614541e585ad00ee0de449787a10e86538497188d327d2085614f95eb12b501de225898b0a2a16b422584ef25ae0e9c1e585eb30e625f4a5b832b0ec21d94a70962f07ea564431b883f0d2a3ff4196939b04e201dc10a52d79262249c96b89248a2b1d743bd84efb0c217ac66888e9107a182447587e111ca400c1e583a729c258bcaaa83f5295a3fec27788390a2a25c41ac897ea95b24c49778924a85b01f42d6898b285a531cc219227022661caa16c0f5295a0dfc2d6875d064e334410d88e511d6400c3f08ef101ea0efca70962f2aaa1d0c351829f293a0974047983321da05fa960c07d0bfa4d7c377953126c2596cab1913b07320f0c3ae898b2c3e4b046689631011e23acc1493390fc20e84a16407d8b5a0efcc1d85e327d65584c378993120e25d41d3836700fa5bbc49b9103032a0f24b309391087a044c08b9175130961bec1d956127d6178c2d683bf30e2440c0ca9661087a61bc2bd8113131661ceaef892eb0df55843ae877b30dd61c6c1d807d8b5a01f2c37c98b0796334447587e111fe35547e48966b07760ecc36c8ff30d716444d655df879617ac1d395af272220041ab90032bbe5382c34c9070b2226eac33c36b06be23dac15c5eb11d220f430488eb0fc2239480183cb2aaa0e9cb1794e107ea1c143a1835706d61e9c34889048ff715ec913843d30561feac32c98d25de25a2c31c7ef0ff561869e5922107a225da99dd8612675610e1df80f51de2610a913c5cf244d618696685a48b93241c4dd897501ba241c4dd85c912e9617e0df947929250d561668354b0bb1b0c35d862cb0936124007585b87963f22c2cc4a920ed5016af8921109354d5e1df93572809512ea5c944ab0af1e7418587a4a69f0b0c12b4ebba69e30ac75d8f8696f70f2c1ea8b7a9e33173c2878f18b0ab1a24347862caed70f9cbb558539ef237fc0ae8d0897530d841b38ba8b0a303742e45767a42248ac29c4efbaece3beac27c6210eb54db69b69424b09b141c97e83273097108c4ce5849a1f2233ac23c5812c75611609b90789d4f0e847535833826a60cac21c1990fdf023c3f75841877e173c28787fb032a0254086560f809a583ac1fcc0b25de2eaac1ec5911d6d0d4e0348353008e06b2c1dc5ad1d0d60e61cc951f21f160de2fe83e7036206bc09d9476b023400c9778c12aac7)) (q (ReplayFast.packedGroup 6 0x4d042d0952d042e52c412f803d00fe16b474397b3008a1aec361985d064e615421d87a50af60dfc08996ab2bbe61a2022d7b30b5a3a1ca9683bb1d1a097418c824701261b340228ef106fe4ce2022d6ef2d5661a41e4982b0f7500f601793412962097cb7785a12a5a0a7c03f85ad1d0e00f435d86c330ba6154193843b0f4a1e741ab837f0eae0fe4b55901730d100f62d68e8708960a7c9a096ef2a5a085c13183bb0a8a3a3418c82470d9a4e7c14282831ae252841ce8e37007a070421e8e710cca011442c881103aa0f149e7835f107e3964470837f05f61eecac29868848f112c25782251d1e5094c2a82471d110c661dd88bc84bf1684a96802f042e0eec2fe83e7306e4d7c0d8918b00fe06f404c85ad04be095c74388550d766174143828130aa10ec33e41ef874e3c620c3c2cd0ef60f841b99845228a0c64ad990d480db173ca08402f83de01b42c0802f0b420eec2d8818709de5bbc303888511fe18cc48c8515859a0dcc95944ef83de00bc2d0818700da16b42d8858126ca145403789071342017c65e41ef80da16b403fc601287a582a036c06d0b4201fc277837f0f8e07bc3608e871cb21d343bd8b870f02432caa7829f2cfd1e064cb858f06be25fa3a6ce870f4a1a44882899720d2163c117897e8e671d5434587a683df0dfc72c82c32b3241a472481ef1c6d1ad647f865b80be265a319c5150c3b25f4b91893689f70a9c3ee44ef80da168474388ff0b2216544cb97b3135901fe03685a1005e1dcc0c3807f1de20dfc6ca80b909de04d43c044ef86fe0eec0e081bd013203e4899934e80ff00bc2d081870ee617ec03683bb00fe141c8c5875728fa453c8c8887f01e243e20c3c187123101fe3b985fb00da1684a9684fb00fe02e4161863302261874277967d1c811876b5583a70c3918ce91393530af615e4ab6843d08760704c2e8099083a531230ec3c90a1e4e441b588fe80ff16843b985fb07764d948ea83eb22aa50ac03f949505860e6c1dd825704ba0bdc17f870f0f4515ce1e283c712a513ee3009673287a43621f6d14921a901b603685a106fe52c472c83ed0d2257ec744906903ee38da1f6ce8706fe18049c496bb285a399c1f6962b1d1a13eca3543ed86fe1804acc906909f608bc9b48e7a80db168416c82250ae6227c28987571d2252c437993272dde39143bd962b170e0fb4746919b0c6e38dc036844b0d223a243d3865b0c660d5c45088a9118a1d341d3861d0e660fd435a883f108a217441e84b30c1101b6722877b23361d5c037936d064e086c69f830300d94db60df8d3e9c8b1d5c3d0879d06e61a44834806f2969227e7438573005e1684b55967307922154a5886910f3a1e941d3874306ae0dcca11953d122121563ae8773292515ce2d085450bfa4d949b6875d0ee63a1ca5886f329261d5c74890691c6e531c22586911d12196c319889f10aa01147388573087a06b40fc95711c89531e9b2875d0ee63a1ca4990690eae01bc03694b5ad0e34faa49d67330d260ac668536da6ca00bc2d0936d12ae3a1c5c394b10d221e743d2875706ae524aa58c60109fe1b1473d5493b0d217ac48c83a72e32230c9118f9f097a15bc4d2536d8bfa168474396730a0e453c3ab8575211e1e72036c7a7002e01b41af8978a6d325e4272897aa6af19dc335849c8eb31d64c25514f8a0e15d402b914ea64f168c3b9879d0d22406287cd0f921020d0c66b518b8bfa168c3ab8507232217844ce887f0a564db48c552578b1e2c223c2c3cb078a2be20c3d52d074a0eec3b9829b24ae5e7c1cb839907861b6c31681bf0eaa524ca5c831d010a0d5c06981868b43262c017891912de4da499393570a1e24bc1e4923311fe1e144da83c907421684aff87b90eba577c089922725a221041b283f48f0b0f241d0878528fa25f4089835927214da6017896f12324ceeb0189ac974f56145d39596a64f262c0179327123225bc9ab892f079248cc99d8ea711fe44144be533b874221043fa933b19814d5e993896f005e4d5c42088851d4e255c48c896f136a25f4b0193d90ef6050cc2389aca6af24644b783a10fea33044b789190fea4ceeae99003135a4b44a7485e113454c9e01793270bda18244418ffd1fda223c3f088850fea4cecc0e8918a677044c48783a51fde4de4069933b06ae055c0be88f4a64f00bc4b7932712314cee2d185b1031d4c9e4979603135a141c2d1936f12fa0f147539233108a23fc41e93ed0c124ba62f589b4a033168c28385fb0ee651f492b90190ae94b5e2288e70a58315e42ba8135235d462e2549369230f168cb1d916f8b461ddcc2650d98a0239ca857c75b0f393f16085818f1b2d3bce442888f0fc26072199c1cf06651fee3fd89ba96172c2c2c889e09aef3f0c37a8fc48ff7247cb0189748efb35dc013976283836124049800e831f4edc48d890101b225c2017c3bf005e063c0e085e327d603dc0cc808f306651f2362c9b309d2268a287c5ed125d143610b95e48a070efc00787ef01e60662277c23d07920f4c4aa41c1831e00bc0e084ed026e52c427781d721510706017818f0c02140c286850f038114362d88773077e531c34884ef0f4a04ac0b687fa838300bc281829b0732476c36d979f031e36541df877d017216c43b985fb038254a42bc84ef009a1434001862d0d161e943ce83570e86) (q (ReplayFast.packedGroup 6 0x4dc296bc5ed080e0f6c15c83b9253a431c4698ffd2de2431c46983b1042225f2866c6e1005e101c442888f20061f8486692d72dc943362f688831ffa43344429003005e0ae41dc929d2c5553264708ffd2b5e549c08994c8ac57431c49e50f587c243d2b09cd512c17242404589208dc300bc45689188d0f1b843434af19aaa2bc2afdd0c714a557968638a68ab0f0e94af2958726f21fccafbc15f252157967f783a52b0e05949bc55df878a5c6a561d29526ee2b0aadec3b32f752cee94a937716754bf608b83cf25f943de1b790f6ab1f13a499e4275879a073c13a556d810a1edaaa5d61916414c9e2d693269c0b245c4b68e0512f554f62728996866f0d8c19b4b35a52a2cd2993c77b2ad9101e20389a296ef2ddc94a8a7e880f54f43629563264e552c47f89b517b6431c48c88d321a2101c7fe897d125e143c866554b8bd6558c112953d09ca4c9c47f8855132e2f6c1d890c71ebe246446985812a963ff4470892f219a4f9c4be875d2adb0ddc7ba4be197c2181aab1c02f1289552e1dc83dd0bfa552aa9ed3272c3254f2aa5d7952a9255c48878c37035e44540c8553d936a00bc2f59809128954ee99e893caa1b431c4a755098bd62c82a82cb412e4627da5f0c5ed0b2a2f82588c9ed0b2a2c42a7cd0c716d12cbe86389fc94f729ec9bb8b2e96172c2c2ca89e4a9d72a349bb8b488d0f1a1c395538ba7162432a63c91f0116253a6a1cbbf1a862ac27eac1571fa9192e1e79770848b192c12253af8bea4eba808c36720210bc61d582f0861b0c34a8654b586f6600a7b4c6271ed152b61cd958ea94f0f64bb74e978b0e3a5a3c2c3c90f09524e01789aea8d7124c763542d808e223287bc2b521ed47f61f091fca5a30ecc96851658c6e4592137c35904dd0fce1d183f2a75f16d49d75411874a54f29c8c3c92721347e2f58d1e8adf0ecc2b753cf878a552a187c5db061d4e7e1e4823ca73b0e947d1536d87463ada9b4c3c7079625929a9c2a71fb14d3e0178942a69b1644b915327a64e268a995c3a51d6d4c9e4c5802f12b645d44a246658cca476a97ec0d922bd2ebe1d98baf11091996bcf86db0cc91f56355962e881f0acca04440d881e10343ea52d786d65a8a95cc0bf0fa14ad644787e120d145d61e39174a53f044c6c6522d94b24a54573519b854627f28c5c3a329c945ee4429003218e25128bac2a3269945166aa8beea1f30d5c854c29f0c3941a61539408a02f0f1c151956a9f8b60a450848d5874e2352705c9a913561b444ac4b339366256c36889b4915b2f6c4a2485593461acc4a244abaa5a1d5431642218956088236bc3ad1665091e1d38eb6805f00bc942824683b3085c0ec45afa07a24421ccc8ff30a225ba123c02f048e4ac4017824705764a2c36b85af005e091c15d83b72c32168c94e88550d2242a41cc48558b5e168c0178247057642a4037913b10a91b5e0178f81048d195e2ca89a08c3b400c32b45c98c3a241a2d7c2470b5e4ac401745af848e00bc15d928b005e091c36b83dd057601c40178247057616bcb7785c9115a0f54c368607216a220c44286cd200652b4a858f510b5a1e6c017824705761804a534d71a02e4302456c8f312ba61444a842d585aa18b22d7c02f187e091e8a2802f076e091c92f93f5017202ec4ad807f1ae23a3c2d7827320d238da21dd5992a11091e123802f2c32168c85480bb115a52c421d8e0a848f00bc1db9619253202ec03f82470b5a41a2123c07f296210ec7f88fc52a5a617412350a9a152168c83491750ef60ddc02a95f69d5b08147564e73b09e1e7a32bd2b90cad10ee21d868921f122b605d860100de50f42808e791ce632cc456845d08e611a47348e7522b239726a0c6d11a81442e885982ea28b58640175133921a03644a850f98eee19f286cc9c109d226aa60ec5e1084614ea173cc1d1bfd074e17381d283b3075c0ec839c97c343345f041d985aa0764be75017aca643822b0c5cd0ac13c5e2e785cd0aed38b671696511c9d3c4e51f8b192e462fa2773c2190105216601380230a751c46024804d256902ce09e80b28d73275c2c88ab68733100c1cc86b90eee10ec3ce857b0cfa56f490d871110b11ae635c872504ba0964378802b0c46072a639cc730af11ae635c962b25fa1e7276cccf11e4607d47734247848e3a326c5c7771b153916013842e9b8354ec6e081f72a09382eac2942525f937067898ed898e748d42ba4c7182b631e2637c25f0f75053e0a78c79195a059465a48c58c4a22f631486929153085ca9b806b004a53e2269c8011ffa1fd4801888309a52286916857a913f3704741851d1cbd2166348939d08761cac99586f08e6b1cd463941f398e207cc63748559ea234d40f88f0a902336e469281551c151e066778cdb03e6349a3a6c1132f691b0e2e79227253e15d2360c25d0c96095a0a2c1d7028a45ea35fd61307390bc616480d905e11aee23984671a19199697e93268c67141c2d191e48b434b5c74444f18c0250ea277ccbd064f07d471b425f8766097a18cc4e90d9d097e47284f111d10116a83905f27c900be017898a807b1254013849c805f00bc2d0952d007a1afc15b93fd008a1b04a1287250d0a18b2022c2b72a5a1afc9fe825f1e2e011212fce490b5a1a4474487252c5607fc3d2879d06123892022c72b0e521a1497a403d805e) (ReplayFast.packedGroup 6 0x7640df89af0b1617a4303888520061fd44418829076e12fc2ff877f0f524a5420b890d12221d7408d97ee8f5325ccbb9890e8eff0edc25f90870b160aec99693c70f221e4cc1844bf87be5e5c25f44d1aa0e31720dfca7d202a07643b487a916e901461dd941904320f9416694bb037e06f43bf95812856014426847a994fa0b341dd81d907ca0dbcbb7939717f654041ce82191ec21d0c573858b0bd2181c442900317521ea449a4f6187ca0eec166839d043252ec1b795012f925a9c67a8055213d2fee53e976f03b20eec1b793970b1617a43038885059a2ea4a788bc5a56624225d4c5e92702416c1c187e512c529f60ec8a7d1752479cbb785e90b16181c44387f112d22f149e897e313212f161df892906d2551406980dd032a178c4c64ba98ed22ea42e4cc150bd2162c30388850fea17225d4d76314fb07643b48ba914fa26bc5ba81d92f220da45e1c92520b6254253ec1d92ede2f0ca788a7c95cf56048aa4a7d8bd2162c30388850fea48b4573905b252a29f25e1d7af29612ea60ec876917522dd660a895520b653c44944ae795ce416c5ba4ba98c025ebc1bb84ff0d8a3dc22e4c913252a25a225fc5e90b16181c44387f1110a1fd425f8909252a249225fd05b22665512198c21d21e9076625f8bc506621da40ec85c918c617a42c58607111e1f844a7918b13092af62c58eb68b932af45d489af0bd2162c30385c9111e53b43f08bc2975326bc4b28b3b8bd2162c95a8606957b594c5d489af0bd2162c12341d9897e2f14198876903b2318c2f4858b0c0e223c3f08b3b129d076663185e90b16181c441888f1ffa1f84b7481d9126e41a4207896529da27020eccc630bd2162c30388831ffa5ba44429003157a24dc4ba83a103b12f0e20789c083b358143d781d913812af663185e90b16181c44787e112ea4da47e444bf978a0cc43b48bc3097e2fec55e8a8d14f217a42c58361078a4db25fdc3a517f64bfc442888f0fea1f84a7294ea97f75ffc5fd93ef16e512fe3b48331178a2f0c63185e90b16181c44787e1097e29e459dc2ad281112fe5e283310ed22f0c6318331074a17a42c58607110a1fd40c58fef01a62f1459d900329c21ebc3a184bf06d60dcc18d92071ec12f0ea9d89af0bd2162c48f83a51786594e1e28984aa7754ec631891f0bd2162c3038385110954ee6318ab30bd2162c30388850fea4a545e0550dab660c5c90f879e90c31f4c4305145874e1f948a2540faff214b299ec769135e162c7edc3cb1fb52f1619883a706621da44d78bb38b160f2c5d94bc386d63ada0ecc6a303b1202e069954486630cc44c54603901604320ecc2b7042e0f8c1df96f5011e07641ce829301625da21c2c3bb0a290cc630183310ed226bc2c585e90c0e2214801950c86631da45e189af0bd2162c30388852006220c4148bc513824cf44ba97c112ca4c0ca07898507060e1408d836306614cf62f497e2978b5ebcbd185c897871da448f89af25fe22143fa900326ee253c5e1977313812f0e48f92ff110a1fd494a89750b160aec5e283dd17852f167fa85c88c072f14301531d910622144709003250258aa8f3c2b526392f163b489af0bd6162c303888311c24a04302d30312f9180e301976f0b1617ac3038885200618145d890c712151816bb785eb0b16181c44188e12502180c3024baf857249b2302c607110a1fd4a9d933d2ca62f144854603a3ce5dbc30184e9175e2472301d76f0bd6162c301888311c24a0444291e7076e1814bb882b50b5d5dc64c186cf12a5584e15a929c8c0b5dbc8f385eb0b16180c44283b70c0a0ad487b903d123a5f8c48746058bd6162c30188852c2618141bb90032ee65f6c4b95613923a1b3c48651e785760edc8f39612aedf1da44d756138ed226bcb43976f0146584abb7c769135e17ac2c586071106238494096872c36249abb1c377206d55162c5954484730abc11c57318ece4f2ab8dc11b1bb55bc68638b66adb74a0454456a3a5022f32b43c3d7270159fe3d2834f069a1a14a3f51658bd2318a5d7cbaf25fd416e1e9938087170f2c45a83a7296e0cb41c59398916b20fc45a956a8ed3050c4d141c38e6245943b4414586ce416a09ec77b07c20ef41b991fd059a54b4914814522ba18b409e94352aca070c00783172cc3087418655878792511a7eac3a50bda0f24ac386071d6e3f5411e534fa52a2eaa82dc3611745313e1d19446880f101cb0c81431355101e0a18407189e17ac362863b269d381682d8a80880f050c51b8e051542101a702c4070ff20ae40a1926d1c0a4d3aaefc917252a25b2ab1ca5d252a2ba259acb3514dd41ae1ae906a89e323dcaef89048287050c47f4325864a20520a1c14312ae13c20a1c9b52cc213c4b3f95630746050c1d1897d06c22e2cae74143879617ac0a1953d00fa1dec2d6896f2c760d9cc1e89acacff59841d389b50bd6182444787e106d62ed2b30d6610d8a59faa53d4a70512354ab3fd661005e1b243008dc58fb23712b30c40709e2262cb1286e0aca7242c94a893aa7df0d849f7553f968654fc5345637836e58da278c4f111fd59463598ad289e313c49a08406ac63103c56350cd87965c6a278d0cd0d8a43342784e778fb239da866d0cd125d57dea838930a5af400cb5e50cd8dc200bc2f690cd0c0e251496b898b0792431c35988d32bee)))) (q (q (ReplayFast.packedGroup 6 0x586c53745518aa24a545dc489585721b8c44a4551a5ee2aa21c2c051070a31421e8c58b07a25cc2296cd4d12590e161c280510aa21da4626858b25fe220c44288e120064a045438aa716c2014497f858b110a400c44787e10a5a2c6402889888a5b17ac60783cb074e430c9108eb729c2616c3ae83570e8614b45dc4aa78ed201442a88c4d25fe220c4709281110a400c5538bef1f062a045bf9285167d2a9e9818a878ed201442a88385189a4bfc44188e125022214801858b150e2a9c5b0cbcb16322f9a553d0030fea2a9c7c18a8116322ea45c4901516952a9e6078aa9074e493c6d794e117722d843a184d0950f1da40288551189a4bfc44188e12502221480187f5154e2a1c5f393bf20764e647c18085167e1a8c6508b7e954f01442a88769189a014497f88852006220c47089a91f062a041bb8aa7076a1454537901514fd2a9e801805113522a043fa8b35206e2dda1c2c0510aa20e14bb7858b2d0e4bfc58b888520062a9c57e8b1987965f0cb1786f921692a9eb43805125fe220c4708f8315b622148018a8115960efc940961315dd0e162a88051154e2dd4b4392ff162e220c44288e10fea400c940956320762bbc1c28aca954f17ac0288769154e2c5462c83b3008a3f546298c0d163216045af929527c62edc06997b106fa052c8954b5f8bd61fcc3fa87fd11c2221446f93172bc6182258cc3b31df23d7c36898012bd22e322a8c55100a226aa2a8d33d0aa114b61de83ef07c60b3429684d125ca56cc18b9581061a0874b5b455180a22d8c6088551177630dc58c45518ed2014462d8e9718ae2d7c3b48b192f464c0c2a84b1996be0ee43b4805118b6162c58c8f1320b60ddcae38b9096c72d7c5b180510ed226bc2c592ff2d0e220c44288e120064a046a1876915fa2bbc3fc97af15b62b2c46496ff0eba1d0c67a8f852dce358a5b1c0510ed226bc97f888311c24a045b18bab26062e8a5b1d2ff11062384940968716c62f2c57783b92f465994b1c8b3e96c74c0c6044b5f970a01443b483a716be2a9c5d98aaa96bf0e9c5af92ff110a223c3fa90030fc2330494a94e51c262eec5f4962f070a2d8c11894089c27162c1b58fd6985f1a54bfe4b5f98b617ac1e5924f008a2d7c5f283611aaa508cac888c3107e18dc34a88e119a21d863b087650f952d7e9278bb70bd60114629875707963f5458a84d116be22d44708cd10eba36bc2c08595185e22c26d7c3cb0bd6430c9ec8f5f110a1fd47704b85970a014462e8d43986e302241dc3d5119220ec3af876310c13176bb792ff110a1fd402895de98ab0c345fdc21d001d2ea69a78a90970b5dbc02892ff16ea220c4428ffd11c21fd494a8b8517522bf458c83b50a2a4a045774ba9a5fe220c7fe8f7f20b630443fc8b90970b558c7bf8bba96eb2aacb438a5c90df14cc66b94811b19155e437855695cf0ed494c4ac38c021b7a558c39328fe0d32557c3df0eea4a641bb915a8dbf0b341f287750a6643c41b993c10db61b7cbd585c72cfd22566d788951cc929ee08d876720391f5e0e78e128aa30ee41ee85e318aa5144a7a81aa89a30eec1f18373059a4b94ad98317297652e41869403281d076608d835d0fad06fe3ab946480a31da40ec81bf00a213444d792ff110a400c3ea94f889a3154426894f127a229ec97f888520063554b154a7bafe20e9c6aa83f7168a0a8c5c244d189a215464208845200620f497f96f089a3134497f8883110a3ff480196e92d7913466aa97e11aaa0e9c3188adf17da0fd41ab84d080a31da40288845097320f497f89ae80a31da40ec81bf00a2154453d85ff077e26bc2f4858b0c0e221480184b90a1a0efc8a2962f05a61a8c5578ae7205d2abe04a808f2b025daa25cc5e90b16181c4429003111e1f5425c4a7ba7a253c44d785e90b16181c44787e11aaa41a45c04551a96206fc0ec8769290a26bc2f4858b0c0e220c7fe96e91676248a268c775260e14cc2e986db0dbe5eacbd6874329c2237441e84d0897f13a4158865e89731f848348b9880a301440df81d90ed20e9c25c84bf0bd2162c3038883110a223c7fe90030fc25ba4afd94e529e2579225cc051037e07643b484bf09724bfc44287f5074e223c3f094e520d215443fa937720065034b174551a7a253c453d44b9874e12fc97f888f0fc2539444287f519824ddc80185e91faa2b0c562962f0faa1dd46c684b915a63a4c41b90f10aa249847384051837e07643b489af155e17a42c5860711063ff4b74888f0fc2221480183a70fca53843a18ab100a224d2558c5e9074e1f9455885e90b16181c44283a70fca2ec46a14051a28a5d041b9805128f12abe3b489af03b259742f481bf0b16181c44787e103b252144418ffd2dd22abc573c29f28112abe1f7967d1c9129f61e38eb68dd74eac37586751f0920a608d8119124d0406069810101de05a4089976a837f06fc3b489af0bd2162c8bd86068f531e4c74345c983fa3b3a25fcb6717b62aba0dfc1bf097e17240ec8769135e25dc2c5972312520fac2ff91552a3e50fcbf494448eff5c6c7658aec8b93341c0ec44bf837e07643b484bf0b920efc60a85e90b16181c44387f112ee25a408d972320d624a44c683eb0bfe4ca225fd285037e07643b484bf135e5e442c585e90c0e220c7fe83df0296257c82d892729ee046cba744bf8ed2) (ReplayFast.packedGroup 6 0x253c97192d90fba4f642f587bb19a218dc28d826a880b0f1c96c86a725c618dc1d383f7136a211441e88410fea20fc47083c70bd61eec66889190daa1cc420287ca89734a8c3ea407d80fa23fa132d74d202d01f6132881b12a201f449c949311264bfc4a988852eda134203ed713150215cc46e807d0971206e1e38bd72e26211441e92ff29262512133c7572af509961328267120a23cc47a881b110a223c80187e129c242743a184d1241d206e03e89af06e653c448393d90fc6160448189010d221d5c3d184d10eba483c0c6426784ca53c4133896526d225442f5807d135e162c1c6c36b048d099e132826712dd09d61e38a0084cf0f1c1d3807d135e17a497f858b110a430c80182a329c21d0c268894484cb0994522826517de099444989af04ce4d1c3668b991aaa20fc40d8893292609d45b4426786c2099c3b28b9c84cf3554422883d107e23841b09423078a4dc41c689c084cb59741338a1106d60992500d017054620fc42292e325b2238441e838c84cb01445c3826704ca0e9c9b883f5107e210442288e1200620f4a7092ff135e2fc42f5838d27b2541c2ca8b832f662df2133d65d04cd224e2f483c5074e0d8455e42679412099c50047658bd60f141d393712b9e508cac88637107e1a544708cd10e621d944494267878a0e9c1b08d5526e2508c41f88450c6e238441e8b9b0bd6564466895070cba1a541334a0994120d7c1e283a707de4dc4ae786a3107e2114470883d148e17ac3dd92810c121b34a4984e3295528261e283611aaa4dc4a11883f108a238441e838d136928162f092d0871b18dc2f587bb19a2541c135c6d50da6099a132cba504ca09ac1b08a0484d70f141d393712b9e508c41f884511c220f41c6949304d62de21c6d28125fe2822135c3c5140a2cdc31b86a7178217ac3dd8cd12a0e1b54133c7310f950996b2e8bbe833b045c132819d04d6099c98242e99bfa4b2c6f442e59b460b941748eab071a3d5a709d4a324d1230e9ef879e904322d446188212445355e2f0978a83e707cc0f8820b1aad20561148814838f44c40e34d51825257ca6a1c2c9039e504c091958c9a730f849344ce1aab608da666cce1199a3b540fc8ea0989b1aec6264d0587260342671c00700060542670cce103da08146714ce19e1e07ac69c4ccb9996338410181e91e19338676881f71d3d332e7bd8eb103da3bd262dcc5b199607dc1068ce099973c340fa8d3698bb31746658201040634da665cd05040a3dea62eceb11da2083466546bb98ba1aec5544c5d88c211b42378d1098b73dec68281f91de9315e6c98d7b02ba31e2628cd272d1e116c68c4c4dae023492608c0310855303e6988fcd03f23c2253dc05702911f168bf91710eb51f063e287c10ba617343c6853c8f7b29ec43887bc97d35b648944be780aa06025e5c3af107e21047fe87f5273656bc660818900760224043812494f717bc53d4bbb91ca2004aee42d385a603ac9634bb9aaae3e7a5d9c5072525071e88f81c709bd049606b812484df045c1374bab87360b449ea4ba9acd20fd2423c3cb108d2e8e09885b103012e46a6f94c8971f58bc159835f20452e2616695a0970b03a407c800e8fff1ffca094b7f87660ec44e247d3837a003a000c7d3000112d6a7484b525bd2ddea8c90c6900f17e48aa83eb106a255c4034b7596ea466c5134b7585560a944f84b638bf249f24e3c365138d2d861af89c89697176c29e4b3f878e0a9ca414b358766406a598c3cb0fe61fd4a8594c296330e5410e9452950f2a1c2204b1587465bea57ec2a306b20b249ca4aefa8262932574ca7d1aa12b0e1ac89c895533e447dc84691a4d2a1e3f68a86954f3c1c61d93ac95231614a914a878ce6421414b4a7f93fe2f6c4ec4a7d91da022c4784a6f810a49922add2dd0bee42fc2ef9265261e31148c190bb0ab5225605f80e48a5b1dcc7d0419f971e2a0459840518ed226bc028819f028a25ec97f888f0fc235546044145828a341c1c241458ed226bc2c585e9033e0144296889517462eac1d38144912b26bc2c585e912f60d744c483a12f4914b662e83852f2214b20a2c1452f4914b60cf8769029601442968ddb02360464577452d97ca53f458a419f870a53c4537852d00a21da444a819f162a2bf458b92ff110a223c80187e115022f5c565901515b5067e537852d033e0e140288769271a36340898a7d27020f246044a7d981a314c2c8939e94df0e14296819f077a3abc44a86eb86de1dd494e853323721a7c3754895912a14b211cc6ad1502448c11c4a5dada256c40a4452d8ed201440cf8c4d26062974574852d15f9297697f88831ffa0144b748c088aa30eb41b38a7c833f0e140288769033e31342a88a9125fe220c7fe96e929e229722a8c38529e21da4028819f189a4bfc44287f5252a400c4418ffd0aa24e6444a8a6f0d5a14541dd8acb2dd22d2a537cb172dd2303a44ac3850ed22b0a2a8cbab2dd2558a209c7752856335c33a82cd07ca104a0cfc38529e21da40288c4d25fe2214801819f06de0b342a8889514ba2a0482d8a6f21ee29fa44ac2cd06de0ed497f92b3110915461da92ff110a4acc5548a5d2b8e416c53f419f8ed201441c28c4d25fe221480187f511063ff4ab1938120b6067c1c18b77014e22542a88a870316021454087af2eee2cd2543c0511502)) (q (ReplayFast.packedGroup 6 0x1f44c589a316aa1da42d890f929262514b8189b496ab00bc56c909d25ae2102544c3b30bda4dec11e860720be225230ec3bb074e221444794210c39280699583571401044608889ae89a717b402283b30c0e3f5c8118884865b0ecc269427586e657e2088d123131642ec885895b226e09d43e3949302a6160487c85ed074e56645aa93e916621eb41968b65022229c2196c213202e20fc1968beb17962a225aacc6115662dac2b7901684eb42ec89b858121f2448c4c5895b22160f4ca49914504ce034c13a87dd05462d5213ac27514e144de891898b2176442c4ad91370b6243e48b35137a246262c885895b00fa44dc8359167a926444289bc98b221617b44ad8607111e1f8480b91372926451289bd0d129265412891d0bb29264d542f29561077a262c885895b224644dc2c091451de20dfc07a8199012260cc0bf90ed2aa9456e2c78996a28b61b489bc5ed0c0e220c44787e1202e2dac899d50b1fb1448ea9687732f3e43e48ed85810db618b4345946706ae17b41e98246a22317b4303888f0fc2405c1e98a71273a2daa885c07d125d43e6a9687732f3e476c36d84ab0c5a1a2c3ce4a4d80a2293287bc05113d143c6a0b8feca18b16043008a23144a1654a2b40c3818620c285dc9b312b6262c1e3949321535c4c4a2503b938640ec4ed509f89d26022840c25f263141ae2fd877328fa5ecc28385a304ce453c2ba9081211e22c2834c1351709409e1e985ed047a4dec303803b015222148019026a05f01445115027a0760232584c4eb16112b4e81382ab05462b4a813cb05054a2b1a811c7f50249335e28a97bc8e0b0b34b2246eb876a0dfc07a93230f6e0e5c92a43439b1a335c37583428a3f1bfc3828f04881b1d0c206851e8c970d7c3254a01874e0eec5008606a03f0e9c2c1901b855a44ba7ebc5ed1ebe181c4418885065a1fd411593be9f930b346c6877507ca044cb3f858104791f4606b87d09ecf03d41bd83b507b20b347b3823f23e13ee644a81a29f230eec1d383c90bda181c897932b21f2221244ac03b112a0622353cb85030504762f68ffd27b63fb40d192231ace04743534125875e5bf40438189002a04925c0d72317013a5e74b84008d4f00543e841c38d4e070a36fd0d10dbd3b7e28a88849d9b409c441481da2ce354a39fd28112a501f603e896e8323596c1df8c410dde547cab99839221606441ce942b103a1894468917e85af1cfc16b4d85a60e432420b85ff07d6086ea18821b2aa50b9e173816102b63612684d79322223b32652c3dd1dbd322e6528d0902ae322a7c1c1b924ce543a7bdc5ad29993dc6a36958a9ec313ac5ff4f579532309c25d8c209e272cf47938bce93eb1f944fa4f0fa77e4e6404298148d1b13d43464f09923a4f944dc4ef5923a01144dc4ed5a5fe046c441888510da400c8d9891b137240ec4a34ed189d618ea758c58318253abe3f189ac9d57160c4d64ea1a6ae1e1a51bca37218e27da74fd7b3151d01f603e8c3713153a5e3cf921f2da53996bd98a9c880f22ec2034dfd923a2a0448548bb8bca472c45d81969be346d43ce4de98bc2407c20c93e1290d368e2f08ba125a2300a6bacc21140a309a668d003076601143d78b710d5a319a5f8d0030fea0ecc9df93e30f5e021406986a3226d2f065d3899696ab27dc2c8859516ca2e9c5aa4bb189762dc25d2c58b0b06292a41dc5810b1616245d08a3481830f5410983af27a642d44648f5f1106221444786d30ece1ac441887f5107603040c44b9d884a108c92c4b9b910a2e662ca8606819b18e407880cd23212e1e9bb89fa970716541234b7d98be5c4c5b24a438bd2290a09cc1390c71233e1d2948925b212f486242198432233a5bcc76914852da62dc977e957b16042c1858913a65dfc4e64275956609d44e84a099b2e147473348718aaa39c2315c767250221c48d9426ba2aa049c8ea8d950bfe1794bcd8d750102176428886250c5218ac3b588d1300902564ab89ae80fb01f413580951412524c2f48951074e1f9415583c721865f2c4b685810b12160c2718ff112d625c45d0890e941309ac03e809516f20f1cb898b36812b1bcc1bf8a09082602542b98b69121a0acc1d383f7157a21025b4c0950de62f5c4208919157b0eec1f782c30c39282637983ef10374e3ca1b426b84d6256a209c3bb06fe0f8c1668df1297252eca01426b84d625ba202c76f2bdd09ae135807d06fe0254202891d1036104c4c183a707760fbc161861d10822cfa40dc3bb06fe00bca4989c109a226e43f18583110a42a47ec44d186fe16f43ab9645255a1e9c3d082d12b99101603e826b06fe02541dd94930bd20f1c20283a709a2247c40d89bb0fc6160c500c8852152430a40dc3a70776524c2f483c70b7a1d5c9568985279e0a9c42090c3218a2ec42c484e313561f2e5d089a089a301f41e382a7074e0dfca4985e921864b8c0c685890e861d743b384d128e225e2202c5ff06fe23443aa957330bd025607a93132802025404785cd04c206b4ae2817884d725bc4d9807d04d647e407a93132f420ef4a0089af07f617343779573074e0f1c1f7840505465ab4b448947263a1f8a202c5e907ee430c41f858311c226ec940897e84d701f41bf83c707de09ac4688957135e1ccc2f485812ce23b72135c2a7074e0f1c1fb883f108a238441e84051216) (q (ReplayFast.packedGroup 6 0x33e66388c37058933463ca831a98e30b6402f8cd118e133d61038cbc99a30f9c10b83bb2026528464580af016251dc1a3961499170f9cabf81aa98e3392472c8c39841207ec1038e891c4a401c65e45c98b923d425fdcf551d5a33e25cec7e528e60e6c16894d705312dd61de80af016252347b842e785ce322a5b5c58b0c392cee1b982cd07ce0ed48ae94351ac656cc86a94a703552bb6825829c95d33094574815718e12ba66ea820d191928be2c18589145d2b4e97f8885200617a46fe8ad319a21d9c25d897e95a74bfc44290030bd23bd476a8a8112791a360518ae911f917262e48d348d0f13d434393750d1a5dd255ecbfb2aed299ea87921f037113c627888f0946f01449eb86090e0722148018a368df33d3438186f90dfa3f32381cfd30e063f3a520c39b05a2509c14a4a1b87365d4a476c5070bc230e42538b9c836712a40d944d9804e136242dc5072b5520ee1f391c726aa51dcace81b2897313a425c47e58c4a18843c3405f80be23fa27dca3f1076276223ac5e9147e2e94ac789fe87ff220c4428ffd24d21fd40d0941f13b2048408f80e4871f5a6418d43438ba604142128540858f360464d405f8286256c82d805f076a4a641634325876a1b7c1a142c780be01f44ad814306fa162c1da85451a0e13ec7a7832507fe0b1c52b8ac501822be2163d2ff107a22141e683d115aa299c10983b125660b1c1c743ff8eae0df41da94290206444c18d839705a20ffc90294590c421e1c3cf4325a5fe221480185450296162c3008325158a2be4b7f88c90e861d7423a4325a5fe220c43688850bd20f341e8811b164e2b5480e8dff04260ec419244fb837e162c7eb4265964a2a0456741bf95ee0f44596405f8fca09940a1895b037e216c3ab805f074e286c1b9938d11da0eec97280d309f62cc49f189d089f70f1c27d89d8943b0f1c15190172ef25292476c8ed16d623c250dc14304ca06fc02f88f7112b544c483405f80be01f40a182650a8a180436f8889829643746ed485b8c3a216a0dfc95b0fca0f1c132805f028617a403e81bf13da22244f393530b0216244f086912e32138c94689c31742278c15388ce9113160c9a941bf84ca01f43f2805f028617a44ad86010dbe277444a89e70eae22242c0858913c21a440df879d067e54aa444c3c7111122561e385e90b0622261af82468fcb099450f477f9416544c51442658286256c03e826488eb1e7c3d086910b8d099659d905b15fd02ae0a5877e80bf050c4ad807d0156017c50f847504ca24141e385e905563ed42c183a717ae5a74762977b1082507c0d084e30fea400c44a8abd139d09961e385e9138627ac13283a517ae2804be587e51082162427189e320062da44f04475943e4a3413284751492160c42dc2a71f6911d623a861d8b06290223ac2ab1f6909961e385e913d6279c15583a72e85017e02f826520b60f1c97f888f0fc22f5c84e8a65053e187202fc58b00a2099482d92ff14b22c14442888909760ecc3fa900310b62c040c4818b0f5e1eb406980850d461d0cad4840908322bec275805f0d0211d2132cff100a102ae0a185e912b601f41328ad316ea286c1e383a707ee20fc42088451ffa1fd4801883d0fc62874a0f81a10156047c57680e513ad2bb61e383a707ee211441e87e310821fd4b8988951389287681d89ea943717a42a286011396277c51389f117b63b44813863b143a286c2c097e514492b4e82d8ad284cb099482d8b7504ca0f4c47c8cf5251a2bb267ac5831f692bb6524971313f1099656989df13b609944f54ad395a64bfc442888f20061f8484e8b0515022b1a51cca0f2a2628fa3e3caed07a22c1a370c05114924fcc51c431396aa01445ed89fa828726bc088c1110626050c37047b5a6ba4dda0a1c02f095e1bac0a143138f8e0c4c3da8111265e268c01795e723f20dec2f683b50b62246467a89b5135a097c2c793e7132e1d74bce4cf58bda181c7bc89b51106221428a93db12f931be53c8ed115491f1e4d1895b02221ed41898c6f2c321f1c48c89ad136617b484089b498df00bc8fc86c90c021b146e2431386261ed25e5cb5f03110c4e0888bcb2c321da40178cf50a0e1784637858106fa1d5c189972e98df17b43038c6f1d9a26d267ac95b2c320f4c1be8e790ef64c9c67a96732d4139e663785812ce661a47ba875d11fe25f408b914298df23fcb91897c979758643b4860101762f2cbd9943d0a022ccc73c4bcbb0da26d45998ef88f6b04444ad807d0f6a3a5a5e2c6850e2e1c74917862c8f6b2c4c5e591f90f8e00bcb0c837b076a542458d8acd04260ec43da8b2107aa31bc44194a3178931be92b86068f6b5864a8497210d2213d4bce87430eba58a4b7f872311a61b3447087b516412f2e8fc87c72c322f2ca848b1b126e24241ea8c6e97972f2c5904e978222256c03e8e9720451ca6394872b22171a149ba505f81a6099a74bc37d076a00bcaa585eb1d2e10041cb905f0b021ccca3987572d55417e3038bc5978a221274bd5612d56552c3b485eb0c0e221480188c90eba00bc9aa837d076a2b34b7f87431d2d408eb0c802f0ed224dc2f590232d565ecc566943d0c7624d2811cd41163d3f5e6a0893697971b4458f4111822226ba5b5c3a50bda0f1c80b88b5108215bc7fe87f51f723fb25aac0511475044608890bb12b6) (ReplayFast.packedGroup 6 0x1e6c1b640f18eae0f9c07882f7059a47f409f868d001e51dc0d581b1043a0d1c1c785610686108c4638bc50ede1e821c7c71d11850d1e390871928de1e7a17bc75701e20f9c14581b328ee0bda078c5e10a1603c4066876d0a810bde1f381ab07ce1d5c145943f05ee481c3b69479019a003c02a954d05390bdea1f83e7051617849468245813a06c42ea871e835317844ce89a7071e135a09cc13906e6006c2f082d900be0b3c3ab83e7048a0a2ca3b888b0c72142c07880cd2c4606a42a0879b0846132c19c872c85171784212810520ca1504b6c9516848b0b6402f83e703560b6402f801b0eae04e41b9834707ce480c12280cd157a0154b99424585b2017c00d8757059e04e41b9834724060f9cabf821d07361e6c17b81032d1a0914392828b21810bde04e8e491d120bdc0ff8e24868f1784212810520ca0d1a09cc2cf05b2017c09c801a868717542b096f329b504e63ab83e7068647f409c868d28ee06c42e9979907ce560410e936705261b741a497ac8d1b178421281050d1a15041c7c50926e90d0e2f0875707ce0d0c0819355295a2dd418d957f240e1a6a1a1c5e10eae0f9c404838f0c7206bc1a19798871f17841f396d9287e0e3c04e839b072a51e4ac5955d240e207cadd84de9013168c42d98368edb481c298831a8e27572c44247039e0e2a9c61d888118690bde17b8307048a218a34dd59f0a810bee2f59164859f0bec00d928d0e260b1400d82d900be18041da837d059e1c0ca3b91d505b2017c00d860106fa1c0c0d98757076a0b3ca3b869b07ce5524bcc85d5287e053404e80552c3a55741cd8aec8e27006c3ab82d900be0f9c300871306e61db4066887f2f3251dc0d9943f0362322c04e85d30baa087c3ac86c72c391db62dc807e8e27006c3ab82d900be0f9c30087030e260b3409c813f2f3251dc007821d00fe0a4c2dc90830f411c4e300801b0e0617843ab82d900be1c4c1ca838f991651dc28580f1071d1c4e16c805f0036180438181b30eae0f9c167979928ee512450d8b9d2a1906ce3ab83e70bfa168c066947703664262381c757084a21fc08295790b7214043b6469b876a0f9c166813f1ac60c5cad98c548d1b109408295792b5113be3aa84ee89e3014427889fe8d0f1c0c303431380a21da418989d485f701443b482fa89e30144c048a3e89df509c05244d9842e322a246c0510d19006e00d841d80a223fa1a3c3e72db206aa193d3d728750bee5218a3685f311647d6427d8ea2516a00dc2d900be006c5ec87f927a20be41ab8373064e0a7c20e806f2b821a4427a82fb10764d544d78b5923fe019c13e88092ed6389402683471fa207b478543478ba613d434887990f261234a3a85610e2619f49ba42fb80de13d45ec83e7068e17f4a9685ad306e06c401382fb26b24dd220ec41d064e0a7c17c837306ae0b6402f801b0ff24f4430084d90bfa26bc2e388091d0d136616c805f064e0be41f381b104f70a0413d83031a7d107619382f905b2017c00d869106d909f61f38303262209f21b6c3e7197a3a240fc82051c6e389413c8302864f0be41b982d900be006c5ec832700de1a1ca9684ef068d0c9e00d8601197a0c9c1b685fd083a26ba1b6c2d900be0be41f381b1035e13c48539732864f3924348820b1d110be616c805f00362f641b68327077a546c16c805f00362f641b6832726aa2dd4ace82f910760ef49e883e70c0213642e38733039206e413c944d2d0a2f140ed92fa89b30b6402f801b17b20db4193935516ea567417c883b077a4f441f3869109ea13643aa875127fa1c8c9ba950f04f2076cb4244d9877a1e7cb5387e5039251cca3c82d127fa54e43c343279cb20c9c037956f0d2213d48fa9468864f39643008cbd064e26bc26c841d8b8e107474344d98d2208361068e88864f32f472c83e70bfa06c4140832686db0b6402f801b17b228bc1de88a700de180443d82d900be006c5ec8a2f077a229c2e3935505f226bc9e883e714ce418426c836d0d35229e34390cb0ea20b44aae44d98c0213d42e384d90e661a14453969128be47ac3a89472945f006c43d82d900be2f641f38e591c92081c65e806f2ade0d1c27a868723ea5ca43a888af063521ee00d8f7b00de396467a8e4890a334cc64d85551a3520263008a25174a160c2c583a7108e284a34dc97911f60f444d044d98c021362277c3bd2a3513662e38f73083b162c517434787ce01bcae0956f2caa13d40d797990b9a175426c42fba85a568a00dc01b278e0b6402f83e721720294a13803f12ae53c42ff97fb23aa455443d8e89051e5b640338ca880370b6402f801b202a0be459d83731cb20b1461c8e4885f30b341f383bd2fda00768ae943480370d1c61b82d900be01fc00d82c509de39241de85e52a36500465e830703fa389200dc44b05b2017c1f38225042e404ca50802f06060be417d8e251b2e3a4400d880910a20074733841d2f325954b848d3e89df0b6402f807f068e30dc1f382c509de13c434d879b135e2dac743469b8d1e1a241f385fd2a5a60dc0d7841d214e6154b9991eb28be1a6ca16849309b513c60588e4907ce3a246b881ff05120c0c71244ef8362179c2fe89af16d6181c4478ad311f21f84278434798e2396416c805f07ce33e4809802f09de02bc0588281068e335471b44ef87ce06acb2a970909dd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x992181c045037e26bc2c5818700365a1c9c092ff2e460e0c441888510da400c54087ad0e860c0c9c68b40860704643008b41064a358c5b88fe72fa509968d997d51ac506fe022818705b2017cab0813d12fa61acb9141878976006c4f2801b008a061c94681bf03660c0c442888f20061f845409630837f006c16c805f027a2b3454088df0fc22bc457f4187803624d400d89e5008a006c0c389af25fe22148018189950224820c3c01b2c32558456696ef1502237441e95f6808b006c16c805f030e062402289eb13fa275c51383b1079222d47fe8fed022606fc5288d8d142e2bbc08985ed0ee651f47498a490ade0cac9bc41bf879222d41c581bf142d01160c48187068601141328abb15320f249c042659faa3d5c61387570b164bfcb91888504ca2f4a022c01b030e0d0c0d9818914ca2c14594804511264bfc5928af7064e22121a1c189030e0b6402f84bb0bda18c453b8a9907620d0c3bd922902260dac9c846318bda15147ea8045184235d43ab9585110a2e6460244bb80362c7a0c4c189030e006c4f289f71a8e287a0c4c187003606240d984bb0d1a18c45358a7507925a74b74468d803606cc7ea80450d1a2d445a7858b25fe1d5cb91888504ca2cf2346ca810c762374271883d25fe431430344bb8036061c0c481b30d962b445638a5325fe12ec4498885159e2b14193c75704cb0dcc5f84189830e06242f68265064e18c45358a79074e0f24a23969d1fda4a7c53446319502237c3f08eff15250c9e2f6801b1faa01141938b5320d62d3a193c045150223743ef93e301a6099c60942658312061c132832714d60accbe1432787ae5c4c54942658bda0b6402f8fd50d3601140698267064e2d3c1f082cd06e65b0c54041bf87c20b347db418980360624346906b14be2b3454088dd16361f7c79341898036061c0c48a5914a60f2cb8941898bd6006c0c38045031223745408265158e1d5cac28b092a0506262f5801b0fbe20f49f1905f2bed061e0c38a45030e006c68383b50c6206fc0c48abf18d2162c97f9723110a14545fe41bf94ca2ca497f8edf037d18c60c3801b1a0e18c42f686b9157e011463387570bc256149688b9b18911ae600d8d07030e18c41eb86dd0e3a165435c97b315451c76b91823d0e9a2fba36ec01b1a0e18c42f697350dba1d5c2f0958525a2200444295430c0e16545ef46dd8bda01145fa954310021fd4784463194ca2cb42f58045164a1d5c2f0958525a22e6c587457d876a15f44fd89c52a26335c4f7457d80362a0446990031ffa5ef486e95ae830f341c47f83b50c62061c2be86dd0e3a2dcc53c858b25fe5c8c442851516911c763ab968714ea1a6c06997b128162d14a7d8b568dbb17b436e9687176229e236eca75008a2db22bec1870afa2a0446e883d25fe318a2bec1870c6206261eb9381135d061e31885ed0312061c53c804516e21d5c2f095850a0e168c59a944121c5061e2f682d900be0f6c1be83b50afa0b340c397bd24d251cc80188830e861d5ca8391bd14e515f62be87572b0a099c069869b14d253ec536469b87662f2a2bec57d14e64d34534457d8bda01145a181172a8630c48a088010dee15f20c4d52d0c620b6402f83db076a062434d82cd23fa061ca2d469b8bda1a6c3ab958504ce31bc06996d70fe61fd47fe888517c11a6e2f68a8111a623747fe883d2a86541c5fb41898312510cbde41898bda1a6c3ab958504ce034c76883b116be062454e469b95020ec435688d31ebe3ff42c8954317d518c61da801b0d3618c436e8ad114a63b7c97f46ddadee1b2a318c69b059a0df41da801b05b2017c34685eb030e18c4a398a530eae011456741878ef60b341be83b50eaa5ae40c385a321411a6e00d869b2dee1b2c5688ac507a22b52365ca810c763b4446e84e3107a541c97f86071646298cae88b0c8d37006c34685eb0d36294c0228acf0eae1784ac285070b462cd4564888509d6182234dc5eb0c63006c31887572b0a2c2431d468d803624da318ca5f008a2c6a2b0c0510ed228e45aa44d9803627921c7c77f14450db61e485ed022e511c1b092310746162cc11434797a25a1c5ea43438bda3f541e48bef189e29da193c5ed064e541c6098fd5151629cc1588fe8864f220c442888f1ffa1fd43f09543064e3bfca9f43279e262a0a181d50725fe2c8a17bca0f218e27ba167c9e3218e276a145c0510ed243dc51d8a4d13f617b484f427b87920f3c50542458ed22d545c389d4836717a4318414d9fd61ba209fd0eb2cbd04e615982af127d03c62f286cb2a5d03369fe872880ab47f43aa8751286a47ac9ba93fd245d006e30082d900be006c02a80cd00a203c415b832681e31da480a83bb042e1d5c1f38139015e02c4078830304ae04fc9f59706827f43fc08296d9005a06bc2e98ea281e302c405780f127d65a9a078c3bb042e5b349c180f08273405426c40cd85b2017c02a90150776085c00d875707ce0a2c0668bd90eae0f9c0d885d300fe16e4ac140f18776085c1f384d9019b02bc058968480ab107400d82cf05b2017c3ab83e7027203c41b9828b00aa222c13d405585b2017c1f381ab059e0b6402f801b07ce1d5c09c80f106e60a2c0d99203287e04fc066814d00aa09149038d3e848b178429f8103048904fe00d82cf05b2017c1f38757027203c41b9828b2406) (ReplayFast.packedGroup 6 0xe3c145858902490c964f4858913c10c8e3ab84f508322e840d489d5138647f4a8989c884cb0114055801b05b2017c3fc8055251a04542c0952d0a0e1d641818a4713ca099450f4303a7fa0b341b991fd280e4dd48f5922e84cb2744508838b13ed015608a8055015618744d7412593aa27ec1c58a1481e3279c2c189e880ab011416c805f022a160402a80f101565b0447d40f18bca0ef4a96869109ea065c078843d092a106c26a93fd0e45015609285ed022a160402282d900be1fe4055805504ca292cb598a29143215bc9e7426585b2017c02281150b02015405587f9143e0994181405586e601543bd87a086070a2c2c7832313f10a2e4f98a0d07162732132c1150b02011416c805f0d220c0c16c805f008a02ac3fc8115143e0f5c5bf85ed0b020a2c4e289f90ade352c132428b85160c8e4e9838b14250a2e1eb85ed04ca0a7cab5856f13a1099627a869105b2017c13287270d4658bc5c888d284cb17b436693172b22097c5b041258156136208ac04505b2017c092928d022a0b6402f801b008a1fe419181b3015604949468513095e0a2c132826686470114055801b05b2017c3fc8125251a1d5c289952d306a141c2d187591d064ff47408b7f0516099c1eb93cb1ebe19743988c2e824b011416c805f0c02049419183e90dc60c9a191c2d900be006c02287f9024a06cc05584af064609945258a29149e407c4ff42658c0e221480188831ffa0b6402f83d7279656bc3ae811324520e3c1d3962f29c23c6431b8a150387181c4418ffd07ae42d49e5939b2b5e1a5432e875f0aa6217c8f9807909490496055804505b2017c3fc801b0a8a60d4092813d064617b413d8607047a221480181c3145227fc50c83a71f6a099412341c38bda181c442900304f6151450f83a72c5e538478c81c28647276c4f6832513bd04965bf828b0bda181c44287f520061ebc09289d9145227fc1e48ee1218504962f6860711063ff409295af273627c451089cb0076134a145cb7f13b627b44ef8daf1385099e51489d907922a22132d62f06462052092c5ed0c0e220c7fe95af273600ec1eb88850fea0e9c76e8eb71e320a7c1ab95eb1392284c09289ee822b1d5c2f083e9266a4f0485c85d30baa1dc49ba941b22d21a2c211854109be194c0829661013902ae02282d900be02ac2c58591022a099c94682650bda0f241d39447135e04f45f542658b22162c00d82d900be0a2c1a183a704c9099e08a80ab0b2a16442c58581008a0b6402f83a704ce17b47ea83c9288e0cac73289ae86572a7c545832b1569099e2ca85910b16006c16c805f0c02099c1a183471656298c58683550dbe2bd21aac3c506c23554a11937110821d0c35187f51bd10d1e2c090f92f662c421a1cb27306a2c8a133c01b0b1616442ca82d900be099414589af04ce5ecc0698a5b06d6359a145c58116162bcc1958b2284cb0f2c2f583611aaa508c9b89591107e18dc34a88e10ec24bca08ac0ab0b220a2c08a928d1825045600d828b0156162c2c88595022a160402282d900be09941a3835506860db497b8c29174e301a1b6cbd5306a2f421aac5950b22162c2c081172a8630c440084e31b4626321a3ca9721f22a6a132c28b0156162c2c88595008a006c08a85ed0b020b6402f87b304ca0d0c2f08757068e0f84166837323fa49a43f9888311a6182427181a908322a3c3fb8c02868f2a0c1a38ba717910d0e2c08601144a30045e7832b8d220c0e1b98055209d099614580ab0b1616442ca801b022a160408b954318622004271898d1b463a7c54b411596022becbd98b02815702ac2f6811507920e320e1c637244242d432e87312311045608a80ab2e460a2c02282d900be306c97b8976822b02ac2f68607110a400c4418ffd2e460a2c16c805f07ae5a1c85a93cb2b5e4e6c3ae865d022604540538265251a47dcace948d06062cf45e783b12dfe070c7af42658eba0b6491490030fea2cf45418265277e08ac9cc430387c2075c1aa40ab86060a2c022801b05b2017c30080ab16424f0474387932b4d02ae58398350dbe02ac5814327a7823a1c85c87710b8e1e3c9ba9558864b0ab47ec43038516006c7ed8afe8517011416c87f900bd099632e9003237a1cc40dfd00307664e648de88310c6e1a5443040458036011402881bf0516099451e89eb144e27f45978bdb203e234c4eb8a491ffa4e34a098bee84cb006c02281bf00a20a2c2f4826511f20f241d3971313e906fe0228051003606fc51e89eb13fa17b49eb9808837f341c0df928d008a006c14585e904ca0b6402f83db06fa014423a951306060b3493488830fc61b82181c5e91472427c4f7426580a2278c84f89da837f011402881bf147a275c5ed89fc837f006c02280511a0e1da4b7b81bf0afa13c42748a3e837f278c4e189eb1d66276a0c3c4a730a9011647f8045003609948fb80ed01a64a340c39355077a0b6402f81bf06060c941938bee864b061c132801b008a4a348fb80d3037e0c0c0769355077a0b6402f8325064f0f84166837322ba43d410e800f03ae21e48eb925d280600fca8743258bda0c9497f950717e50c9644188851ffa400c5408b452dd22cf2181c60106da2894b91426591fe061c022801b0c0206fc4d7858b02320c0cb43938125fe5c8c1c18883110a2fbc4369003271a0c943d68c670e86)) (q (ReplayFast.packedGroup 6 0xc041628303110622147fe900328260a1caf5897686071f8c4c641ef818626bc022801b06022d4c11483d72796544c11e875d03de2cf2180c37f01ea1edc8fc95b12da22e240a892c5296a00842e2806a859f0b3c4c542fba6aa1794ac5819905ef0e5c1cd809126d660cca9b817e859f006c2d880c3027a3bc41bf80f5077a0114300900f0f6e47e41ed94b50b9e173492a95b1258a5b7c1cd914b00420a7482086c509fe0724716428f8bda181c4418ffd28262f32145d36b033109ee1e483a30bda181c8978eb704f6414c4414287950230b213dc3a30bda181c8978f1904cf0ac45f7425796e2160c5b94229969e160c5a8411d879204720f7c11320f105c628f97c28187030c4a241258b02251c2c1858f06fe26bc09289408187011449781710bda181c442900303de08a41d887af2dfe220c7fe82d90036054c48d87f90e8a030c48940018bda181c441823d26f620c401d8000845305c41d785ed0c0e22143fa90030f5e3b8489796ff0e865b5c06981ef00360dfc3fc831b131a14749038e66841b0dfca9685b10ee6468c37386e5284e12acacd87a283df05c42f68607110a400c0f78dfc81870f248978387048e3fb480f82290076030a0f7c3b10bda181c44287f520061ebc770912f2dae034cb7e822b2dfe1d0c5408883003626441bf83b51ac64accabe898282e30114497891903de095c3fc801b06fe08340b84265a10a549a0b8c98d13760f2445a838b02e225fa106c5810b0617b42b7832d0ff20b6400d837f075e054c4c583c9116a3fb4ab583f50346044c01d820d0e1605f212bc01b03de09941f4858117b6099c1bf983525ee42e49e087330ee245a48f586b704ae314c5f183c91cde22d2133c583306a26ba132c3b506f6571a106c3af237a4e643a28229018507be0f78263135a17b419689b30d5a26d45ae869b273656bc04487d083df07bc1064257981a160c605420d8bda160400d820d0792351c45a8ffd1fda044c6c6825704ca3194a098bf484cb160c2b793cf17f1095e1bf8773234604942bd86e7231a0602106c01b06fe160460985830b1e2ffc0928c1483df586475589ae837b18dc0e141a9a82626ba0bac58316c905c61668d38824b54b43b991a3293e509a074c12327210346166953506622e12058c1e3052d011600d804506fe03e48ea80af01622e1418d80d1200e03a43d340d1808a03448ea4115858a55da07cc75109dd0346022801b06fe034475c80a5050e0a3c77440e982e24552068c0af01621a9a022c3e7003601148fc931301ea403c2e681b1221e452c015837f2d7e060c3ca9134808b006c02282cd025e40fc1b895350dde4d8c2e980af170a05f40bc80d12f3200943c5404580360494074804507ce4d7c1bf81a90eaa235c72c8e25040607a474486631c6d03a607480f902d65e62022c12500360f9c9af804505f616042e2817111c606ac30380b1111e1f8400d81750b8a0dfc7618ec7063604543ca94690ef9049600d83e726be01141bf82fb037a07bc0c180f9024a396465e82011c4907be2c085c50c0e223c3f0811503de396465e807f03ea0804342868b1c6e389492681e283df44d4a87920720c23bea0dec01b07ce0dfc0de8183030203a407c8311060204b400781db843a0e720dec7951cb2083465e41a986360094092c1c9243e1f943d14115922a261c9e7897881e30ab4b5840e59ef23b3c10181e91fa2198c785404580360f9c98f401b808a0b6402f901500aa23dc02a804501ca0b6402f94850036524c44a88ee81cb0b6402f80452f82524c02a801b11de09ec47c85e9120a23dc055d69d2825015602282d900be405402280511fe2006c16c805f008a5f04a49802f0296015414f8ecb25fe223c3f094091251015600d8045005e052ca4982d900be5f0402a8051077603940428ecb25fe22143fa80ab1982224c52b40e587d20eec10b825d0d82095c286944d30ba54845d58a41037a0c3444581db242a2ba2055d03d14b1015602282d900be006c80a9493005e052c765804505b2017ca49858b202a5f0400d87c711263f6c57c4045808a015416c805f024a02ac0728581266a174c9e4848c81cb015402881148157049402a805101e24e340558a7f147d02ae0228055024a03c49c68313015616242c0801b00a206a41b982cd05b2017c1f087692dee144c1eb926907fe1fcc469860916fe1ebc432869111621d748a193e71ff604842a4811f11d220e425980e5139d02ae00d8055008a014409280f1271a06a416c805f0ff2144c05582668353278c4ed8bdb138503c602282d900be1fe402a8051003603c40d4856103de27fc50c87ff218d07be02a80512a2628420d4c2cf13da54644ee40f18ed243dc51d8a4f01e2288a092c05500a2045430e8b78822b1da4521868681e327ec58a8a148157011416c805f0ff201543b4801b2dee01443038883110a238480182cf07ae08f49f381130eba48a41c781ef05ed015608a8581008a0b6402f87f90156006c300805507d21b8cc1a90b9266a4f042e9877126ea506c8b4868b0eb21c8c3928a2501e2138c14f8ec480ab045402280ab095e01549468265024a293c27d858909ea28d2092c0450156045402a875700360b6402f87f9251a09940d9858106460c9409283e1059a0dcc8fe92691106182427181a908460c0c3b790fc824b) (q (ReplayFast.packedGroup 6 0x2fac4ae8c1306b20c42192c301032e36541358229135e17a49e886c5134a60244a34313845201145de4311982623545b24229832e0c04bc8831100fa52446ca8313172a30541148b668627065c8aa831100fa044c97788d310da52bc8d943118602065c6ca89af04d64f4436285830bd25d14133426b860609aa0cbc9ad136a065c1888313135e0c049b0935f072251442e7936527ea2dec03e85eb18661d74c0787b88627160c1894311832e26d462189af0a0a160c133831125de21a446980d311c24a044d1897d2a7a1714191c3792c650c462c1831104cd065e18080450bca0c0c191936126be587c1c8819726d6011c029935f072204c49fa8ba32a521e4415e96712cca2fea191c301136a26bc2c1830306271f6c03e43118bd65d12181d6350606049cbf5826086070f9cbcc81af01ce31042e98d04845308a45f64301935a0bee48c960304cd0bde54d928115050a3e9408ff31d4d09f667387e284f70d644234267808a25ba12bc583231d08a6151964682eb47ac350413da32e429c24d40c1a50225f2044c1230c55011616c80450286256c03e85e90036022409e80c102ea181c44787e1202e24a20bac5832bce24c2060cd070036579c16c8045028603042c1808900fa24c2060c01b0dd60b6402281430bd2181c44188e1076a04f4044801b00fa256c49b92810182497c52b413d81120b64022807d1241022612b8267045205d416c801b011203d402281430a8a04f416c81430b06256c1e9801b06fe3ac480b9713107e26e47fe8fc9282625fa133c22902ea0b6400d80450286256c12b95e70b0617a413d4257845205d416c801b011203d41de804512b60f4c0a185e9047a181c0918885111e400c3f0901712ee5e9cb7f42298452095c16c80450286160c00d808901ea15144a3813d8eae4e34a6c813c84af08a416c804512b60f4c0a1823d0226048c6c68b4084530b6402281430452160c0448947271a09f2114c17505b201144ad81430bd2181c441894f226624fa0bac01b0dd6022616c804512b60f4c00d837f028605d411480890b12160c13395e7152a2a7c151971325c62adc3a1954e811308a4044817505b201144ad83d3028617a411e86070226048c4478d8d0fc2405c5e6422980364cbc044c17505b201144ad83d3028617a400d815304ae08a419080890b0216242c1826707622a4c151865f143a45d496c92e309c62ae4552977d1555099e16c80450286160c4ad801b02a60ecc133801b2bce304a044c5e90c0e221444790030fc2405c0448a9b2df20ec40e1cf5f0d62070a044c5e90c0e221480187f511060f4c11e811f26f602a410983b3277e0bdc04491bd0e8a000213dc9bb143a2632133d017204a099a12bc229076a497c00d422985b201140a1801b0452160caf389bb2a2625fa114c17505b201144ad83d3028608f40918911018226120bac04502ea21bc16c80450036050c11485832bce251a114c17504520b64022895b00360dfc0a185e90c0e44444428883059a29ac5a997bf0a2908a616682d900360dfc02281430a8a0ed4b22822927a61f8c12b973514e508a61ec83b5059a220c44292690a2a29e20bac2d9008a256c00d814304f608a4a6c8175051d08a613d82d9008a256c1e9814300360bec18095e70b0617a42a28229168602ac5b7430187a617a411e86070246223c5a38b3d0fc22f5a17dd32f00350a3e1e9828e84f70b64022895b07a6050c2a2801b2bce09ec49e42f7876607ba143c3d3047a048c4be420d91a623747fe87df0419099e1e485ed116a07bc948420d834207be7fe8fb8827b17b4092860911063ff44d7941312f90496362940b2879011600d95e70089030e9408926808b0114497801b01860494180820d0036030c143837f03de26bc09e80f5077a099c17b93552b160e5c1cd82fb074617b4303912f11060a7c8458984841b030c092801b0dd60a1c0f789af041a0c0684a933485ef0bdc17dc58312fd0bde2f6860712f64c744c242678792544c091823d0b0626ea106c977079e544c0919569184507be00d80c3050e0494133813d03de08344bd82cf855a4d6a0f7c5b12a5a0dfc77880f5077a07ba106c13d04ce006c06180f5041a0b3c1bf83a3136a52dc4d694e10e86146c28b835f2d964d22167c3a32035099e00d80c30dd6262a09ec0c3003604f44d7828704ce0f240ba828e84f7544c09182570479099e061801b0dd62d3209ec01b01860a1c5a0801b018603d409286eb041a04f45a641efa6aa1794ac58199072e0e6c048936b30665a040bf804b053a1ccc9fe413d8de6098c4a7835f0ec9049600d80c3050e04f40f789af024a0f2413385832e2626e2133c3a3079208f4897812304cd0496061801b03de0a1c09e89af04f604941e4828f847a048c49e427b84fa0f2413d85832e262fbca898c6684f70f2413d823d0246261213ec27d129d0a1e07a83bd059a0f8400e938484fb544c49e413d83de0fbc00d80c306fe16c409e827d1de203d41de93550bca562c0cc82c505ed09f61d185ed0d8a182432f88850562400ca7c89a8827b07bc1f7801b018603d410685b1027a3bc41bf85ed077a0b144a78b911106182417d86c483df006c06180f503de3b0410689af04fa3ac4147427d87d20dfc07a83bd059a47f49c2956504f907be00d80c3008a0dfc16789af03de) (ReplayFast.packedGroup 6 0x99634c86d9106622e206fc98b01be251210fcb9304d6317a06fc265043e16c42fd8773062651f4283914f0256037a189c327008a25bc15683c925c61d2c4d6421f864e011413280eb135e0d1c80f89ad2d5225bc1aa829f0546087c4af89531ffa20fc753421f8626087c35b4355a69625f21a3c32707920454b8989af203e26b407b872f07923b1497187430249099619383a3022a0d1c4d785b1136a0d5407b95970b4a44143a196b10f5a0a7c15188d3296e3ff44708d1f04ca254a1aac045055a5ac44d6874b12dd0d1e19389b5055a0f24ab5883f1ffa23841448fd886870f2c75b432b899e14ea169c3912979085627198071ec1076e09482d2823b239440088850512181a08ac115123222b44d14115931604541958919023a0f24133933b128a5aa40ed897c823b246408a832b01d6011449289212c0624c4b548927078a076a08ac98b128a24640228327136a25bc2f6811509c604744be83a5095e0de410a89ad0b7a2e844cb9105064626ba10ac3c9074a574c07187f3166208543ee41158c12221444787f50fc23fbc08a8cc08657262c19383c9215226ca193c0eb125d0c9635988d305963d7a191c589038509b6b3d865f04da5b3a189c6e30b7a4cd42e985cd2c4e1a2c9b9872486230de4099817e860b0e949c8854f17710c060758acc85973ff44708289af1256ba13dc045166d09ae97b8bea823b2bf4753811d107d08be1b2886a83b70e94164826a81d30d6407441ab878e2b7c8688ad6832f03ac0228aea827b574c609412d86f2599c1f08d51001d049e6dc82eb1f7903ae015819701d604f49e385bd070206aa075c02b07d617fc0cb822f2c0e0114093802b01d6065c1e0822f025a587c0ed86c481d700ac02283c1045e065c075812d2c3e076e0ed93c684c306ac9e340eb824e08bc30084ff01d508be01593d1027b049c362860109fe049c3648e76825b47540154127805604b40cb80450c0204f42ff83eb2a3e455409380df0a12175c1c0822f082e592caea919f292a5872096c197005617fc1f5826127da04b2130d33f06065252117c8d10ea61a2c21186bd0ca649bc29f421dabb202920f0d4c520e1076e1f596a9221a02920d5d5d511a104b6096802b035601141e0915507d6454ca47412d805606ac98485ff266a01141e0802b07d617fc0cb8601027a45542f0812d024e454c06f915d073a175c10e907504c2109429f87892b26587426b80212c9d06ae9e3802a827b16f40cb40df8bc217642548d56805700ac06f93f5135d037e06f8197005626bc02286d70bfa04c48a8875d136a17ac9af83c30f72239480188550f5d03ae160938f1e8d037e0cb802b135e16f42f085fd0262141c2bb9151230e129c2b4402b936a065c07583fb072652a41c880f7267e4fdc022802b127624fc2de83230356037c49e402b936a076c075813d005506ae16581aa827b065c1fd839101ee4cfc9fb80450b7a0c8c0f0822f027a089c2e9897d035e037e164835901bd08be4c496e52a3225da09ed33f01ee44c434885bd064656c41fd839329524534117807b2296443c165966d005a04f41f8422f87f60e541c893f7036206ac2e991390e8608bc14f957f2ce108be1e58d72844f16f407b85e3227214ec3a9899a83c325b45bb896683b7065cbcd80eb928a24640758bdb1345071ead4911f299503ae0758944822b0ea41e5975f044e2ed2075c02b01d60454271804507024aa415c807d2cde3af448c4115808a00ac07581db07ba0e0495482b92a660e4c9e1891900fa065c2de85e1008a18048e980c1038e239480193992dfe1a8c3a181150f4e376478a41db92ea0f741c092a9057254cc4b28393278626140ee949a81d7262c022819701d61b5c0ed8919032e16f4271804512de0a3c5d0897d025e4d8c1bc982683b717a43048883110a23843fa90032502076c48989772dae5bfc37780d30e86174c2de919083b717a4304888520061fd4baf89191dc21eba08ac5bb2e2103ae2f085e9123e25d42de80eb0c124c8427187ca81d716f444281db166a26142e986ee808f531c4d5402ba962065cbcd822f00561bbc2ea85d306ea011c9b1402b805625f2023c12f032e178430085bd022a0604075911d008e58749b986c70c4e0782117c02b12fa04bc0cb86010b7a0de408a80eb1035078615f81e10609076e441888f11c21f849408ea7132500ae0158381082a18040cb802b070204541ee85bd06421514075812d024e51dc0d885d304f61d3c1448601032e0e0408a85bd01d604b419087a503b61a240f1822e851351743c3427b8702065c2de899d08320042015c02b1035076e2a286010a0250f49308fbf1f56152c7e540ebaf3203ac0be41158b7a001400180fb084a5c7cb36850100424612015c1970b7a0c840228115078200ac0ed9799001603ac285817b2b2a01aa0edc3e7024e098439c81da805701140cb83c10ea61d3c1f385bd0bc218040028007000610946ab87390ba6175c8ae839d03621b1c14484d7298a1404015802130aa0fc208ac1970b7a0c842a2827b022a0c04bcc80eb0a164642180c3e7024e4ef4a3b91910ba606c208ac19704f616f408a979901d605ea08ac19704f60f9c190812d024e0984a3b821d022909ee07d8425145509ae1ac882084530e8413d419786260c040cb826b045252441929791134a)))) (q (q (ReplayFast.packedGroup 6 0x2abc5589298880f0adc822431388160c4a1f2c441252e18a4739426191a21a2c1f585ff130e2634130841f2cb2126a16ac5330db65b1c1bc877507ca4bdc852967f0d160b521ffd13124de064a03bc0770bb10ff670e97a91b25033660e91910e9e033217ac3a9036e0da417a43a3ab925c321c7c35d2b850bbe1648213036e0d6c17741d98b160762129c74b0b06094a1c6c35b07a6350a1c2d309278d04a609487e6844f089c99f43618dfe5f0a0e1c5e903850d1e7fe88e11c26068c1389316864b0eb419243278bfe3e72191c3c90b124c847798a8886031cd445e875a85bb0b2c16e42fb95c21f5456d42698a8e233c25a826924450b6e1dd964484d30e9416d826905bb1fcc46995db1fdd0b6e16d82dd29310bce167860885af0b6c13442cf87562214afe888e85471dcc2d892c123b509a61ea826885130e8415392f084f75f8c6044257a0061f520b8c3a70bda5f0c0b897c720d903461b880d084731da481742358772101a115c5810d7504462a2811084330ee445d414582a605120d4c6211ed10006112800080ab054c02a405f85b2017a0a1c2d90285033e06782d6832f024c10c418b82a60e12028c15300a103ae1e38fa281cb0a8c11a40e18b9a1b0a06fc4850995021e1c08180808f138c30488850fea400c0704017928a000600080170b760c9c2f680df27ee0e0404380e52e425e743a1875d17b65bfc46988dd1ffa23843ef883d27ce5bf430484e31742011cb549619035225ea072c327010e000400b85bb0bda2f6c06b86090c7622144d487f52006178420c80e19e1e2cd206bc4e317421b1200bc087064e037c000801717b616f41c0804512d626542f080d701c22684b54961912f226bca0988010fea400ca658b35223e3c3a070c96b0b7a494c0db978d29963b3c4bc88e51002441414489ae81af0c9c00b85ed133e50f431d401781be0c9c04380010b7a0e0402280170e865bfc46e883d264226bcb0c85ed075e144c0a99253220a035c1eb820d2f1a25f206bc9752f1a2612043c0df00024fdc48c407fa1da402c007400180fe00045b2407f800201fc043827b01be03841dc8ec12532603406f83811272253c49e808906b6073c06b89ae810f021c00080e184f6580c53840d788763bda03fc301000326b406b800101be01141c0979d2e42171434887350c9e01fc1dc8ec11542497c3f2843b1b8101fe00080d701be5c842e2804507021a4439a864f0c8e188c31080eb01ca26bcb0c80e101460ec4b9087430f5a23743ef88d311c20e04bce875d00fe062c9f395d3123d062e484927f125901fe03f892481cb160c7bc8fd104063b3a070d6190d2213d47bd872305721bc206bc0e105f6000406f85c5070217b41dc804504ce039406b89af2a3a062c36487d92cca104206bc5830a0a095cba280d3068e035a072c0df0702099c07289af0b8a54740c583b9008a59944d184e907021714a8e818b0c0258da072c0e504ad038617d80eb01be03840cb418bac6a415c048933881c33b041c083b9126a5bbc49b874b25de1ab446988d911c2209c973892301c20396069956d047103861ed83b107fa0a7c0db82f319c101fe03f896d121e160c0459377135e1fcc1c09619264e35844ba93db12cd01fe167890e8003456c06f80eb008a00041dc932307b25994760838101c209f403f40e1924a25d44b380e5011216c44d740d7a3c226a2043d03501bd0006000807f86c226ba000c07f01d601142f487e3110622147fe87f520060e341d795d32dae4ddc0c5892512d6035c0708323010e504c9cc91bd0e8a1fec4b3822b25ee00041e9895a871b011413e890e859f2494167896c87170e2c6ac823110a50e2e7648c3d1e950e1e937920103050396072973c870717b4389860686c316c47434347a18e234c2588312859f17b43da40df81be262a10fc3d726f6153c7fd40df81be25120ffc36526f1067e0ff81fd1a4d037e06f8b8b04ce0c9c06f819f043e405c7538347059e60d48688952868f0c9c1e4956b07464de406f8045053e0d5c8a69675218e57ac4694343aa7a1822189d0e9218d04562f5834281bf04540cf83470b4a1d0c07580df16260f24189434781be269402280df12da03ac06f8b1307921d2c189c2ad25c5087e1d184bf0e5e4d6a0cfc19f064e0f2408a821f0b7a03dc1b0419f935e0c9c1e48313043e0e8c06f83472d6e0fdc41f8ffd2826067cb54897a833f0e8c1e483f71082400c022819f042625b43ec87aa868f0c9c1e481150626087c2de80f701be01141f4834725ee4cd437193c10baa1f043b587712baa47ac8b486a10d464dc44bd835912d90d1e1e497131351087e1c18313068e26bc10f901f22ea2e4a10fc045070e0e8c25f8263203e0e2c9e0875d259e087a1c5c3c916f90e1e80f8bbc868f0e0c1e4831301be01141c38c53176e0d1c3a5842125c62f9415192f717190e1e06f901f18950e0e0758b1d01d60114575836d84fa2c6a1aac3651d690c4e4d7836d07460b3c19280df062601141aa896c859f037c16789aa86db037c075892d126e0f2c359969725b10d8686386b311a64dc47fe835721e10d561568748864b0c94863431387920e8c80b83131f4502b61e487e30a0a160c441885d1f460e1c85a9221047a1284251803b0cba02b21a3d71318b10c4e165883e84d717a44c385890c0d) (ReplayFast.packedGroup 6 0x99c04b809900be524c0778ff1020224747c885830b1226e43c1899e820302544ad8267012e02640778ff1292617b41e382ab074e2f5cb4e8fb5107e2104a0981a10b061fd408981ef1b1a2442077c0990776017ca49895b04ce03bc4d482a70bda0f1c762909d25b23ed441f87e109663ff42e58549034103be2f683c705563b14274969d1f6a4b8ca0985830e8625ec95689a4813302544b74097808a005c47a4095812a03bc1338367012e60d49e089af1cb2162c3d4409781de02540a9965d04ce03bc04b95471faa48cc1e281aa812f03bcc28809704ce026404a8097135e199455640998bd235342c5855114a9025607781010132551c04a4099812e05140778153020247548aa83eb04ce014416c8099135e524c9a3936502760f0411186bf073a1ce409285e10b464a4a092c36730a22adc90c8a728133025c30080ef0202475409280af00a2455408982670bd2162c093821d1126181c48888850eea0c9cac091ed20061b9c6fe84250132617421d41278b160d9c0a982d927a6221c3f8818f02d104960778153234a040613380ef02a604047ea95472926105a080c0ef00a204941338153012e0b6408089af2346049c2f085a30a0e51f4aec9292824f0404a499851079a2982092c267028a03bc0928fd52a8e210ca498ad8824b03bc1338097028a42ec080cd4d121103be47f812507d617fc04b8017005e03bc46894f127a24f1c1c283ad0202049c00b949304fa1a2c2f482d90ae6453416792231d6e0fd4a0893710c124c8425e858110821d0c27187a70fea5964b8694d501a62654c098998824f1d744868333122104060a28017292653c49e8908704fa00bc1c2828312aa25dc2de81cf04c2162478540ef824a03bc09394910202005ca49827d0bd226e44c185bd078a035c1794101824e005ca4985e904fa26b42de80d70c120accb8540d781ae50f2077c14503220eb40d485bd183206a400b94930bd2180407785e1042a41b4080860881df005c07794928353005c14194928323051404b8a92824b049413388ff125e025c00b802f0366246477986070b020b5420f4125824a524c1c6412584ce24bc2f48125024f025c48c41259de64f4c3048581287a035c7574101910a1a8c3fa8b353032175cbf340ef8bd209ea04dc27b1321025e0778267012e4f444ab94f1135e17a420183670b1615cc1234097813603bc0c885ff04ce23fc028836730a206d404b89af0a0e42642d184a90351025e133809b01de064447f836730a206d402885ff07420b640a286010b164bfc4428887111e400c3f887e10f5a1ebc1fc87430d464e3c08080972816049488f85011c36049ca8881d2836b0cd490c89b88137524c13384030bd20e8402883670b164bfca17809b048e221444780d30712209480187e105da1ebc1fc81b50d460a7c12d440381de064447f41ffa0f6005a077c4030976005c0ff80ef04ce23bc02884852032240c28789af0aa2224c49192f7124d100e25d840301dd12ee49780ef1fe201440ff8267083e5aa447f441fa92617a41d080e912f907fe077826703fe005c201841791de2484be689348807005c13385ed11fe0e841b38d4d27225ee44d741ff84ce00bc7f889af0bd204343628609111e1f841d081fe821b24d4bf1892c81df0b6407785fb0ee600bc0ec80170bca476c14d839110fa0654c129115021a03242bc857f0b5a46ba1e6c3c9002e0cd4b8989b92022241219ac01711e261444a340ef935e09f44d64097843a10ec04b833501de512219ace292816175c28096a483230fac2ff82d9002e54c40c842b19fe2005a141c27d1319099e0a2898a843726e4158894683b31da40178016835317ec84c88ed134e41c406987431b9d05160ec928504ce05140d496192f2226bcaa38918835305140ec838d076e56920a2c1d907be05141db82b50805051620f9619135e162c16c821b077205142f281d9033206a419a92ff110a400c54089212e460a0c49e4335926a25341b481b72e463ad41bb8bee8437107c0a981d92c320a0c4d7814b2a8e376c08c890883b312fc03e85ff0976054c02f81a907be5864bc894f1082e43244d781d90eba551c48883cd02360cd441590031bfa0edc10d44bf8976054c02f84bf12b6586420889ae897f12ec25f802f135e551c0a284cb2a8e416c97f890d110e50bc1b487f11015132e7f88908897f12ec0d49619135e12fc497905b25fe381449c44bf926a416c4b144bb871a12ec03e82d90bfe0edc0d48d84843717fc10d441f883e23fa25dc41f071a5864b0d8888883f4afc1c6c01711fd06a661f9181035258644d783b907be12fc84d84bb028a17940cc929929ee2f0c2c5838d1702248a1c6c38d083e1f5c49344bb897623fa208d05b124906a60d484bb2cb906a625d9619035212fc4d791810822052c6ed88ff0232046c572954714ad12fe61f8044897730fc00b44b1a93a5c5a255d3d100f9128e39a87e50f491286663854f191e378c0fc8ddc891b4d944d744858d2213d4b1184190b725f1424a804d26d6434cc2c95e0833344c4937819888eb5b84a8a443d8bc6598a21dd61d26a216e44d3428387be0ddc299877524da4a641418ff6884301240a443a3836e251a16fc3ab05b206d490882df0745107e0db892083b3254c47981d912190e364ad838d12f910463ba837707be)) (q (ReplayFast.packedGroup 6 0x4ac400b411d80560444000807d05b20474097837526c6587cab8810f02fa05e42e294b2823b005ca4980010222077403e838104fa526c4bf41118056262c47f800100fa02641ea85eb002e524c088827d135a16f448c82cf264218242718ba1132d044600b949307420f542f5891902224f6430495ff0f7209a44d1411187420f544418885111e1fd43f0970d07ee0b5c1fa40f5802e524c4898253131900ae000807d005609f44d681ff11fd03be9fa82348057524c04a802b11fd03ae04a818b25d2247caa39295135e1fd45d3888517322682054d851012a318204bc0950ff5022604a8c1a80bf524c2f4890912621f8c13e825f110a249494083bb0a2a249a01dc095126d0006497895b0112000401d85ed00be025c4d781d90bc224645d392d1110a44ec3034097ad0e23fa02fc05f012a0234483891f022225d41d680d9135e0e0c5d386568003256c04480172926054c01d851300020264a8985bd012e02a448c897d132e5ebc191898a81ab17b408e40a989ea2e8448c40978076022404c80d5002e524c1e9951302a6144c2f68097076608348de8743015225b45ee897a812f243c1dd809681ab000401d80890132005ca4981530a260354054891881ab524ca89891712f604ecbd7898881530ecc1e985ed2b7a3ff447082cb2b5e4e6c3dd87b927a63d7c544812101521b54369875f110a1abc06a861e8113256c01d80010112050ca4989af03b2005c1e985ed090a02644a2896f11fe265c1d482130b2a03ac30397231316220c4be837702d102260448017008a151401d800101de03d425784851206044482d801711e20eb40e14111812a416c48340f5802e014404688fd064a23c2044c08900764fdc82d88fe811300ec0008ff100a223fc04c807901120e9c1e980eb0596162441f969507ed02261df843d011e16f407b85e30d224fa41d397190f5a03ac2718743059614f441f850b176a1fbc876835702fe015ca6a4079aa260efc21e808f0b7a03dc4bb837903b61fbc18890ed009609ac96d88828077256c4d6803b00f200040448045002e0e62044c3d729261f8c044858311062214447937b047a232485a950b0fc2047c3b1875f04e209f484e81bf12225ebc48940798bda02543fd89bb123e01141dd8143065a1f8ca0988850a2a261201dc00100760ac402f8399135900ee088895b00f2005c958803a80f307644d7805100be240413e88f4807707644d7951307ae17b401d89a5131a25fc9f483a72c5e5384136837901d61d0c27284b30596266441f947107ee1d745dd96c5228500ee00b83bf03b226bca8983d70bda1f8c2828583110622148f9937b047a232485a950b10ce400c03c86990076047c3b1875f031203d47da898912ee10349c241899f6a6192088c1d9135e025404689bb12ca005c13e87e30b060f4c1df8975110a08f407a9003024626147b393852fa2264a046c051012a241a000c001012a24dcb77893512460c64973892d11d220f404689250036050c3f189312642379c20c892a811b0254b778001126a248c49b92e711ca400c04694930311023604a96ef000224d4491893725ce23a441e88e520060c6449687e312620eb436784e309d62da44954001811a00044ad81430036011404a89c12a26260c166811105b626e2088c0951382544c4c182cd00360dc43f18883111e542c93487e107b242744c8408d80020b64088801b011a01141dd809509a1025e3828910811b0114112814312b6006c2f6809725ce1b4447288e92282201441e811302424e6c3f180a91a8205c40468581131a52d448d409792b6050c00d80951376160c04b90270562247a04bc0950286256c1e98583047a048c4c2801b008a17b44d584b9204e025c7b3891e82d30f6470940d58fea0354b864145812a2aca000c00112b5049eb208016800325bc04c80011366524c04a86d10176251415281008003026400084af024e26ca09dc3ad0bda03ac16e8304824f0eb42f692e70da21b3c6a088e511ce23a48a08f050a9e15342a49003043e1aa4352870110721eb405484a50e8e217c0e8866682030afc7234099812a26d2000c95b0bda04940ec89af012a02640008101024e25b44d48e0b04fa4b9c8a089a511ca087c09093f70152023448b4127813207644d783d302020e042f681252a260c644b98983075a09f41ec89b927ee24741a395bc824b02544d589752fc62702080c1d9135e17b404b83a7020225bc07582cb107e0a22080c09512ea43644e083a12f9502660288095120e241418c88fc812f02544c9899113120c644aa4095812e02542558099008a0eec04b873d125e04044ad8099008a006ca49809729b23aac143410190de0262077c41111e9025e04b8099008a006c0778101012e026402283e92942006c0688145292617a45f78125024e3fc460c891d0c9624d2092c8831ffa504c49a4101812e0264022801b01de0264022801b292617a408081250fc6049c30484e3287a2464c0389ac824f1b1430441258202025c04c801b04ce01141f494a101a2524c44787e111063ff40929413279e2422092d1b7124d040604b80990036099c02283e929420344a4985e91fe21b14304888f0fc22214801863d01f31f544bd40ef86fe03e425840d187760dc419880d1059a47c4a9a87d2812f025c02a8098812f025403e892f012a) (q (ReplayFast.packedGroup 6 0x2b45da40af80f200ec02a802b012a03ac523405580aa01f49e988850fea5c34801828d2bae46f43a182e30b7a0b7c70e405580aa01f404bc5e90056181c44188e12db5015603e85e9002e00ac0008095151a181c441888f11c21f84753980b05ed00ee03c809700aa03341d58377007617ac3038885015e3d7c3519003237a1d0c3fa9295303200ac53e970d01a602140e388fc807701e402a80cd016626bc3b485070b4617849b78b352dda00ea057c001015e524a066c097015217ac0668607110a400c0158001175e37f2066c377206e000202ac055012f03342f580e9012e181cbc085eb0c0e22143fa9295143d025e07480cd012e0242066c0a901d202544838993019a551c24640e980f216f474340cd812a241c7ea893681670254aa38906815300ac0a240798002033403c85eb0c0e220c442888f11c21fd43f080b3075602a494a98192ba64a040428a13002e3d7c14686a31f3e32845e740cd805601e42f58607110a1fd4059970d031e01e42f5860701660154bc080790bd6181c44287f5027a02ce01580790fb6246a057c2b5076e5f749e940ad86ce2b0a054c07d0056181c44287f5031e5c3204bc3a1005604541b389c6812300ac54940798056025a028c051005601f4a49824480ab00047968016805700ac03c805512dd00ae04a8079031600040488367015202b4057802b0bd60f2cc2d883f108221144709003107a4bcc3ae824729c24bfc2c08743135e58ec283814120ee4642015c001012a01e40c580ad015e02cc054941d01220e8407489af0a0e17f42d1936f21320334253884122de400c8a7802b29c103a61b3809525fe223c3f096d507f102b6056892e816702a404880790132616c422883d1082400c2f58367079602540c5937129c21824351874309c6518ca1e40af815e5672054c079015217ac04880b330b502a60548078819b539404a8984815b03340568001012a01e40c5809107420d9c9bc883f1a9a098c4d780e9090a168c68f90852fbe08ca074c09500f2062c0568091019a0d9c1e485ed090a2e0c4d040cd812201e42f6836707424de4059c845107a0442056c09100f20d9c1d09379107e23842f6809925e61d74ac886cd019a0f24b3c80a72722044cac38d4d07de02540c58001292626bc056959d0336233405982c505a645ca066c09100f20d9c1d093790bda211441e95071a9a0fbca49821b2865024604a80790316179402a800113160ee4074941d0572033407c8091135e03bc24285a30332054c037892b0b2a1722048c0f90122033404c80791316000407482b9012a062c2c595f525fe221c3f88927077217948e58ca510fa440c06983571d525e6207cc091019a026403c98511316000407480f907a226bc077893081f3589457940cd8122000404a8079031603a44c580992d0e26bc1d69851057250741dc85eb01f2141c24285a32b8e2e441ab88231106181c304859509c625f44a080cd059206dcb0840f980020ae41ed80950316054c4bf9723042259cc46992b7219502464c583b901d2024400040b391c23ff42f2939b2b5e4c5c9f380a702261b343ae959d119a41dc059828a81d326cc04a8079031603a42c589af292602642c889ad128a17ac31d8a81287a2364acb9585104e034c3a182f481d3262c04c809500f2062c00083ad1ebe1a8cbec85eb0c0e22148018945150226ca056c17117dd024615c929c80f323fc00080172a6224bc04c8001002e01f4a98980b00f202441e58217077e00bc04a9513015a049c21e93eb02e204045f78967056e0dfc3ab93892c8a4c2ca38839705a2535c95540ad80fa0264a898001002e54c4c058079012217a406a900301d23fc480a897b12fe03e41d380ac81d3035480185e912e205c41d387af0f5a160c05681bc812325a449490152a2625da03cc0910002005ca98807d00f20f2c14780e90202249c00080172a6201f403c83a105b2024407483bf01ee085c13180d520061d243d787ad053e1a8c3a194ef04b1040600b83bf087a023c9f585bd01ee049c2f18001042e0f840ed812d0a061d7418890b32a6e018c15b882e81d301f41b6807d051e0f2c1d0800104c609f43a4897f053e0de41b28ba880f3024400080172a6201f414180791251024616c807d0bd2000400b9531042e0efc04a8937075a09f44dd85e327ee049c07b843d0b7a264c092808f01d20adc4c283e103b6140ca9b831080fb524c00b40018002256a015c7432e590006015800100fa02640488095031617ac080811d25fe181c4d785951782246208ec8850fea4a5448c41018bd6047494a87f5110a0442048c02b0122000404a818b013201f410c89af2bea1812048c09100560264000807d07aa262c91989188123047c04880950056062c04c85eb000201f408086070b2a12144cb411f80560264000807d0bd60404088d5071359040608f888e81230244015809907aa000403e809502222ccca49952511ca1fd480192951bf90246000812107ba025405d802b031602641ea807d05b2179410c8ff10772472c82a89af1666474c43e80910b16549468488e9197220f430584e3039a388c0fe810082430254015809907aa000403e8b332a4a23ac08fc7e130b6262a08ed85112350446aa3858b1a822472015c8ff022200ac04c83d5012a047408f85bd1232035c59990b6823f) (ReplayFast.packedGroup 6 0xd64b21892e80fb4a04c0888e480bf017c60d40518796023c9408bef0566014203cc0550f0a023c06040758bf25c5202fc985138226ec4a78359078a1d2c9fc4055ad4640e4c1f92ef2c0a3082028c97f229a35aa017c985229a4be44dd40298036170c2ef8379303618642e9802901ee00bc83d933f0a76060cad892088053006cc0d85d50b860de42ef801700a23fc4b1a9455058a0154a598183030200a40088ed3268a137a028c01b303617542e1861906f2005c1f0929b2662177c952807516320ffc162805f117e498c07980e7072601fc04180a700f20b14046805080f3306c03c875d069e044c03e407980f2306a02fc37907c256c487d93b90526410c82087350eb6069c3d08349030101561bc93310b860154044805f072a498a046c3cb011a0244047c8e5011e400c97789b8812326b47fc926a811f23ac3f09050811b08bc490408986f20f8402a82930532410c82092770eb61e8c1a4817d030203cc035407995fe4f9c03c88e480fb2bfc0d2880100f3400cc1f92ef218e2d3a03ad2d320fa596c047800b00fd017eb1a936b00d6039c0c1405587c2075c8b6953480a3264c117894e808f1704ba8403b888219b41f2401780364ccc00b896e805754643d64017802e5e3c00d4017805600ec00b91270b86186427b981b0ba6089cbb285c3126224ac548892c807700ac01d40178056005c1f782d9008e03dc2de803b266222fc83d80852cee0b040288ae315c22b0411486ad15ae0de4017818305f61b2401082e507e5014607b88bf010a4cc483d83ad126e24d449085ef102d011e0158add002e00ac01d9331051220fc42088e120064bbc59393ff164900ee0008932805700ac2de8051008e00ea028c02b0b7a005c1f783ad00764cc483d938f058239041e483f7107e0b2c4da403b80022e5c01585bd003600ec023d127303618642e984f7044d00ee0158017003641ec1f782c1271e03dc45f8085075a4cc42de803a805f03dc45f85bd005d00ee1e48e411b120fdc41f8841059603944a7402f86f2011a015c95b135a005c977802f11bd005e16c85450076005c4c583b927ee156c92f85c32552445c1c087210945005e01d801707724fdc958932325320f0c0008961136e1d2c015404783b646540be40458e96219c80188370a4612dc86d403b807601144948923126a4fdc2ad8931126e17bcc0792e6808b00ec022895507724fdc2ad895d12ca4bbc469925f11c21cfa022c5f100760eb44c583b924ca156c04292a9222e0a7c92f84e3008a26d459989450426441c40b8982808b156c7f889b513464bb44d9403b80020eb44c78961126626f49fb85f11d8226dc4df874b25124b9a017c7e1051100ae000894b13020ea4177401b800226c200bcc17000300ec04c8017003601f402283bb0002027401592810ece23940c6829f207900ae00b801b00fa011404c803b079617a404e8a010b060254017802b08260eec268897e8077026401d8017008a006c000802f0056104c03e85e90fd20eec04a89772502097c268898c8077005c022801b00021fa4048402b802e006c03e804500020eec01d8055056e011c0158051207a2394061405180a200ae00b8045003600040158055056e011c01d807d0776544c2d780d480ab00ec00b8045003600ac01783bb012a0154268805e80ab005c022801b00021fa4023803b00fa544c5f7817100f1011e0008017202a011201dc017000201141dd8095015200ec15b903d1002405449b8017003601f404a9413130900ee04a8937002e011400d8001012a405403e85e900761e144e080ab130900ee00b801b008a00043f48088802f25bc04e803b002e015403a96030bd616040008047292626bc04688ff0b2a4a5492787f50ffa221446f86092732138c3518997174e1a444c682b90e590236b01808d252a1fd43fe888511be18249cc80d7066a1ab44dc408d920223c44828ba71da223ea023c5810a8a162c48189011742178420c804680eb005c20e40558076005c04680a9005602543fd89070b1616544d78ba71341005e01d809d0132015403e85890b06005c2c0802b000201d415a83b7258657a449580ad00bd01d603e85e9002e000403a83cb2c1a0b3c366860909c60d8404b82b70cc1025e4dc80ad133d01d601580f5015a261a02ac09d013201f42f480170002015415a83b72bd26034961810c80ab00ec04e809900fa16242f48055132a261c1e582cf0685015600b800100aa0adc379803b013a02641d5807d0bd21604131869113160f2cb0697192bfe1ee436684e30cba151c39386a327322d7446984b510ba01d413240558076027404c807d0bd2160402a809b0796025caff82cf0f720de43ae87a51d7a50e4347971f039502b62f0807d0bd210640239806813b00ac48c4097851e25f203cc9772a2624a202ac03b1d5601f2028c02b14bd00ee03c803b00aa02bc2f580970c0e220c44288e10fea4a5404e89af140a014204ed28111ed025e05785eb00f200ec02a802b015a0eb47af86070d4622143fa90030f5a1d0c04b9493135e014428385e10b4655444ce911f0062041c006809d005600044858dfd05720e2a04bc03b012e02ba056c5eb00aa00ac0008095075a181c4418885111e238480187e10f5a1d0c0568a8305ee272cb9189af0472296428385a3306e10944ce40ad8056))))) (q (q (q (ReplayFast.packedGroup 6 0x492c00e9148846f44fc23e88b6845f307c11742358d1251fc2df87a1249622bc0dc423380ea1052117c0c502964c0cbe9810681d7544c4d740e981d603a2115c727024a26ca0b8c61b02e108a62b585710671016633d80590bea1122112d3a3121d05762219261030256da07ac183029e23fa079c0f3044a03d20accf7d1ed61bfc79240f381e634040ac815d18f5058e408822902b2058c64c42299b7235fc0ae8c80808b011424f8996844f139c4cb4223844e088c79042278e0e1bf47b6422582ae057c0ad8c8284471bec794421fa12648f4260909882cf265c2d08e6682cb05940b38d9724ba32f210ec0d901b62ce20cec49d033a265a10dc05723b1086677d8996824f12640938996842b1c0c4cb42118816265a08ec2c907920d9c1d0811c81a35284068420d98e61e920ffd6092c2d07f62d490ae83df17d46a741db888218a431381da83bf582c49641dd99ca153c64841db8886002400595b883b30d8c5cf41d38baa18520e8c42b102610a20e6c977131a244ca5f89688397019c037804d0929071e16683d9103906a610982a504ed02163fa81a927c64efc35180d3010a522c26d41c38b5605ea027d155009e47520dad04d05e106a6801905d07621ec4a698236834b0adc83941a3836a23fa0cec19d034a068c0d48d1a837f10ac214864d061d06f62ed91e324f906de085852724f506d6085814e82835e0c8a38031200903765df80d901b904960928d770dee1bec7ef40b38a3202ca00ac3b3028217cc00a4199833202ea0d9c1b31dfa07ac75f41b3840a07e474c41ab8d3a13720d4c1a508ae34ba0d3ce1b2dba58f466d41a5833a068c23684551a39068e238846f05f10676628968f08e611747d34199a2e206460099250831b093c1ce418b8902238a0c4cdd71d02057c72a40c78a6e031c31c96ae82f3173c90e4171a27e44f4216416994623ddc6538f62829b3f148968a02828b39f40a28fb10a9e38220a2c54b0a9a38420a1c39129a1049e0938ebb18563a920a0c5f32cd5025604a9092827b059c6e9413b98ae04ec0aa81631ba504ee65a8159191904ce2fa85750b9e4a1a097d08f246a002c001818102f604b61bf810e824f3aec0938465089a3472093cd1108b23e2a092cfe51fc21c047e341218ba2473208fc441252e19cc7d040dd977e037455b411d833a09ba08ac3db1665005635580148223170c3d3410d8e960e3a080d2011b8102aea798be703c500761ed83b5059a007418b4019803202aa07cc70d273100ae00b802b135d03de31093a881eb309464681611af503ce07982c702ce059463b40f3992637e40b18d7c81e33c046f685551e3503be844814c81d71aac3568aca81d3594458b40e786ba0b243a5904681cb4bac00d4015aee62eb45ae88d3002a3ff40d092b90345035e74e81f11991035624993a4819b123c87240c382ca02a2059c4670b322122057ce7d0a9a39b2056c5f102325fd2000c001086900e60008038815700042ce40a98002213204ec0010b35026e000859681330ecc1d6890e812f17040c040958b66491a048ccbd2fe63a1a047c09f274102262d385f520fd020e9fe91eb053101f61b5836312ed004e348868f00fa020c9e38791082a0b0c052870f28621a7c1f585bf188e4b242fb861924fa475440384932ae2587c0c1810f061a525c3ec8012810716fc29088350d121a3c03e81df25921a4403e88350112023c41a897d039e020c161808d1ddd023e03e883512b2258c486895312460ecc35583cf011e2e3c4aa408f80fa25644b186ab124620d44a990bf25ba58641ef83b7235a1e444d792bd024623cc18f83631bf5023615482a71321020e41a90bf25ba58641ef83b70d9a1e4404189ae81131b2415f87d9011225f40e78eeb05520a844a6408981460afc4ac896312724e2c1578d5a81074af447f831f02360d8c174407d80fa01fe1f4925a80fb608499b40798722483202fc04d088d01562ef940080a3014c8ec4047899e4922022cc4d0456011455484651f29011623896c8805f005c4d7801b005717d4c0d4029a82a18b200bc001002e4ccc4d8401792de005c992801b2662170c2ef80292eae011cc0d86190ba613dc113802f008a014402a802b137626944a38b7712fd015602a892a80571d2c28283a10b0a017c015897c80bf253c18989aa80ab25e44d08941162a2652028c029005e011400d80473036174c2e1861909ee089cbb285df26620de41ff805107460d52028c5050e9601442c280550626268a02ac9430816357a028c9a101e22502022c02f003600a4023981b0ba6170c30c84f7044e304c2828b4d17fe16141898c08805f006c01480473036174c2e1861909ee089c2f385df2eae4cc400b83bf25a60adc0ca80d3005e01144da914d12fa330c97c8930808b306c5e6876715fe048c6098c0917fe141402285850aad00be1f08379026622a40c0402980364cc42e18029303618642e9802f1fe20154028807f00bd01562ef80f706564cfa028cc1b00fa2f32017c01b0bbe5d5c0148017005e2c64044801b005200bc02a933100a2017a017c0550036177cbab802926620efc83d819501a601e401740558036177cbab8029002e020c58c805501130fec99f83912b620b14b1f4055803600a499880548107006c014933120f6015602a8c1a80ff005c181897d0592) (ReplayFast.packedGroup 6 0x390c8e88e3a868f35146b2815f1ab90d162ee91a880ff19a43499277007e01fa1a1c5bf0f4d0cfe2da87a685f70bec7c942d59e6e3d041278f5084b30b5465a8e6704b239aa16ac2d5050e099c72d43399ca232b41438e4a866b3c7478f824f1e450cce1998f8f1a1a099c7c3433386660a1c12c8fa4866734641278d2485e30bc479d407f9f4201fc8b84311982214ac310831100121112198ccaf04e232da196cc8504c231fa195c32d065609dc1388d02865b3d6c67f827d1ed50cae67d82231eb90c9e13b8e60864b383413b8e0285ef015c884814e830f16fc24b40f781ee16fc26d9067008a47040c340f789b6418c07b91c1094e110417b862c86471e6c668431d9bc632740f58dea86330c6412582631a2d0c6669182771f190c56947879d061e1f946084313997a399c12c8e708623188c21184ac85930b24659421d843a29c216bc2d719690b6665b82d919690c363bd91d68613354c8c98f84860b0dcc3ab944e84a7094c1828e61049639b2182c27104c2396a106c5cd0b9e0832181d0d70f3d094e7348e5d04a639d217dcd2d04b23eaa17cc14b287e0f742fc944485ef18fc09342f5842e0f8480a860285e701bc10c42f199e20964799428f84ce093c675428d851e0a34129827b1e750bbe1c8887280534bd401442ed8f3e1e942dc875a85d313e400d42e58bea16a4b8242e38f22378216fce4d1c9e098c65642dd935e09b465a41d9829a44b40ec42d984f632ba16bc2651a450b56658824f195d0b3e0b780211181005e00b89ae859339d413e8e5c821f0c3408742bb9962152c65a42b9855600c4c0b42a7a27e05e42fa83392a8108ee2fa9098842716c4b9241cf800610b20d4ce551972056c6eb419985920ea40d4411f8b6a16fc97040858572256c04282cb00360ae44da90bf03321c6400d92dd07be20d408f911729ee25f403788ff033a196c3c994fe810b0aec4a282b912b602144d1829f10aa0ec410981cf1032236a0e7c01b054e08ec5378918810b0b2c00d82bb05720a7c2ee973909ee185c00d9117125e006c2fa895b128a23fc03789af0232196c042814b12fa0d8c0e78ca319260cfc6484085859e084c70b8f7f12de20041da836f059a0212167d3031231072e0e580448597449c00d42c78be65fda15bcc1f2dc246c2158c3b506f63dba068c3e101a10a9e1d7931a83f307e464641a58246529459f4177856e01e40d24173876e497a03bd155014a4f1c8ea824100ed05be167801b02de05dc1bc82b1004e05cc214842d0bba189431097d7231a0a843c382c682e7006c0b7817702e64ebc47189af054e3782158c177059e0b2c15842d3a44e4aba168ca2d113d0b3e0bb801b059605cc0a986191d123a1c6cb84890152399a165c01b02ee0b2c24986188597006c0b781770f220b2c30a922709060b1a165c5f52e1e0b1e6f089ae8583238c155c2ab1cda39f41278e6085633a1c733827b1d110abe01381d085570aac132827b1cb50aae73582531cbd0aa695785cf244e49cc63642a78f1a0c3a152ce7d0a9e3752151c5f50c32124423f94ce854317d42bb85cf0c290a6e14b967084bb0eec12e41d38ba2074a147cf351e7a093c7a4428d9e660994797408d811a2552057c0af1ba90a2e2258682813b112c04e409b8896026a144c44b086d0a1e234899685071a044cb427d88d6265a13dc467132d017602e899684ef11944cb427188c6265a137c46f132d09b62c6899684d716144cb426988be265a133c45d132d099622d899684c711644cb426188ae265a12fc455132d0966229899684a711444cb424f889e265a125c44d132d091e2198996848b11cc4cb422388e2265a0e3c46d132d05661118158837b16d40de40c786de071a062c0c5018d066638b8198823f004c08f42418ada1cea066c643019908fe2ef88bf0046403211ec8e32e1e011211cc643182108de60f91288027006c9a0852d0b52004c3b99279250e1864099922700ae46bc848879d224e1f120c8c461132d004e009801a81c35ae4a3340138bf61dcc41a85a912ae0644c2b8013046e18440bc82a301c108de3b985a90322615c87c8013129213f20c8d6190b524d0487c82c305360e441cb9341106a17ec0c8831d062a1e5cb9590e083230a6c1c883970b5243e42968773046e55940c887a4846f0c243ce80130cd242aa11ac593132d068e5ad854d0a9637ca0a3c5b50c1e183492141079bde2d6c2a78f3e803b085c1db83db0739006600c88af0b7e0074083849b033a13cc29b4107818a42c402b87a507020ddc1be822f028e2d8c085401d8f4e0e041bb837d045e03e200cc5bf08961a4400988af2e7e00740839117090e4aa43c4879102a6068c1da931f2e5e3dbc1ed824b048202ec4d98b3313461aac7f18d6d1fa600647cd41a38f22420c457975b0371041e34787910f1216fc11782350ef60d140838c1f186e2d8c0d1410787b2031408383b51fea0c5c11f9472846b08bc2df80f9186e052c1f685db227e121c319422f81ca4894981814a803b16fc00e838106ee0df43cb80f901ca489411740f982162fa42ed8bb2803b22bc34885bf0f42492c11a9037003a4fec038924103710076b9f823507b64c0481b86910cfe007488b92a909c60a7c4d987d901f2246200ec23507b64c04117823721aa08d41ed9301045e08dc08585bf0f42)) (q (ReplayFast.packedGroup 6 0x5c9c00d4305a22e006a17fd3fb00350bf69ee801a85f74fc400d42f9a4c6006a178d28700350bb693c801a85b749f400d42c7a5aa006a156d2a500350aa694d801a851f408400d4287917e006a12fc61b003508d688d801a8467440400d4227a24a006a112d0bf003508562fa801a840f183400d42018b3e006a0f3c5b7003507962d5801a83b316a400d41bd8bb6006a0dac5c1003506ae2fb801a834b17e400d41a389ee006a0ccc4f30035064630c801a8313185c00d41858c2a006a0a6c611003504f6307801a8247177c00d411b8bba006a08bc5c3003504460be816f02f5043600d86750bba4e1c0d5862c820b44fc00d41038b6a006a077c01b0bba19a407740f98036176cbb340f584c209a469540e780de038e2df801a81b723c415688f881b307640a640d39ca2372c2a68e4c813302644d140818936085202dc05b0101033e17880cf051e3cba062c0d31c2a031477140d383ce081c65f40cf85e20a3c1438cec818b07a41008cd2815b389c71c81f5195502ae83083f0814f3b2c4d74081991a3884c29405b80b6614c0ad813c80f7020403d90668133089c4d94097848a071c677409599e63d141378f48811756fc2224077848a0a1c7cc405184de097c0c88d0a803b0c6417d4015802a25f400e818513464a641db80a30fb21b240818d6e806b10141bb83d916c60ed43ab82cd2f620c1408297d3067e0c5c3bc944b243d007600a811506ee25f200ac01d006a022c00a8085255223fc04292a9030a4a2c0288b1b1376063c1e781170be6457a028c01b224e0214954806f064216d493c89af0296046c136865b19350056045801d134626cc04c8051002a23fc1c080991346007404589b30036014400a88ff00ee16d49528619012a14dc2448182812b006c04c85b50bb64a9493e89a3003a022c4d9927900a2005447f8071030a029cb8f85d32ece1b243ec8619064206f4b9380190ea61d3c04b80d505da607c665401582a60052028c01b24fa174c2da85db06fa02548f24015802a249406c8050802b006c2da85db064206141e78117002a25d4b8e81b51d2a26bc3a1875d2aa203e4b9b4099806a26b2045c03500362d8c4d64035803600d40dd809911fe170c88b838101160ba400c818300ca08ca04cc035186e02ac4d9818501b6268c04c86ab01ce25ba055c185003600d461b851302a6042c06d89a31f02449c051806f0156089432d8c6a815749fc4a240518d562eb201ac01b006a0ed41be840107b604544d9928b053e025405588ff003a268c056912509c60142056c321003608d41088e5f0b5226bc0a5811b1b9902ae01a837d003604544d983b5257a0f6c954829f222e138c00e89a300a32ccc1d990bc806b01441c0801b022a4aa488b85c30a26007419081851346022c05387d90d920e1c05680d50d1202ac01a40ad8e6a332c62e862129e5029e1c0801b022a26cc954829f222e138c9428b33013242f2045c3810036045495340778702006c08a92a9222e170c08887a12416060c0c080190021014600e88ff021a24941638974803b0c840c289a300360f7c96e8013135e341c00e80510a2601dc492927f0e96038c49083b7257a23fc18f810b018a0da408d878d1af901de2898013135e006c96e807711fe4edc085965d0b0e022c03895670f261f643648dbc811753044034077a5520e04b2580850829014600e8d07003642fc36683df005625c458d93fb014e014447f92a9257a592c04283b712ba26cc0cc894680a3268c683801d003600ac58d85f700ee0c8485f93fb03ca0f7ca8f81bb12e2004c0c2815301b20d74085965d2db250fc4d9808b09c201c490180508117183ca8885bf044e36a2028c013217e014496e861901ea1e4427e940507e100ae947801a803b02b400989af024617c41e78d0700364b743ae85f70642268c0c28099011623fcb8e93cd22be25c4400880301a6176c2da8e850fea400c416802b26ee26cc49d955f0e8614f419b80cf003a0622045cd07030a02b41ef801b0bee268c1c092bd022a49f41db8971128e1f6436480a301160d6c6ae40ad802626bc1e78d0707be268c05688ff257a0edc4a2927f12dd066e2d582a88313243497e8950823b0c54b93402b80560ca400d402b85d2006c27b85f70312177c2ad802b0a42262c4ad8835134623fc0cd897d022e068c08e896f251a5a0c4d682111b99068e0a585670aba1efc3e19245242d062600d8835123206244ad83d3131625f41d98013135e17c40d24189987e006c27b90bf12321fac406410381162512072d2752146000caf88373059a1c6c337807928fe5ca4a2540c5935e23fc0a5810b031e20a46c140958036025406285db0b6614c4292852f2d3d03162df96ba812b025407283b50206062429b96d3018a4c7c87941898636391407a4103812a040c29b972e820702543ab831a812b006c92380952126040c17e82ff01ea2d2c24481788207491c00d811524f2040a08ac08500e1040e90390370036025492385db25aa2b9c05d8b3302060b6c17c41038312402447f40eb91320c22072c01b0ab626d400d933311fe0ed40729225253203ac4be40e580364a0c081855b01ca0ed458d922525324a2c1be89af124e021420081150f79041e0d1810683b30dac0ec434f9e3e33a41348f24811b023415989b2849f099c132824f1956) (q (ReplayFast.packedGroup 6 0x6a6071811509fa04f408b88ff02060b5c0d4836d1a0e08943b89315021645848b89621076e0b9c873847509bd06a60718115022e06a447f42d7822a045c47f80e3066e06a603780bb166606a2130c2e70aca08620b0cc9b192a09ec64e400f894e12a4316843f001d05560aa82d682af307c0a583490dda1e7a0aac1571bee05540b082631be9074664e82611931055e16b81d11bee055c64e8261192d0b5e19682d91b66098c6dd414185ae469c170814102060cbe19e923d07e1050616b91a7020648f489a40df91fe026406f8cb2823f047c84b8140864f17648cc82410f3d0b6619682d9044636c2192c2c52eb20b0a07ac0f51f8234ec1318fb085c30764192812105c10c9616b8103023610a408b96d885c30b8416b8103022e5b648d542e185ae040c0169249085a189487781d90992069408b814a85af1594129427184e20c9413e82231c01087e1648223064d0216042872a8427098c1348e0c83ef07dc0eac2d703aa098c69e41f79f863eac1348d2c83ab098416b41d199fe33f41308d028283307c084c1a50311037e6c881611c9d02fe191818e808304f4103923b006214c426784c101be1764312804101920794288405d827a081c2148427000a189431195ad24e1010601880c9201a042201bc041043e421473181411e1a00dc0f8805d1ffe316c7a9923d2eaa02dc17083171b8635a422092610fda45ac94b86551c1e35e40fb8e8b065e02fc03981d48283398c1008e632f0a085410981d1000a000c22291ef0c42109c29481408623045c0c0879105a5087e0208d131a6e190c3368201277610aa100c6432e1e423c001842d0476130408240418402344c1888d31038e34a410f8e8b00820e7433b92970426111400181d0873b046c260862e843f0c4469881c71a5219fc842839d042a087c7ff439d935e49842a78c9e862307641ce42019cc6196c100421386221f3a100c2450cfe08041098899181d084e122822304023eec10a821f040a3b22100c22304260ae41ce8201247a081470d439d8206073e22184410c42073a109c8ff03ce084a15cc13d040e130415c85d90ab20dd6221844100165a2a196c32d190103d607a8d2104463ea21b0c3611a42099469d436184ce09147d84333838e09bc69d42d984d2098464042d79f66088c6914163ab6e058a15cc1bd040e5baa151c10b05cd0a2eb87825880ef0b6403b8fd104fa3e5a13bccb71cfa099c7364271993232541388c9c80a70a3c0d780530fda0f9c8d0855e8497307c86f41e985ae09141348e6a82fb05cc082978482e742b42139179085218849dd819c80a30ccc028833304ee343c1258d1a81e30a2c0c884fd023603c433786690cd6189c310862905860b14099818506c226bc2e98de102e6096415c839d02da1e5c1ba4173801205bc80081e92066501a078c3a105160c141c080110cd604cc337866901aa0e1481582a302e626bc0f4817d249603c20f4c04919c601aa078c1691bbe07a407843a184b20a2c1c08345073b00441ccced303050d16013816f11823b4c00842b9842e48e433786692ec25ad491e80050006050ca3d42a3857e3dbc1ed902c85171c840c842778666098c13b8f8884e70854124c11b0309005600a891882e307940b881908413046c1b741f79e1a35e41398fdc82eb38cc71886f51c6905c61b7811b09f904de15f82491dcd02ce31693fd02e902760f280b3013a0642059c1e5042a012402683870b9e061204ec17102de07940a9809d00ca008c09b80b31b4e36946d5917d04f636b2059c54503ee392c0598e5083ef394c8be8e4c826f05bc04e8065220a009409b906122fa370209bc0251c32019488281370cc607a4715413782de01940f282b8813b01ac23f8493054639b40b88e5b02a615140f2816f02e205ac1a2813700d639ac31a80b3013a21dc45281f71b3653ccaba86551b6e0a2c37a8209040636d46cf93a71b310d167ac8f631eca02cc6d342a380d607941514171842a07940b881050e2248220b8c027068a194418a8170868b11ec70c834508f605bc7264345819a11ec1018e6c8127481c923809306890e3e6c5807b114107563e6880f03a90026002800900d50e3678f8ced03ea3b921c5c3a52d3507364d189b30ff607341e582b32ef50e260f28190842308441358e5e80f7190401f87a0803701ec00d419b8336006a01ac03500350d161a2801a80ff01fc00d411d823a006a0e1c1c3003503de07b801a86870d0c00d4187830e006a08fc11f00350a9e153801a855f0abc00d42a38546006a150c2a100350b4e169801a870f31b400d423b8476006a172c2e500350e16bc3801a80b3016400d40198032006a044c089003508be117801a847f08fc00d41fd83fa006a0a3c14700350e0eba3801a86f7418c00d43759696006a0e9c1d3003504ce099801a83a3074400d43738c26006a0a0c141003506de0db801a83df07bc00d41bf837e006a1b8cb63003505c60b8801a8243048400d417982f2006a1b7d2af0035015602a801a80eb01d400d436d8ab6006a1b5d81b00350da6622801a86cf4b2400d4363a306006a1b0d75700350d7683f801a86b344f400d43559c3e006a19fca8500350cde96e801a865322dc00d430f861e006a190d45500350c7e88c801a8633451c00d4317a00a006a0ddc1bb00350c56425801a8613) (ReplayFast.packedGroup 6 0x3334135826504ce321466482eb061e2ef2039d78521261e3432697b708560bec67181451bbe01cc134826510a101ce0a28073040a346a039c361048a153c64b407182de00740d187a700e2009c966407180120b02034c26f0666071c2a78c9c80bb060c01388c0805319bc14d4009842a0b6c1c182cb220a00248bc90ad212610a421380030c42078c1f8400980520b2c0f282f1001201740c0400983ca00240148081059604d40384029801207941658069013900261c482cb220a079410a86850d161c6c38a8721255201f48be816f0012074c0cd81332c5a60cc1078789016600a40129671063601cc19a407d842a0dac16581e500fa1e44097813280fb0b2c0f2833907121c8495487150e361a2c34282cb220a0794039952d0c5a08840c09069030501ce8a6897706b625a2038c445232618a4310820d06fe07f2034c431055501761bf821506d6079416d82a105a6070c3bb808a80a702642718226809f138c00e403b89c60642016c373002d00760c8800181c600b400e80010f36455c01d402d80021e6c0719157005a01c40ea404799b23312016c10301c600043cd801d22ae48f43c981d91c3601c407a89af028200b42aa8d19040a3e9a020c19f19de08147a2403b8592087c198402d805a010200ec0010f36038c0ec81170206081c09e801d22d6076c0d1803b1d1a011c5228e8f0dea3a22023c0e300021e6c08b801d0aca040c0ec818b0886000c2208621085a013c005813d040e076c1ba85d9098a4034adb89af0f32014c023404f9baa373413e8c8c808f046458d8a091d2100ee08181d901c6081c09e801d03b60dd426185d8803f226c0508286803b007400087931d26076405f89ae803b00043cd80e303b2045c08180730432007409e82072db2011a00ec10301c600043cd8073065e0862000c0e3022e000402782f303b2038c00e81170206062c2b284432b6e017200ec0bd003e0074027800101c6076408b810300fa131417c83bd007601a410c40bd809e000407181d90206015401d816680fb0074103801f0236176402781d9020602f2027c1d901910076071800103b2013cb878073003901a6c129176809f0004071804f024e159413880dd022e23fa027c00101c607640c58252803f000407181d9022e23fc027807d00d2036409e801f03160376195815b066232ca06cc0d9040e013c07181d90206076a06cc10900fa01a407181d9009e045c47f929711320d44066c829135d01f60718565009d007e07181d9009e22643c78351112e120c08b88ff003e040c09195b700fa3092034c1d900d20326071970f009d01a6027800101c60764081806904e2081c09e81da817b051c064930d060501a602781d90315013e071800100e60c4a020c1d1192d00b61098e090446381a000c07101c6076408b8103000201044d7802d009e02f4034878f1d2602fe4388dda817b23fc8bc82e680d3000409e820703b2040c26085d900d2001c288930d0e6e1e7a034c001040e04f426085d90206045c0ec80e3005a013c020842d0c4a1444005806900bb0b9c47f404f827a081c60f8047885a10a431284c12e7500b6000813d040e038c0ec8103005a0f8c0d7804700ba13041934047827a081c0718103215a190c0d184c10bb222f4877402d8002081c07181d9022e040c023802d2d69011e08b80e30002081c05e80410206011c143976100e248f400f81d9017e013c00280032db2539a027c001027a038c0ec8117020610b437684290f3e13043f28edb22aa013cb2640bf83620a3c11a831f072e050cb6c95b52ce20af406c834e817b009c1a9402dadb206b40d783e72ae1000608180e3000200b4b5a8071022e02f2016c02d00620a1a000c07101c6040c91e801f022e000409080bf0f2a1e3c06696b5215a122c19182df005a046c06c818909ba174c3a0910a817f045c03880e3017b01bc0fb4001822e01c40718103247a00040138031017a02fc6c78c7904c6364205ec0e303ed00060ec89af00e2038c08196b5085a4b8421484af02360d8c8208e891ce239ec0928247000101c60ec810301c6073a00fc0e303b2040c05e81cf01be01cc038801f01c6037413840df817a0764071970e81bb01c40dd811703b223fc4d7882901c6076405e810301d600ea05ec073003e038c00e807300e2045c47f80bd09160b9a05ec0e3020648f40398071003e045c0ec88ff02aa00c4769842d0f3e02f4981836d0fc902f608590f3076a538a039c11701cd01c608b80e300de045c117801f01c607640818121022a0a8c08580df023606240d2814b25320edc15b80f7023e137200fc11701c6045403881a900de0a8c17083b7057e007c18f92411f05007e0ec81a9022e052c60f82e107220e4c11781030546042c071806f027a081c47f801f069a1e3c12085d904c213040df401f85c20edc0d482a303b2045c60f81c5022a01c415f822f056e052c4d781030216038c037856511fe0d2492081d7113a052405e81570f2a5ad49d88e8d01ba361c32d8c751976321c63f8c6b191231f4398865d0d2a091c039801e81bb0374356821c82af06a40ec81170206038c037856502ae0b62170c1a903b2045c200929907ba052a16cc0e304310a8e0ec8117186e2b9c0a541a9822e23fc0718103054606a216bc9b30d56268a151c3db2602100403783b50545)))) (q (q (ReplayFast.packedGroup 6 0x3c9308565002500de94b8563002708540a6400f834e000466381ef001d002e000847b210a4ecc0d38cc700160a9c94b800e801708a4930400388f6421400184cd098e192404e800b0066072491e985d020608ec33b809900be025493089af00d2026a005d08508f622ac04b8cdf136600140428de50002036c04a865b1991000e001800b0455003e03489ae801711ec8428ee9008a002c18a8033247e02dc081831724c226bc4d986f904da05ec47f400b801646ec260804508f6102401b9085023622ac12d81f30462003c5438297042a42642ec842d0ad62f1cb2b400f936636fc49c400b8c9a08ac1ce82b90f39000e842847b22d6085400186230ca2002c04b80891365002e8b58673008a004c3744003a35e000c005916b042a10b40079098813b192434b409b9e0607c43c0409580be02640e3820b0f01017e02f80948133337402f8f48812f069c4558cdf0e0e035a044c00105f901861da837d07b20b343bd8275061a03849bf405f812e33c41118f428077066400e4027800200ec05780a10002009c04d816f000202bc050802702a602247914027804e122471f4027804e000472080af0412238c04c402782de02bc0508001013a01847a18f4501520994013842b1e72188402f409d815e0284000809d055e10c414640af800a02bc4d78209016238fc24984fc816300141048052815f02ac0b780a10002017405585450906000416a40ab89260072054cf431e623d1479080c31b4102860b5807281133c7479280a91b3901de663831d0a9e34ec78881eb1dad00ae0398005000206040bd802b00ee0a0c05b8089135e02843c891591bc102861f88899015d0226039800103020de418880ab054100ae044802b05da01cc000818106f226bc05880a1032102c600083f120c237240578205197900ae000802b00e605ec07d818106f20dfc00292372496484495092bb280a0c6482087e50a6a26bc73f81751d260a942a781f8811301cc000818106f20dfc1ab8011000a02c40098089005e0732058c073000206041bc837f02f626bc00b95bf003a066405080b107e2492c923879d20de0202058d16320c23782050c00108fa0b8a03bc073000206041bf817b00ee09643cb8311112e00bc18495be80e70284039801d08fe124c0b781b5135e02bc06981110686492c1018dc88143000403989af11c6021e7438e710a9a376a03aca331f5d01ce0f2809d06de10c478b401180020042030c00509f90046954807302de00141828011044a0cdc1638d07005640c4905811b0f4e1cd416b93430c9e332a008c305000a01cc95480b1002e05bc0308b3307b60ad403a92bd263e0e54008832100290186043806100eb0c140398005070a01d403284fc80c3021c1ed92bd072a0e7c98f92a9056a0c14271800500e626cc14f80b1002e05bc008832105ae1c22008c1d3000a13f40308345002240ac08d84df030a4704b2486470ba6216482491c50539021e00294dc80e70e040508087016201ca050c3810141021e043800507024aa403d8183030200640788692810f021c23e8304810f19b405896e3010d02c60028171011202cc0f28381016102ce0f2800501660274218816f0f4a13b43bb94f3016a0ac408040b5816602d4032816f013a10c40f2836f0b9e0e1c095933927ea001495484ed0f4a1ddca7981d3206e02e409b8dc0816b00140b840b3870208240f2818103060014182801909f902c69548305000a13f406a80a1830600640c0409b9c82362472180c31c75022e04581e7037a0dfc9e28de7112212240a640999c7a0994721408f83d209da045cde703ce03f41bf805c810701140c8405185960004022823d00a1013e1658001008a0014082838311fe05cc0278051010601bc0184083808a0014847917d246a058a028c2cb00020114002806f00a101f6022801c8087614c03e81532256008c04580430a8a034cb0780828087372c0c8849308fe394c72680430cb20262045d12b0116614c03e8153011e008c24984891c96145c72b91ff2496370204cc28910ae21d404d40839b96034c2a7917d1166020a047ce4f0596014a045c32100f9020e8da8e9280fb054c037985280f3011427e4071800201da035c0010309011600288ff05d201bc32d8cbc806301140be819c8053046c17840098c9a097c91593b3240a13748f440058596000400489af003a00c40d1806b239e001485682fb000602d4390871b212648e412d800723a208e432180092e1e00a4038815106f2060a038c17f0f22041a014c7210e2a01f40148071016259c2038c4052ce20f84041406b8132002400e80170346023c03580310e421c5438d807120560a5c0bb884f045a2512038c01d0346268c04c8009002e023c03580310e421c5438d82a905f60c7c1f3866328d6101c1168211128d01ae045809900e2002400e80312e1e1c840d1898b00d63d041278e4080d701c4004816f003a00c4b8787210e3659c412d807901ca57b4012825d00d60e6c02480d306960d7c4be409980120a2c018408b80120074018970f002e068c047825880fb1c84954407182de0452018c00900e200c4039c7a50f4e4a5c1cc8080806301c40188076808f331c0b08245063900c61bc8071001200744d781a32f0a01cc018811d085100c63ce9093000600c48b1807d0366011a03ec37f198e) (q (ReplayFast.packedGroup 6 0x1124314984e806300240008215006200dcc12844920de009c2214037801223fc00082150b9a226c0c980370276238c8be88b308fe37c201bc009000208549308033864200f2018c00911fe000410a810b003e015c85892610892009e344879c803f000410a800d827644ac471847f004d00260048215135e00040434009800208540d285d3183e052c0048037276a0d0419e802d01f2007a004c009042a069460f90d50076052c47f8001001a053c9da8341067a00ca006c215034a00b2004c215034a00b4006803b042a06940a58c1f001200740008199006210bc3ce83410f4d0026006803b0596069410a814b183e17340c38199224200f444d80092dce445404682c3276a02b201ec215034a297201dc215034a307c000824b04b20004b5a808e801b0034009803791fe000401c400d834a085400085d3006e4974aca800c806f069410a814b0002174c47f85cd006e14f400085cd032a064c0a7825106820cf400f40378002174c9e48215034a052c60f96e7006e50140dc4039842a069474381651cb100de00085d327920d04019d405003f08544d78e930576007c2a58e2f03d6387200fce1903d638aa006c215034a173460f925d0842003400f4031890e42b2014c2cb009e00a4028402dab821082014c013000242b4bdb87a6804f089c009402180020e12009c013004200a4000808e8043009c0148031006600140008441004200b2019c8ff000200c401389af04da1ad465a403191c6009e013801c805b13f401840298002020c462800100060ab2013c02900f100960008248804318a4001401b88fe0642009c16f00dd003e00888fe8013048c1df82f51135001e0038021047d000e01d811b05e2000c47f865b0002002416e400b8082386a004c003003a066403740038006000400d80250332002424a800f30a9002600080250332006c001865100664844903802d032e002c0098027033a05bc050806328da5a4c01b8039242619c414b80090baa0d7201cd20724220eec01b90130022001401e8285211a19f201bc011000a0b0c01f4027803619449038025001606643448012801700941b38037000200940cc8003003619449028011000a0234013819d006602ec00540378036481c1218651240a00b4908811b000200940cc8011000a000c06880392aee54dcabf8299284e00dc0224039803619449028001004a06640088005000600e401e819c80730fa400d9211240e034401681970066046c00080250332004400281530006123c01b80450f9260cc14b89af23ba0dfc76c838d009200e479581f51dd901161ac89af1d42041a016c0250832006c90392110066194408d8001033208cc00190eb0172085c022819d008e024c814802d0522002e344800a805b00b4000837f021e05fa023c0250002066400d9207008a000c0ce868930b9011608d8001004a0664119801b00220014031958920b213749d9803d806e009a012c01b00060094763803d062500fe0468026804b006c012803da422022c91e4025803600040028003007a00fc01280810c8a46fc34980f1052d00960008024807f000c00d8001000a01fc0408025804a05bc05088c0807b000400880050586023401380ce803700040028003007a011c104816f014226bc02e804b0cde47ec00d91c50d264e4c01086412b3600fc0f0804505a20ff45de4045802209ac749854b177a304c1b28e4c8037011c01e805d0cc60aa402591fb0cde028400880050332019400d8045058a61740e0806d02510116023803d00ba198c154804b23f6006c03281990cde5d2c1f080a1004e011410b985d032e070414c806d23850176023803d00020044002811b00ba009c0468045042e017c0cc848f0466006c14b82ef052603bc1cb850c8037006c800405f800a01fc14b829507ce40aa02ec047007a0004001801d03320174078937c80bb0664000811b00ba0cfc815405d800a066403f8011058a02840008325059e050a024cced0a9633da023c0470039011600880050089011e01e80030332000412c8001000a066486780470af626bc32186930cde5d74ba4854b00e9011e0cc80010236011c1bc879702da0dbc19f830f19c65ad2023c199000a190c349866f000203c4062403d8002000c01e8047033a133c0404047807a00040088005023600840b780a100e601241678199046656247128a07004e0b0c162824d0382032c8468dc0807b000c023816f1b82017400181990002125420d804702de0014086803d004e228c02f81fb119626ca02fc00502b226ca01ec05d0006066400084950836011c031803d0022001410489af02de0b0c162827904fe0a040e080131c4a19e4034820300be05a2034c209135e00040a2805f819606341aa405d8006011c050816f000201741554047800a26cc000819d03320a0c7444045827226ca01bc9b30566262a009c11b0c5a617421c400f8236129c7f5825506f5000e01d8002801718b4a1281c88007003c0058003239201c2007c00b00064214000802911c64a5c93089af008e331c03b854f04f6091468a400b80525c3a001c20108f64214001800b0572331c007929724c226bc03b824503ba07b42508cce801f0ae4139400b8006130418a921104764984081847b0116024447f40038006002c0078651247a48140818354801f11ec842811b006e) (ReplayFast.packedGroup 5 0x53c00b80030022006490d919d05fd0066000912b001d005e000800d0f4e003c0a780170c9e003400180170c4253cc6e0401780020f6c0068d490e690036000800b001e0034055814e801b0014000800b0032003c00883692b6e150c02d400b801600140008369011200a2005c00709fa0072003c0050049000e00888ff0002000c3bd87a500f61e8403e800700c21a4c33683290601001e00180010ef61e940038019001605e4172917d029d002e00080030ef61e9423e8132800f01f42bd81ef08fa0e3a001c3d90016001cb948003002e01f40064017800a002c003800f00020da400880a3013e40dc063888d03fe03ca006d61b000a002c003800f00020da44d786c9001a0d1c76580e8801b029c0ef400b800a0f640008369002200841b88c3703a6100403e81b7076e1b240c782d71b8d001e0078001000e053c008802c800f00140088c1f00020da411b803521a9001610a89af003a081c0d2800500220854003814b001e0ddc01c400780023a1c0038005001e376c0af83770085001e002800f034a20a46ed4005800a06944974005802e06ac0068007000a26cc599800b228100360068017835626d2006c215000e005c00289af07ae262c4d99513001a20fc866801f14e224440689051121d007e4c58007000a26cc006883f00370acc1c5400d800e00144d983d70bce3ff40d0800b822600aa004c0730301001e10a81a50b9a174c000800900b2001c006801b00260b2c00f8023029604fc02b8a7b04364ed4884833b2c025654192921108ee014c00540238012006c00f88ff0002024200fc01308fe007200dc00d000e002400082150b9a174c00d88e3116611fc42c81ca8037002447f8001042a069417b800100b50036003800911fe000410a85cd0ba619b48be970f08f2112429c80570f2e016a003c00911fe08540d2800723be307c011801e800f001c006801b001223fc0008215004e053c0ae95b7089241bc34487a2804f0694003800d0036002447f8001042a004c9da801f2b6e112483780268037002402c88ff000208540d2805501fe03b453d91df00b6004c183801d08fa0fc2006c00700fa002402c88ff000208540d2800d00aa03b41858a7b00b6238c8be88b308fe01348da946106a2014c0668dd0801b001c00488ff000208540d2800d183e4ed486a802d029d0036000800d02760c2c02d400d8002085400d4007801223fc0008215000e042c018800c8037006c4714031834a00c400480590002085460f805724c21124344819108fe48ac1f8400791fe00042e680371136064c003814f027600cc0094007801201340038066806f00c40048215304a))) (q (ReplayFast.packedGroup 2 0x16002806a801b002c47f802f123224bc03e8007134626cc00682571081003603e801b1365002e03e89b3000e268c3ea88df0fc2103a004c13100020022001c0050002000c009835d06d20052001c00505b60014000800d0f4e002c1ae800306d2004400795b70a6e492c2a1808120c23a6a007c001001e) (q (ReplayFast.packedGroup 1 0x587cab8812d0221001e4d7807d1366001c4d183a7001a014c00780a50d9a0acc85e400f80fa26cc00389a30faa234c470800b11fe003415480c11369) (ReplayFast.packedGroup 0 0x31316002c47f800d000a06f4003802f0002310c9b081310012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34287 : (runProg 6 (evenMask 217) (s34287,get4 s34287 0) p34287).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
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
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h39 h46 h62 h64 h72 h80 h84 h103 h124 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u17 := (R (R (R (R Z4017 u8 8) u39 39) u72 72) u103 103)
  have u81 := (R (R (R (R Z4018 u8 8) u39 39) u72 72) u103 103)
  have u33 := (R (R (R (R Z4019 u8 8) u39 39) u72 72) u103 103)
  have u97 := (R (R (R (R Z4020 u8 8) u39 39) u72 72) u103 103)
  have u13 := (R (R (R (R Z6345 u16 16) u64 64) u80 80) u128 128)
  have u77 := (R (R (R (R Z6346 u16 16) u64 64) u80 80) u128 128)
  have u125 := (R (R (R (R Z6348 u16 16) u64 64) u80 80) u128 128)
  have good : Claims4 f s34287 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3462,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u20 Z1003 20),(R (R Z4971 u39 39) u103 103),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5710,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2435,Z7354,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z233 65),Z3756,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1180,Z5123,Z1180,Z1180⟩,⟨Z1853,Z6756,Z1853,Z1853⟩,⟨(R u20 Z2647 20),(R (R Z7470 u16 16) u80 80),(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z503,(R (R Z4744 u8 8) u72 72),Z503,Z503⟩,⟨Z1343,Z5261,Z1343,Z1343⟩,⟨(R (R Z2081 u72 72) u103 103),Z6832,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2852,(R (R Z7604 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4844 u8 8) u72 72),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u124 Z1458 124),(R (R Z5524 u39 39) u103 103),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2242,Z7181,Z2242,Z2242⟩,⟨Z3042,(R (R Z7726 u64 64) u128 128),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3559,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1088 93),Z5005,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1753,Z5734,Z1753,Z1753⟩,⟨(R u113 Z2506 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3794,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u20 Z1202 20),Z5151,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u45 Z1879 45),Z6776,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2731 u125 125),Z7498,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z530,(R (R Z4769 u8 8) u72 72),Z530,Z530⟩,⟨Z1360,(R (R Z5291 u39 39) u103 103),Z1360,Z1360⟩,⟨(R Z2159 u46 46),Z6854,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z2885,Z7635,Z2885,Z2885⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z4867 u8 8) u72 72),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1501 29),Z5588,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2270,Z7230,Z2270,Z2270⟩,⟨(R (R u124 Z3101 124) u128 128),(R (R Z7765 u64 64) u128 128),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3615,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1124,(R (R Z5029 u39 39) u103 103),Z1124,Z1124⟩,⟨(R (R Z1812 u97 97) u103 103),Z5773,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 Z2550 113),(R (R Z7427 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3830,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1251 u72 72),Z5208,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1951,Z6794,Z1951,Z1951⟩,⟨Z2776,Z7536,Z2776,Z2776⟩⟩,⟨⟨Z556,(R (R Z4803 u8 8) u72 72),Z556,Z556⟩,⟨Z1396,(R (R Z5446 u39 39) u103 103),Z1396,Z1396⟩,⟨Z2187,(R (R Z6880 u64 64) u128 128),Z2187,Z2187⟩,⟨(R Z2942 u125 125),(R (R Z7659 u64 64) u128 128),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z928,(R (R Z4900 u8 8) u72 72),Z928,Z928⟩,⟨(R Z1552 u126 126),(R (R Z5631 u39 39) u103 103),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨Z2286,(R (R Z7277 u64 64) u128 128),Z2286,Z2286⟩,⟨(R (R Z3259 u125 125) u128 128),Z7806,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3668,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1147,Z5066,Z1147,Z1147⟩,⟨Z1829,(R (R Z5822 u39 39) u103 103),Z1829,Z1829⟩,⟨(R u49 Z2588 49),(R (R Z7447 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z477,Z3880,Z477,Z477⟩,⟨Z1316,Z5231,Z1316,Z1316⟩,⟨Z1976,Z6813,Z1976,Z1976⟩,⟨Z2820,(R (R Z7565 u64 64) u128 128),Z2820,Z2820⟩⟩,⟨⟨Z579,(R (R Z4821 u8 8) u72 72),Z579,Z579⟩,⟨Z1419,Z5477,Z1419,Z1419⟩,⟨Z2222,(R (R Z6991 u64 64) u128 128),Z2222,Z2222⟩,⟨Z3012,(R (R Z7696 u64 64) u128 128),Z3012,Z3012⟩⟩,⟨⟨(R (R Z985 u81 81) u84 84),Z4927,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R u93 Z1590 93),Z5671,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2360 109),Z7313,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3339,(R (R Z7839 u64 64) u128 128),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3495,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z1007 20),Z4990,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1712,(R (R Z5717 u39 39) u103 103),Z1712,Z1712⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z7364,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z264,Z3761,Z264,Z264⟩,⟨Z1186,(R (R Z5130 u39 39) u103 103),Z1186,Z1186⟩,⟨Z1857,Z6762,Z1857,Z1857⟩,⟨(R u124 Z2662 124),(R (R (R (R Z7478 u16 16) u64 64) u80 80) u128 128),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z507,(R (R Z4751 u8 8) u72 72),Z507,Z507⟩,⟨Z1348,(R (R Z5269 u39 39) u103 103),Z1348,Z1348⟩,⟨(R u109 Z2115 109),(R (R Z6838 u64 64) u128 128),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2864 u64 64),Z7613,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R (R Z694 u13 13) u16 16) u46 46),(R (R Z4850 u8 8) u72 72),(R (R (R Z694 u13 13) u16 16) u46 46),(R (R (R Z694 u13 13) u16 16) u46 46)⟩,⟨(R u29 Z1473 29),Z5533,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2247,(R (R Z7190 u16 16) u80 80),Z2247,Z2247⟩,⟨(R u124 Z3080 124),Z7734,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3572,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1099,Z5011,Z1099,Z1099⟩,⟨(R Z1760 u97 97),Z5742,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2512 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z314,Z3811,Z314,Z314⟩,⟨(R u20 Z1208 20),Z5161,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u109 Z1906 109),(R (R Z6780 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u62 Z2745 62),Z7506,(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨Z541,(R (R Z4773 u8 8) u72 72),Z541,Z541⟩,⟨Z1369,Z5299,Z1369,Z1369⟩,⟨Z2170,Z6858,Z2170,Z2170⟩,⟨(R Z2890 u128 128),Z7639,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z768,(R (R Z4872 u8 8) u72 72),Z768,Z768⟩,⟨(R u29 Z1505 29),Z5597,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u124 Z2274 124),Z7240,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),Z7774,(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3620,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1133,Z5038,Z1133,Z1133⟩,⟨(R (R Z1817 u97 97) u103 103),Z5785,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u113 Z2554 113),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3852,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1255 29),Z5212,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1957,Z6800,Z1957,Z1957⟩,⟨(R Z2784 u126 126),Z7547,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z560,(R (R Z4807 u8 8) u72 72),Z560,Z560⟩,⟨Z1406,Z5453,Z1406,Z1406⟩,⟨Z2193,(R (R Z6933 u16 16) u80 80),Z2193,Z2193⟩,⟨(R u62 Z2964 62),Z7667,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z4909,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R u29 Z1556 29),Z5653,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2302 45),(R (R Z7293 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3317,(R (R Z7816 u64 64) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3710,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1152,Z5090,Z1152,Z1152⟩,⟨Z1833,Z5859,Z1833,Z1833⟩,⟨(R u113 Z2602 113),(R (R Z7453 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z488,Z3885,Z488,Z488⟩,⟨Z1323,Z5238,Z1323,Z1323⟩,⟨Z2044,Z6818,Z2044,Z2044⟩,⟨(R Z2834 u103 103),Z7572,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4827 u8 8) u72 72),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u20 Z1427 20),(R (R Z5484 u39 39) u103 103),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2229,Z7022,Z2229,Z2229⟩,⟨(R Z3023 u60 60),(R (R Z7704 u64 64) u128 128),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u20 Z991 20),Z4931,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u93 Z1594 93),Z5679,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2383 45),Z7321,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨Z35,Z3506,Z35,Z35⟩,⟨Z1042,(R (R Z4994 u39 39) u103 103),Z1042,Z1042⟩,⟨(R Z1733 u33 33),Z5724,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R Z2482 u128 128),Z7386,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z282,Z3765,Z282,Z282⟩,⟨Z1194,Z5139,Z1194,Z1194⟩,⟨Z1862,Z6766,Z1862,Z1862⟩,⟨(R u124 Z2671 124),(R (R (R (R Z7487 u16 16) u64 64) u80 80) u128 128),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z511,(R (R Z4756 u8 8) u72 72),Z511,Z511⟩,⟨Z1352,Z5276,Z1352,Z1352⟩,⟨(R Z2133 u97 97),Z6842,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2869,Z7621,Z2869,Z2869⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R (R Z4855 u8 8) u72 72),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u93 Z1484 93),Z5558,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2255,(R (R Z7194 u16 16) u80 80),Z2255,Z2255⟩,⟨(R u124 Z3087 124),Z7742,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3589,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1111,Z5015,Z1111,Z1111⟩,⟨Z1765,Z5757,Z1765,Z1765⟩,⟨(R u49 Z2523 49),(R (R Z7417 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z343,Z3817,Z343,Z343⟩,⟨Z1216,(R (R Z5168 u39 39) u103 103),Z1216,Z1216⟩,⟨Z1925,(R (R Z6784 u16 16) u80 80),Z1925,Z1925⟩,⟨(R u62 Z2752 62),Z7517,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z545,(R (R Z4777 u8 8) u72 72),Z545,Z545⟩,⟨Z1381,Z5422,Z1381,Z1381⟩,⟨Z2177,Z6864,Z2177,Z2177⟩,⟨(R u49 Z2895 49),Z7644,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R (R (R Z4878 u8 8) u39 39) u72 72) u103 103),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5611,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u124 Z2278 124),Z7257,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),Z7785,(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3639,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1138,Z5053,Z1138,Z1138⟩,⟨Z1821,(R (R Z5795 u39 39) u103 103),Z1821,Z1821⟩,⟨(R u113 Z2558 113),(R (R Z7437 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z455 u77 77),Z3868,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1287 93),Z5216,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1967,(R (R Z6805 u64 64) u128 128),Z1967,Z1967⟩,⟨Z2796,Z7552,Z2796,Z2796⟩⟩,⟨⟨Z564,(R (R Z4813 u8 8) u72 72),Z564,Z564⟩,⟨Z1410,Z5458,Z1410,Z1410⟩,⟨Z2203,(R (R (R (R Z6945 u16 16) u64 64) u80 80) u128 128),Z2203,Z2203⟩,⟨(R u124 Z2976 124),(R (R Z7672 u64 64) u128 128),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u20 Z943 20),(R (R Z4913 u39 39) u103 103),(R u20 Z943 20),(R u20 Z943 20)⟩,⟨(R u29 Z1566 29),Z5657,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2315 109),(R (R Z7299 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3321,(R (R Z7822 u64 64) u128 128),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),Z3722,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1164,(R (R Z5094 u39 39) u103 103),Z1164,Z1164⟩,⟨Z1837,Z6725,Z1837,Z1837⟩,⟨(R u113 Z2612 113),(R (R (R (R Z7460 u16 16) u64 64) u80 80) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z495,(R (R Z4736 u8 8) u72 72),Z495,Z495⟩,⟨Z1330,(R (R Z5250 u39 39) u103 103),Z1330,Z1330⟩,⟨(R (R Z2054 u8 8) u39 39),Z6822,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R Z2839 u103 103),Z7578,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z600,(R (R Z4831 u8 8) u72 72),Z600,Z600⟩,⟨Z1442,Z5493,Z1442,Z1442⟩,⟨Z2233,(R (R (R (R Z7081 u16 16) u64 64) u80 80) u128 128),Z2233,Z2233⟩,⟨(R u124 Z3030 124),(R (R Z7711 u64 64) u128 128),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u20 Z995 20),Z4955,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1627 u16 16),(R (R Z5686 u39 39) u103 103),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u45 Z2395 45),Z7336,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3531,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1076 93),Z5001,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1749,(R (R Z5728 u39 39) u103 103),Z1749,Z1749⟩,⟨(R (R Z2486 u80 80) u128 128),(R (R Z7402 u16 16) u80 80),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z292,Z3773,Z292,Z292⟩,⟨Z1198,Z5144,Z1198,Z1198⟩,⟨Z1867,Z6771,Z1867,Z1867⟩,⟨(R u49 Z2693 49),Z7492,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z519,(R (R (R (R Z4760 u8 8) u39 39) u72 72) u103 103),Z519,Z519⟩,⟨Z1356,Z5284,Z1356,Z1356⟩,⟨Z2151,Z6848,Z2151,Z2151⟩,⟨Z2876,(R (R Z7631 u64 64) u128 128),Z2876,Z2876⟩⟩,⟨⟨(R Z722 u77 77),(R (R Z4861 u8 8) u72 72),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u93 Z1490 93),(R (R Z5562 u39 39) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2266 u60 60),Z7206,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3094 124),(R (R Z7758 u64 64) u128 128),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3595,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1118,Z5022,Z1118,Z1118⟩,⟨(R (R Z1791 u33 33) u39 39),(R (R Z5767 u39 39) u103 103),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u49 Z2530 49),(R (R Z7423 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3824,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1236,Z5177,Z1236,Z1236⟩,⟨Z1934,(R (R Z6789 u16 16) u80 80),Z1934,Z1934⟩,⟨Z2764,Z7528,Z2764,Z2764⟩⟩,⟨⟨Z550,(R (R Z4799 u8 8) u72 72),Z550,Z550⟩,⟨Z1385,Z5436,Z1385,Z1385⟩,⟨Z2183,Z6871,Z2183,Z2183⟩,⟨(R u113 Z2928 113),Z7652,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u20 Z897 20),(R (R Z4885 u8 8) u72 72),(R u20 Z897 20),(R u20 Z897 20)⟩,⟨(R u93 Z1529 93),Z5621,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u124 Z2282 124),Z7265,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7797,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3651,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1143,Z5062,Z1143,Z1143⟩,⟨Z1825,Z5803,Z1825,Z1825⟩,⟨(R u49 Z2578 49),(R (R (R (R Z7443 u16 16) u64 64) u80 80) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z471,Z3876,Z471,Z471⟩,⟨Z1307,Z5224,Z1307,Z1307⟩,⟨Z1972,Z6809,Z1972,Z1972⟩,⟨(R Z2810 u39 39),(R (R Z7556 u64 64) u128 128),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z569,(R (R Z4817 u8 8) u72 72),Z569,Z569⟩,⟨Z1414,Z5468,Z1414,Z1414⟩,⟨Z2217,Z6975,Z2217,Z2217⟩,⟨Z2992,Z7688,Z2992,Z2992⟩⟩,⟨⟨Z980,Z4920,Z980,Z980⟩,⟨(R u93 Z1580 93),(R (R Z5664 u39 39) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z7305 u16 16) u80 80),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,⟨Z3328,(R (R Z7829 u64 64) u128 128),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3733,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1175,Z5101,Z1175,Z1175⟩,⟨Z1847,(R (R Z6749 u16 16) u80 80),Z1847,Z1847⟩,⟨(R u113 Z2616 113),(R (R Z7464 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z499,(R (R Z4740 u8 8) u72 72),Z499,Z499⟩,⟨Z1336,Z5257,Z1336,Z1336⟩,⟨Z2073,(R (R Z6828 u64 64) u128 128),Z2073,Z2073⟩,⟨Z2844,Z7594,Z2844,Z2844⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4839 u8 8) u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u124 Z1449 124),(R (R Z5513 u39 39) u103 103),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2238,Z7158,Z2238,Z2238⟩,⟨(R u124 Z3034 124),(R (R Z7717 u64 64) u128 128),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u20 Z999 20),Z4959,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5694,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u109 Z2412 109),Z7346,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3463,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z1004 20),Z4980,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5711,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R (R Z2456 u46 46) u64 64),Z7356,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩⟩,⟨⟨(R Z244 u77 77),Z3758,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1181,Z5127,Z1181,Z1181⟩,⟨Z1854,Z6757,Z1854,Z1854⟩,⟨(R Z2649 u60 60),(R (R Z7471 u16 16) u80 80),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z504,(R (R Z4745 u8 8) u72 72),Z504,Z504⟩,⟨Z1344,Z5262,Z1344,Z1344⟩,⟨(R Z2082 u72 72),Z6833,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2853,Z7606,Z2853,Z2853⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4845 u8 8) u72 72),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1468 29),Z5525,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2243,Z7185,Z2243,Z2243⟩,⟨Z3043,(R (R Z7729 u64 64) u128 128),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3563,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1091 u81 81),Z5006,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1755,Z5737,Z1755,Z1755⟩,⟨(R u113 Z2507 113),(R (R Z7407 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3795,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1203,Z5153,Z1203,Z1203⟩,⟨(R u45 Z1880 45),Z6777,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2734,(R (R Z7500 u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨Z531,(R (R Z4770 u8 8) u72 72),Z531,Z531⟩,⟨Z1363,Z5292,Z1363,Z1363⟩,⟨(R Z2161 u46 46),(R (R Z6855 u64 64) u128 128),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z2887 u128 128),Z7636,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R (R (R Z4868 u8 8) u39 39) u72 72) u103 103),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1502 29),Z5589,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u124 Z2271 124),Z7233,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z3102 124),(R (R Z7767 u64 64) u128 128),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3616,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1127,(R (R Z5030 u39 39) u103 103),Z1127,Z1127⟩,⟨(R (R Z1813 u97 97) u103 103),Z5775,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u113 Z2551 113),(R (R Z7428 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3842,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R Z1252 u72 72) u84 84),Z5209,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z1953,Z6795,Z1953,Z1953⟩,⟨Z2779,Z7537,Z2779,Z2779⟩⟩,⟨⟨Z557,(R (R Z4804 u8 8) u72 72),Z557,Z557⟩,⟨Z1400,Z5447,Z1400,Z1400⟩,⟨Z2188,(R (R Z6882 u64 64) u128 128),Z2188,Z2188⟩,⟨Z2946,Z7660,Z2946,Z2946⟩⟩,⟨⟨Z929,Z4904,Z929,Z929⟩,⟨Z1553,Z5634,Z1553,Z1553⟩,⟨(R u124 Z2287 124),Z7278,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z7807 u64 64) u128 128),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨Z176,Z3689,Z176,Z176⟩,⟨Z1148,Z5067,Z1148,Z1148⟩,⟨Z1830,(R (R Z5827 u39 39) u103 103),Z1830,Z1830⟩,⟨(R u49 Z2589 49),(R (R Z7448 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z478,Z3881,Z478,Z478⟩,⟨Z1317,Z5234,Z1317,Z1317⟩,⟨Z2030,Z6815,Z2030,Z2030⟩,⟨Z2822,Z7567,Z2822,Z2822⟩⟩,⟨⟨Z580,(R (R Z4822 u8 8) u72 72),Z580,Z580⟩,⟨(R u20 Z1421 20),Z5480,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2223,(R (R Z7000 u64 64) u128 128),Z2223,Z2223⟩,⟨Z3016,Z7698,Z3016,Z3016⟩⟩,⟨⟨(R (R Z986 u81 81) u84 84),Z4928,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R u93 Z1591 93),Z5673,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2362 109),Z7314,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3359,Z7843,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3496,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z1008 20),Z4991,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1723,Z5718,Z1723,Z1723⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z7370,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z267,Z3762,Z267,Z267⟩,⟨Z1187,Z5131,Z1187,Z1187⟩,⟨Z1858,(R (R Z6763 u64 64) u128 128),Z1858,Z1858⟩,⟨(R u124 Z2665 124),(R (R Z7481 u16 16) u80 80),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z508,(R (R Z4753 u8 8) u72 72),Z508,Z508⟩,⟨Z1349,Z5270,Z1349,Z1349⟩,⟨(R u109 Z2116 109),Z6839,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2865 u64 64),(R (R Z7617 u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R (R Z695 u13 13) u16 16) u46 46),(R (R (R (R Z4851 u8 8) u39 39) u72 72) u103 103),(R (R (R Z695 u13 13) u16 16) u46 46),(R (R (R Z695 u13 13) u16 16) u46 46)⟩,⟨(R u29 Z1474 29),(R (R Z5543 u39 39) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2249,(R (R Z7191 u16 16) u80 80),Z2249,Z2249⟩,⟨(R u124 Z3081 124),Z7735,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3574,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1105,Z5012,Z1105,Z1105⟩,⟨(R Z1761 u97 97),Z5743,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2515 113),(R (R Z7414 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z317,Z3813,Z317,Z317⟩,⟨Z1210,Z5164,Z1210,Z1210⟩,⟨(R u109 Z1917 109),(R (R Z6781 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u62 Z2748 62),Z7507,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z542,(R (R Z4774 u8 8) u72 72),Z542,Z542⟩,⟨Z1370,Z5302,Z1370,Z1370⟩,⟨Z2171,Z6861,Z2171,Z2171⟩,⟨(R Z2891 u128 128),Z7641,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R (R Z4875 u8 8) u72 72),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u29 Z1506 29),Z5599,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2275,Z7241,Z2275,Z2275⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7775 u64 64) u128 128),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3632,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1134,Z5041,Z1134,Z1134⟩,⟨Z1818,(R (R Z5789 u39 39) u103 103),Z1818,Z1818⟩,⟨(R u113 Z2555 113),(R (R Z7434 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3854,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1278 u17 17),Z5213,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z1961,Z6801,Z1961,Z1961⟩,⟨(R Z2786 u126 126),Z7549,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z561,(R (R Z4808 u8 8) u72 72),Z561,Z561⟩,⟨Z1407,Z5455,Z1407,Z1407⟩,⟨Z2197,(R (R Z6934 u16 16) u80 80),Z2197,Z2197⟩,⟨(R u62 Z2965 62),Z7668,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z4910,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R u29 Z1557 29),Z5654,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R Z7296 u16 16) u80 80),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61)⟩,⟨Z3318,(R (R Z7817 u64 64) u128 128),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3715,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1154,Z5091,Z1154,Z1154⟩,⟨Z1834,Z6714,Z1834,Z1834⟩,⟨(R u113 Z2603 113),(R (R Z7454 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z489,Z3886,Z489,Z489⟩,⟨Z1327,(R (R Z5239 u39 39) u103 103),Z1327,Z1327⟩,⟨Z2047,Z6819,Z2047,Z2047⟩,⟨(R Z2836 u103 103),Z7573,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z593,(R (R Z4828 u8 8) u72 72),Z593,Z593⟩,⟨(R u20 Z1430 20),(R (R Z5487 u39 39) u103 103),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2230,(R (R Z7026 u64 64) u128 128),Z2230,Z2230⟩,⟨(R u124 Z3026 124),Z7706,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u20 Z992 20),Z4933,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u93 Z1595 93),(R (R Z5680 u39 39) u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2385 45),Z7326,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3510,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1044 29),Z4995,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1735 u33 33),(R (R Z5725 u39 39) u103 103),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R Z2483 u80 80),(R (R Z7398 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z283,Z3767,Z283,Z283⟩,⟨Z1195,(R (R Z5140 u39 39) u103 103),Z1195,Z1195⟩,⟨Z1863,Z6768,Z1863,Z1863⟩,⟨(R Z2677 u84 84),(R (R (R (R Z7488 u16 16) u64 64) u80 80) u128 128),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z512,(R (R Z4757 u8 8) u72 72),Z512,Z512⟩,⟨Z1353,(R (R Z5277 u39 39) u103 103),Z1353,Z1353⟩,⟨Z2136,Z6843,Z2136,Z2136⟩,⟨Z2870,(R (R Z7622 u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R (R Z4858 u8 8) u72 72),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u93 Z1485 93),(R (R Z5559 u39 39) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2257,(R (R Z7195 u16 16) u80 80),Z2257,Z2257⟩,⟨(R u124 Z3088 124),(R (R Z7747 u64 64) u128 128),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3591,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1114,Z5017,Z1114,Z1114⟩,⟨Z1774,Z5760,Z1774,Z1774⟩,⟨(R u49 Z2524 49),(R (R Z7418 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3818,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u20 Z1219 20),(R (R Z5171 u39 39) u103 103),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z1927,(R (R Z6785 u16 16) u80 80),Z1927,Z1927⟩,⟨(R u62 Z2754 62),Z7519,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z546,(R (R Z4779 u8 8) u72 72),Z546,Z546⟩,⟨Z1382,Z5432,Z1382,Z1382⟩,⟨Z2179,Z6867,Z2179,Z2179⟩,⟨(R u49 Z2901 49),Z7645,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R Z776 u77 77),(R (R (R (R Z4879 u8 8) u39 39) u72 72) u103 103),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5613,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2279,Z7259,Z2279,Z2279⟩,⟨Z3211,(R (R Z7786 u64 64) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3641,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1139,Z5058,Z1139,Z1139⟩,⟨Z1822,Z5796,Z1822,Z1822⟩,⟨Z2574,(R (R Z7438 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z459,Z3873,Z459,Z459⟩,⟨(R u93 Z1292 93),Z5218,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1968,Z6806,Z1968,Z1968⟩,⟨Z2802,Z7553,Z2802,Z2802⟩⟩,⟨⟨Z565,(R (R Z4814 u8 8) u72 72),Z565,Z565⟩,⟨Z1411,Z5463,Z1411,Z1411⟩,⟨Z2205,Z6952,Z2205,Z2205⟩,⟨(R u124 Z2986 124),Z7673,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u20 Z945 20),Z4914,(R u20 Z945 20),(R u20 Z945 20)⟩,⟨(R u29 Z1567 29),Z5659,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2318 109),(R (R Z7300 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3323,Z7823,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3726,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1167,Z5095,Z1167,Z1167⟩,⟨Z1838,(R (R Z6730 u64 64) u128 128),Z1838,Z1838⟩,⟨(R u113 Z2613 113),(R (R Z7461 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z496,(R (R Z4737 u8 8) u72 72),Z496,Z496⟩,⟨Z1332,Z5251,Z1332,Z1332⟩,⟨Z2067,Z6823,Z2067,Z2067⟩,⟨Z2840,Z7582,Z2840,Z2840⟩⟩,⟨⟨Z605,(R (R Z4834 u8 8) u72 72),Z605,Z605⟩,⟨(R u124 Z1443 124),Z5498,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2235,(R (R Z7094 u64 64) u128 128),Z2235,Z2235⟩,⟨(R u124 Z3031 124),Z7712,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u20 Z996 20),Z4956,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1628 u64 64),Z5687,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u45 Z2398 45),Z7341,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3536,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1077 93),Z5002,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1750,(R (R Z5731 u39 39) u103 103),Z1750,Z1750⟩,⟨(R (R Z2487 u80 80) u128 128),(R (R Z7403 u16 16) u80 80),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨Z293,Z3774,Z293,Z293⟩,⟨Z1199,Z5147,Z1199,Z1199⟩,⟨Z1868,Z6772,Z1868,Z1868⟩,⟨(R u113 Z2708 113),Z7494,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z522,(R (R Z4761 u8 8) u72 72),Z522,Z522⟩,⟨Z1357,(R (R Z5285 u39 39) u103 103),Z1357,Z1357⟩,⟨Z2152,Z6849,Z2152,Z2152⟩,⟨Z2878,(R (R Z7632 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨Z724,(R (R Z4862 u8 8) u72 72),Z724,Z724⟩,⟨(R u93 Z1493 93),(R (R Z5565 u39 39) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2267 u60 60),Z7218,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3098 124),Z7759,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3596,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1119,Z5023,Z1119,Z1119⟩,⟨Z1799,Z5768,Z1799,Z1799⟩,⟨(R u49 Z2531 49),(R (R Z7424 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3825,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1242,Z5179,Z1242,Z1242⟩,⟨Z1936,(R (R Z6790 u16 16) u80 80),Z1936,Z1936⟩,⟨Z2770,(R (R Z7530 u64 64) u128 128),Z2770,Z2770⟩⟩,⟨⟨Z551,(R (R Z4800 u8 8) u72 72),Z551,Z551⟩,⟨Z1392,Z5442,Z1392,Z1392⟩,⟨Z2184,Z6872,Z2184,Z2184⟩,⟨(R u113 Z2933 113),Z7653,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z908 u17 17),(R (R Z4888 u8 8) u72 72),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u93 Z1531 93),Z5624,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2283,Z7266,Z2283,Z2283⟩,⟨(R (R Z3235 u61 61) u64 64),Z7798,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3656,Z141,Z141⟩,⟨Z1144,Z5063,Z1144,Z1144⟩,⟨Z1826,Z5806,Z1826,Z1826⟩,⟨(R u49 Z2579 49),(R (R Z7444 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z472,Z3877,Z472,Z472⟩,⟨Z1310,Z5226,Z1310,Z1310⟩,⟨Z1973,Z6810,Z1973,Z1973⟩,⟨Z2815,Z7558,Z2815,Z2815⟩⟩,⟨⟨Z573,(R (R (R (R Z4818 u8 8) u39 39) u72 72) u103 103),Z573,Z573⟩,⟨(R u20 Z1415 20),Z5469,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2218,Z6977,Z2218,Z2218⟩,⟨(R Z2997 u126 126),Z7689,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z981,Z4922,Z981,Z981⟩,⟨(R u93 Z1581 93),Z5666,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2356 109),(R (R (R (R Z7306 u16 16) u64 64) u80 80) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3331,(R (R Z7831 u64 64) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3735,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1177,Z5103,Z1177,Z1177⟩,⟨Z1848,Z6753,Z1848,Z1848⟩,⟨(R u113 Z2617 113),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z500,(R (R Z4741 u8 8) u72 72),Z500,Z500⟩,⟨Z1337,Z5258,Z1337,Z1337⟩,⟨(R (R Z2078 u72 72) u103 103),Z6829,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2846,(R (R Z7596 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4840 u8 8) u72 72),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1451,Z5521,Z1451,Z1451⟩,⟨Z2239,(R (R Z7173 u16 16) u80 80),Z2239,Z2239⟩,⟨(R u124 Z3035 124),Z7718,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u20 Z1000 20),Z4960,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5697,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u109 Z2420 109),Z7348,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3465,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z1005 20),(R (R Z4983 u39 39) u103 103),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5713,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R (R Z2457 u16 16) u46 46),(R (R Z7361 u64 64) u128 128),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩⟩,⟨⟨Z247,Z3759,Z247,Z247⟩,⟨Z1183,Z5128,Z1183,Z1183⟩,⟨Z1855,Z6758,Z1855,Z1855⟩,⟨(R u124 Z2659 124),(R (R Z7472 u16 16) u80 80),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z505,(R (R Z4747 u8 8) u72 72),Z505,Z505⟩,⟨Z1345,Z5264,Z1345,Z1345⟩,⟨(R u45 Z2084 45),Z6834,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2856,(R (R Z7611 u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨Z671,(R (R Z4848 u8 8) u72 72),Z671,Z671⟩,⟨(R u29 Z1469 29),Z5526,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2244,(R (R Z7187 u64 64) u128 128),Z2244,Z2244⟩,⟨Z3044,(R (R Z7731 u64 64) u128 128),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3564,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1095,Z5007,Z1095,Z1095⟩,⟨Z1756,Z5738,Z1756,Z1756⟩,⟨(R u113 Z2508 113),(R (R (R (R Z7410 u16 16) u64 64) u80 80) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3799,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1205,Z5156,Z1205,Z1205⟩,⟨(R (R Z1894 u33 33) u39 39),(R (R Z6778 u64 64) u128 128),(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,⟨(R u62 Z2736 62),Z7501,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z536,(R (R Z4771 u8 8) u72 72),Z536,Z536⟩,⟨Z1364,Z5294,Z1364,Z1364⟩,⟨Z2164,Z6856,Z2164,Z2164⟩,⟨(R Z2888 u128 128),Z7637,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z750 u13 13),(R (R Z4869 u8 8) u72 72),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u29 Z1503 29),(R (R Z5590 u39 39) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2272,Z7238,Z2272,Z2272⟩,⟨(R (R u124 Z3103 124) u128 128),Z7769,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3618,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1128,(R (R Z5032 u39 39) u103 103),Z1128,Z1128⟩,⟨(R (R Z1814 u97 97) u103 103),Z5778,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u113 Z2552 113),(R (R Z7429 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3843,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1253 u72 72) u84 84),Z5210,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z1954,Z6797,Z1954,Z1954⟩,⟨(R Z2781 u126 126),(R (R Z7538 u64 64) u128 128),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z558,(R (R (R (R Z4805 u8 8) u39 39) u72 72) u103 103),Z558,Z558⟩,⟨Z1402,Z5448,Z1402,Z1402⟩,⟨Z2189,Z6927,Z2189,Z2189⟩,⟨(R u62 Z2952 62),Z7661,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z4906,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R u29 Z1554 29),Z5639,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u124 Z2288 124),Z7284,(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z7811 u64 64) u128 128),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨Z182,Z3694,Z182,Z182⟩,⟨Z1149,Z5069,Z1149,Z1149⟩,⟨Z1831,Z5839,Z1831,Z1831⟩,⟨(R u49 Z2591 49),(R (R Z7450 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z483,Z3882,Z483,Z483⟩,⟨Z1321,Z5235,Z1321,Z1321⟩,⟨Z2041,Z6816,Z2041,Z2041⟩,⟨Z2828,Z7569,Z2828,Z2828⟩⟩,⟨⟨Z581,(R (R Z4825 u8 8) u72 72),Z581,Z581⟩,⟨(R u20 Z1424 20),(R (R Z5481 u39 39) u103 103),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2224,Z7017,Z2224,Z2224⟩,⟨Z3017,Z7699,Z3017,Z3017⟩⟩,⟨⟨(R Z988 u81 81),(R (R Z4929 u39 39) u103 103),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u93 Z1592 93),Z5674,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2364 109),Z7318,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3372,(R (R Z7845 u64 64) u128 128),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3498,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z1009 20),Z4992,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1729,Z5719,Z1729,Z1729⟩,⟨Z2466,Z7371,Z2466,Z2466⟩⟩,⟨⟨(R Z270 u8 8),Z3763,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1190,Z5137,Z1190,Z1190⟩,⟨Z1859,(R (R Z6764 u16 16) u80 80),Z1859,Z1859⟩,⟨Z2666,(R (R (R (R Z7482 u16 16) u64 64) u80 80) u128 128),Z2666,Z2666⟩⟩,⟨⟨Z509,(R (R Z4754 u8 8) u72 72),Z509,Z509⟩,⟨Z1350,Z5271,Z1350,Z1350⟩,⟨(R u109 Z2121 109),Z6840,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2866 u64 64),Z7618,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R (R Z696 u13 13) u46 46),(R (R Z4852 u8 8) u72 72),(R (R Z696 u13 13) u46 46),(R (R Z696 u13 13) u46 46)⟩,⟨(R u29 Z1477 29),Z5553,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2251,(R (R Z7192 u16 16) u80 80),Z2251,Z2251⟩,⟨(R u124 Z3082 124),(R (R Z7740 u64 64) u128 128),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3575,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1107,(R (R Z5013 u39 39) u103 103),Z1107,Z1107⟩,⟨(R Z1762 u97 97),Z5749,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z7415 u16 16) u80 80),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3814,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u20 Z1212 20),(R (R Z5165 u39 39) u103 103),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R Z6782 u16 16) u80 80),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u62 Z2749 62),(R (R Z7511 u64 64) u128 128),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z543,(R (R Z4775 u8 8) u72 72),Z543,Z543⟩,⟨Z1376,Z5309,Z1376,Z1376⟩,⟨Z2175,(R (R Z6862 u64 64) u128 128),Z2175,Z2175⟩,⟨(R Z2892 u128 128),(R (R Z7642 u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R (R (R Z4876 u8 8) u39 39) u72 72) u103 103),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5604,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u124 Z2276 124),Z7242,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),Z7776,(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3633,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1135,Z5043,Z1135,Z1135⟩,⟨Z1819,(R (R Z5790 u39 39) u103 103),Z1819,Z1819⟩,⟨(R u113 Z2556 113),(R (R Z7435 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3861,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1281 93),(R (R Z5214 u39 39) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1962,Z6803,Z1962,Z1962⟩,⟨Z2787,Z7550,Z2787,Z2787⟩⟩,⟨⟨Z562,(R (R Z4809 u8 8) u72 72),Z562,Z562⟩,⟨Z1408,(R (R Z5456 u39 39) u103 103),Z1408,Z1408⟩,⟨Z2198,(R (R Z6940 u16 16) u80 80),Z2198,Z2198⟩,⟨(R Z2970 u60 60),Z7669,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z934 u81 81),Z4911,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u29 Z1564 29),(R (R Z5655 u39 39) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2313 109),(R (R Z7297 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3319,Z7818,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z3716,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1158,Z5092,Z1158,Z1158⟩,⟨Z1835,(R (R Z6716 u16 16) u80 80),Z1835,Z1835⟩,⟨(R u113 Z2604 113),(R (R Z7455 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z491,(R (R Z4733 u8 8) u72 72),Z491,Z491⟩,⟨Z1328,Z5247,Z1328,Z1328⟩,⟨(R Z2051 u39 39),Z6820,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R Z2837 u103 103),Z7576,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z594,(R (R Z4829 u8 8) u72 72),Z594,Z594⟩,⟨(R Z1436 u60 60),Z5488,(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨Z2231,Z7027,Z2231,Z2231⟩,⟨(R u124 Z3028 124),Z7708,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u20 Z993 20),Z4936,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1604,(R (R Z5681 u39 39) u103 103),Z1604,Z1604⟩,⟨(R u45 Z2386 45),(R (R Z7331 u64 64) u128 128),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3521,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1065 u17 17),Z4996,(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨(R Z1736 u33 33),(R (R Z5726 u39 39) u103 103),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R (R Z2484 u80 80) u128 128),(R (R Z7399 u16 16) u80 80),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z290,Z3769,Z290,Z290⟩,⟨Z1196,Z5141,Z1196,Z1196⟩,⟨Z1865,Z6769,Z1865,Z1865⟩,⟨(R u49 Z2682 49),Z7489,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z513,(R (R Z4758 u8 8) u72 72),Z513,Z513⟩,⟨Z1354,Z5279,Z1354,Z1354⟩,⟨Z2139,Z6846,Z2139,Z2139⟩,⟨Z2872,Z7624,Z2872,Z2872⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R (R Z4859 u8 8) u72 72),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u93 Z1486 93),(R (R Z5560 u39 39) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2260,(R (R Z7199 u16 16) u80 80),Z2260,Z2260⟩,⟨(R u124 Z3092 124),Z7748,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨Z88,Z3593,Z88,Z88⟩,⟨Z1116,Z5020,Z1116,Z1116⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R Z5761 u39 39) u103 103),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u49 Z2525 49),(R (R Z7419 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3820,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1229,Z5172,Z1229,Z1229⟩,⟨Z1928,(R (R Z6786 u16 16) u80 80),Z1928,Z1928⟩,⟨Z2757,(R (R Z7521 u64 64) u128 128),Z2757,Z2757⟩⟩,⟨⟨Z547,(R (R Z4780 u8 8) u72 72),Z547,Z547⟩,⟨Z1383,Z5434,Z1383,Z1383⟩,⟨Z2180,(R (R Z6868 u64 64) u128 128),Z2180,Z2180⟩,⟨(R u113 Z2921 113),Z7646,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z883,(R (R (R (R Z4882 u8 8) u39 39) u72 72) u103 103),Z883,Z883⟩,⟨(R u93 Z1527 93),Z5616,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u124 Z2280 124),Z7260,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7790 u64 64) u128 128),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3642,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1140,Z5059,Z1140,Z1140⟩,⟨Z1823,Z5798,Z1823,Z1823⟩,⟨Z2575,(R (R Z7440 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z465,Z3874,Z465,Z465⟩,⟨(R u93 Z1293 93),Z5221,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1969,Z6807,Z1969,Z1969⟩,⟨Z2805,Z7554,Z2805,Z2805⟩⟩,⟨⟨Z567,(R (R Z4815 u8 8) u72 72),Z567,Z567⟩,⟨Z1412,(R (R Z5465 u39 39) u103 103),Z1412,Z1412⟩,⟨Z2209,(R (R Z6958 u64 64) u128 128),Z2209,Z2209⟩,⟨(R u124 Z2987 124),(R (R Z7677 u64 64) u128 128),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z962 u17 17),Z4915,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u29 Z1568 29),Z5662,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2319 109),(R (R Z7301 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3325,Z7824,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3729,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1170,Z5096,Z1170,Z1170⟩,⟨Z1844,Z6731,Z1844,Z1844⟩,⟨(R u113 Z2614 113),(R (R Z7462 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z497,(R (R Z4738 u8 8) u72 72),Z497,Z497⟩,⟨Z1333,Z5252,Z1333,Z1333⟩,⟨Z2068,Z6824,Z2068,Z2068⟩,⟨Z2841,Z7583,Z2841,Z2841⟩⟩,⟨⟨Z606,(R (R Z4837 u8 8) u72 72),Z606,Z606⟩,⟨Z1445,Z5510,Z1445,Z1445⟩,⟨Z2236,(R (R Z7127 u64 64) u128 128),Z2236,Z2236⟩,⟨(R u124 Z3032 124),Z7715,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u20 Z997 20),Z4957,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5689,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2409 109),Z7344,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3540,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1082 93),Z5003,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1751,Z5732,Z1751,Z1751⟩,⟨(R u49 Z2499 49),(R (R Z7404 u16 16) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3787,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1200,(R (R Z5149 u39 39) u103 103),Z1200,Z1200⟩,⟨Z1869,Z6773,Z1869,Z1869⟩,⟨(R u113 Z2719 113),Z7495,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z524,(R (R Z4764 u8 8) u72 72),Z524,Z524⟩,⟨Z1358,(R (R Z5286 u39 39) u103 103),Z1358,Z1358⟩,⟨Z2156,Z6850,Z2156,Z2156⟩,⟨Z2879,Z7633,Z2879,Z2879⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z4863 u8 8) u72 72),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5583,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R Z2268 u60 60),Z7227,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R (R u124 Z3099 124) u128 128),Z7760,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3613,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1121,Z5025,Z1121,Z1121⟩,⟨Z1800,Z5769,Z1800,Z1800⟩,⟨(R u49 Z2532 49),(R (R Z7425 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z406,Z3827,Z406,Z406⟩,⟨(R (R Z1248 u72 72) u84 84),Z5182,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1940,(R (R (R (R Z6792 u16 16) u64 64) u80 80) u128 128),Z1940,Z1940⟩,⟨Z2772,Z7532,Z2772,Z2772⟩⟩,⟨⟨Z554,(R (R Z4801 u8 8) u72 72),Z554,Z554⟩,⟨Z1394,Z5443,Z1394,Z1394⟩,⟨Z2185,(R (R Z6873 u64 64) u128 128),Z2185,Z2185⟩,⟨(R u113 Z2934 113),Z7654,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z926,(R (R Z4894 u8 8) u72 72),Z926,Z926⟩,⟨(R u93 Z1532 93),(R (R Z5625 u39 39) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u124 Z2284 124),Z7273,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R Z3237 u61 61),Z7800,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3661,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z1145,Z5064,Z1145,Z1145⟩,⟨Z1827,(R (R Z5817 u39 39) u103 103),Z1827,Z1827⟩,⟨(R u49 Z2586 49),(R (R Z7445 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z475,Z3878,Z475,Z475⟩,⟨Z1311,(R (R Z5227 u39 39) u103 103),Z1311,Z1311⟩,⟨Z1974,Z6811,Z1974,Z1974⟩,⟨Z2817,(R (R Z7560 u64 64) u128 128),Z2817,Z2817⟩⟩,⟨⟨Z574,(R (R Z4819 u8 8) u72 72),Z574,Z574⟩,⟨Z1416,Z5472,Z1416,Z1416⟩,⟨Z2219,Z6987,Z2219,Z2219⟩,⟨Z2999,Z7691,Z2999,Z2999⟩⟩,⟨⟨(R (R Z983 u81 81) u84 84),Z4925,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R u93 Z1582 93),Z5667,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2357 109),Z7307,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3335,Z7833,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3739,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1178,Z5104,Z1178,Z1178⟩,⟨Z1850,Z6754,Z1850,Z1850⟩,⟨Z2626,(R (R Z7468 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z501,(R (R Z4742 u8 8) u72 72),Z501,Z501⟩,⟨Z1341,Z5259,Z1341,Z1341⟩,⟨(R (R Z2079 u72 72) u103 103),Z6830,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2847,Z7599,Z2847,Z2847⟩⟩,⟨⟨(R Z614 u80 80),(R (R (R (R Z4841 u8 8) u39 39) u72 72) u103 103),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u124 Z1452 124),Z5522,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2240,Z7177,Z2240,Z2240⟩,⟨Z3037,Z7719,Z3037,Z3037⟩⟩,⟨⟨(R u20 Z1001 20),Z4962,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1653 u80 80),Z5704,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u109 Z2421 109),Z7349,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3488,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z1006 20),Z4987,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5716,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z7362,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z255,Z3760,Z255,Z255⟩,⟨Z1184,Z5129,Z1184,Z1184⟩,⟨Z1856,Z6760,Z1856,Z1856⟩,⟨Z2660,(R (R (R (R Z7473 u16 16) u64 64) u80 80) u128 128),Z2660,Z2660⟩⟩,⟨⟨Z506,(R (R Z4750 u8 8) u72 72),Z506,Z506⟩,⟨Z1347,Z5267,Z1347,Z1347⟩,⟨(R u109 Z2110 109),Z6836,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2859,Z7612,Z2859,Z2859⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R (R Z4849 u8 8) u72 72),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u29 Z1470 29),Z5531,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2246,(R (R Z7188 u16 16) u80 80),Z2246,Z2246⟩,⟨Z3051,Z7733,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3566,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1098,Z5008,Z1098,Z1098⟩,⟨(R Z1759 u97 97),Z5739,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2511 113),(R (R Z7411 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z300,Z3810,Z300,Z300⟩,⟨(R u20 Z1206 20),Z5159,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u109 Z1905 109),(R (R Z6779 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u62 Z2743 62),Z7505,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z539,(R (R Z4772 u8 8) u72 72),Z539,Z539⟩,⟨Z1368,Z5297,Z1368,Z1368⟩,⟨Z2166,Z6857,Z2166,Z2166⟩,⟨Z2889,Z7638,Z2889,Z2889⟩⟩,⟨⟨Z767,(R (R Z4871 u8 8) u72 72),Z767,Z767⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5594,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2273,Z7239,Z2273,Z2273⟩,⟨(R (R u124 Z3104 124) u128 128),Z7770,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3619,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1132,(R (R Z5035 u39 39) u103 103),Z1132,Z1132⟩,⟨(R Z1815 u97 97),Z5779,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2553 113),(R (R Z7430 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3847,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1254,Z5211,Z1254,Z1254⟩,⟨Z1956,Z6799,Z1956,Z1956⟩,⟨(R Z2782 u126 126),Z7546,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z559,(R (R Z4806 u8 8) u72 72),Z559,Z559⟩,⟨Z1403,Z5450,Z1403,Z1403⟩,⟨Z2192,(R (R Z6932 u16 16) u80 80),Z2192,Z2192⟩,⟨(R u62 Z2953 62),(R (R Z7666 u64 64) u128 128),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R (R Z931 u81 81) u84 84),Z4908,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R u29 Z1555 29),Z5649,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2290,(R (R Z7286 u64 64) u128 128),Z2290,Z2290⟩,⟨(R Z3263 u125 125),(R (R Z7814 u64 64) u128 128),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z3708,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1151,Z5072,Z1151,Z1151⟩,⟨Z1832,Z5849,Z1832,Z1832⟩,⟨Z2600,(R (R (R (R Z7452 u16 16) u64 64) u80 80) u128 128),Z2600,Z2600⟩⟩,⟨⟨Z486,Z3883,Z486,Z486⟩,⟨Z1322,Z5236,Z1322,Z1322⟩,⟨Z2042,(R (R Z6817 u64 64) u128 128),Z2042,Z2042⟩,⟨Z2831,Z7571,Z2831,Z2831⟩⟩,⟨⟨Z585,(R (R Z4826 u8 8) u72 72),Z585,Z585⟩,⟨Z1425,(R (R Z5482 u39 39) u103 103),Z1425,Z1425⟩,⟨Z2225,(R (R Z7021 u64 64) u128 128),Z2225,Z2225⟩,⟨Z3018,Z7702,Z3018,Z3018⟩⟩,⟨⟨(R u20 Z990 20),Z4930,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u93 Z1593 93),Z5676,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2382,(R (R Z7319 u64 64) u128 128),Z2382,Z2382⟩,⟨Z3385,(R (R Z7847 u64 64) u128 128),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3500,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u20 Z1012 20),Z4993,(R u20 Z1012 20),(R u20 Z1012 20)⟩,⟨Z1730,Z5721,Z1730,Z1730⟩,⟨Z2472,Z7383,Z2472,Z2472⟩⟩,⟨⟨Z281,Z3764,Z281,Z281⟩,⟨Z1193,Z5138,Z1193,Z1193⟩,⟨Z1860,Z6765,Z1860,Z1860⟩,⟨(R u124 Z2668 124),(R (R (R (R Z7485 u16 16) u64 64) u80 80) u128 128),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z510,(R (R Z4755 u8 8) u72 72),Z510,Z510⟩,⟨Z1351,Z5273,Z1351,Z1351⟩,⟨(R u109 Z2122 109),Z6841,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2867,Z7620,Z2867,Z2867⟩⟩,⟨⟨Z714,(R (R Z4854 u8 8) u72 72),Z714,Z714⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5555,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨Z2253,(R (R Z7193 u16 16) u80 80),Z2253,Z2253⟩,⟨(R u124 Z3086 124),Z7741,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3585,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1108,Z5014,Z1108,Z1108⟩,⟨(R Z1763 u97 97),Z5755,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2522,(R (R Z7416 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z340,Z3816,Z340,Z340⟩,⟨(R u20 Z1214 20),(R (R Z5166 u39 39) u103 103),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z1924,(R (R Z6783 u16 16) u80 80),Z1924,Z1924⟩,⟨(R u62 Z2751 62),Z7516,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z544,(R (R (R (R Z4776 u8 8) u39 39) u72 72) u103 103),Z544,Z544⟩,⟨Z1380,Z5419,Z1380,Z1380⟩,⟨Z2176,Z6863,Z2176,Z2176⟩,⟨Z2893,Z7643,Z2893,Z2893⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R (R (R Z4877 u8 8) u39 39) u72 72) u103 103),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u29 Z1508 29),(R (R Z5609 u39 39) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2277,(R (R Z7247 u64 64) u128 128),Z2277,Z2277⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R Z7781 u64 64) u128 128),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3637,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1136,Z5046,Z1136,Z1136⟩,⟨Z1820,(R (R Z5792 u39 39) u103 103),Z1820,Z1820⟩,⟨(R u113 Z2557 113),(R (R Z7436 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3866,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1286 93),Z5215,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1963,Z6804,Z1963,Z1963⟩,⟨Z2792,(R (R Z7551 u64 64) u128 128),Z2792,Z2792⟩⟩,⟨⟨Z563,(R (R Z4812 u8 8) u72 72),Z563,Z563⟩,⟨Z1409,Z5457,Z1409,Z1409⟩,⟨Z2199,(R (R Z6941 u16 16) u80 80),Z2199,Z2199⟩,⟨(R u124 Z2975 124),Z7671,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u20 Z941 20),Z4912,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u29 Z1565 29),Z5656,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2314 109),(R (R Z7298 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3320,Z7819,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),Z3718,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1160,Z5093,Z1160,Z1160⟩,⟨Z1836,Z6718,Z1836,Z1836⟩,⟨(R u113 Z2605 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z492,(R (R Z4734 u8 8) u72 72),Z492,Z492⟩,⟨Z1329,Z5249,Z1329,Z1329⟩,⟨(R (R Z2053 u8 8) u39 39),Z6821,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R Z2838 u103 103),(R (R Z7577 u64 64) u128 128),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z599,(R (R (R (R Z4830 u8 8) u39 39) u72 72) u103 103),Z599,Z599⟩,⟨Z1440,Z5490,Z1440,Z1440⟩,⟨Z2232,(R (R Z7030 u64 64) u128 128),Z2232,Z2232⟩,⟨(R u124 Z3029 124),Z7709,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u20 Z994 20),Z4954,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1606,(R (R Z5683 u39 39) u103 103),Z1606,Z1606⟩,⟨(R u45 Z2394 45),Z7334,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3528,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1070 93),Z4998,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1737 u33 33),(R (R Z5727 u39 39) u103 103),(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R Z7400 u16 16) u80 80),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z291,Z3771,Z291,Z291⟩,⟨Z1197,Z5142,Z1197,Z1197⟩,⟨Z1866,Z6770,Z1866,Z1866⟩,⟨(R u49 Z2687 49),Z7490,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z518,(R (R Z4759 u8 8) u72 72),Z518,Z518⟩,⟨Z1355,Z5281,Z1355,Z1355⟩,⟨Z2150,(R (R Z6847 u64 64) u128 128),Z2150,Z2150⟩,⟨Z2873,(R (R Z7626 u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R (R (R (R Z4860 u8 8) u39 39) u72 72) u103 103),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u93 Z1489 93),(R (R Z5561 u39 39) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2263 u60 60),(R (R (R (R Z7201 u16 16) u64 64) u80 80) u128 128),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u124 Z3093 124),(R (R Z7753 u64 64) u128 128),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3594,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1117,(R (R Z5021 u39 39) u103 103),Z1117,Z1117⟩,⟨(R Z1789 u33 33),(R (R Z5764 u39 39) u103 103),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 Z2527 49),(R (R (R (R Z7422 u16 16) u64 64) u80 80) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3823,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1231,Z5174,Z1231,Z1231⟩,⟨Z1930,(R (R Z6787 u16 16) u80 80),Z1930,Z1930⟩,⟨Z2763,Z7522,Z2763,Z2763⟩⟩,⟨⟨Z548,(R (R Z4783 u8 8) u72 72),Z548,Z548⟩,⟨Z1384,(R (R Z5435 u39 39) u103 103),Z1384,Z1384⟩,⟨Z2182,Z6869,Z2182,Z2182⟩,⟨(R u113 Z2927 113),(R (R Z7651 u64 64) u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u20 Z894 20),(R (R Z4884 u8 8) u72 72),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1528 93),Z5619,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2281,Z7261,Z2281,Z2281⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7795 u64 64) u128 128),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3647,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1142,Z5061,Z1142,Z1142⟩,⟨Z1824,Z5801,Z1824,Z1824⟩,⟨(R u49 Z2576 49),(R (R Z7441 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z466,Z3875,Z466,Z466⟩,⟨(R Z1304 u81 81),Z5223,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z1971,Z6808,Z1971,Z1971⟩,⟨(R Z2808 u39 39),Z7555,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z568,(R (R Z4816 u8 8) u72 72),Z568,Z568⟩,⟨Z1413,Z5467,Z1413,Z1413⟩,⟨Z2212,Z6965,Z2212,Z2212⟩,⟨(R u124 Z2988 124),Z7679,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z979,Z4917,Z979,Z979⟩,⟨(R u29 Z1569 29),Z5663,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2322 109),(R (R Z7303 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3327,(R (R Z7826 u64 64) u128 128),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3730,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1172,Z5098,Z1172,Z1172⟩,⟨Z1845,Z6748,Z1845,Z1845⟩,⟨(R u113 Z2615 113),(R (R Z7463 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z498,(R (R Z4739 u8 8) u72 72),Z498,Z498⟩,⟨Z1335,Z5254,Z1335,Z1335⟩,⟨Z2070,Z6827,Z2070,Z2070⟩,⟨Z2843,(R (R Z7587 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨Z611,(R (R Z4838 u8 8) u72 72),Z611,Z611⟩,⟨(R u124 Z1446 124),Z5512,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2237,(R (R Z7136 u64 64) u128 128),Z2237,Z2237⟩,⟨(R u124 Z3033 124),Z7716,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u20 Z998 20),(R (R Z4958 u39 39) u103 103),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5692,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u109 Z2411 109),Z7345,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3555,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1083 93),(R (R Z5004 u39 39) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1752,Z5733,Z1752,Z1752⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z7405 u16 16) u80 80),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3793,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1201,Z5150,Z1201,Z1201⟩,⟨Z1870,Z6774,Z1870,Z1870⟩,⟨(R u113 Z2720 113),Z7496,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z525,(R (R Z4767 u8 8) u72 72),Z525,Z525⟩,⟨Z1359,(R (R Z5288 u39 39) u103 103),Z1359,Z1359⟩,⟨(R Z2157 u46 46),Z6853,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z2882,Z7634,Z2882,Z2882⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z4864 u8 8) u72 72),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1500,Z5587,Z1500,Z1500⟩,⟨Z2269,Z7229,Z2269,Z2269⟩,⟨(R (R u124 Z3100 124) u128 128),(R (R Z7762 u64 64) u128 128),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3614,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1122,Z5028,Z1122,Z1122⟩,⟨Z1811,Z5770,Z1811,Z1811⟩,⟨(R u113 Z2549 113),(R (R Z7426 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3829,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1250 u72 72) u84 84),Z5189,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z1943,Z6793,Z1943,Z1943⟩,⟨Z2773,Z7533,Z2773,Z2773⟩⟩,⟨⟨Z555,(R (R Z4802 u8 8) u72 72),Z555,Z555⟩,⟨Z1395,Z5445,Z1395,Z1395⟩,⟨Z2186,(R (R Z6877 u64 64) u128 128),Z2186,Z2186⟩,⟨(R u113 Z2939 113),Z7658,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z927,(R (R Z4897 u8 8) u72 72),Z927,Z927⟩,⟨(R u93 Z1534 93),(R (R Z5628 u39 39) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u124 Z2285 124),Z7275,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z7802 u64 64) u128 128),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3665,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1146,(R (R Z5065 u39 39) u103 103),Z1146,Z1146⟩,⟨Z1828,(R (R Z5819 u39 39) u103 103),Z1828,Z1828⟩,⟨(R u49 Z2587 49),(R (R Z7446 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z476,Z3879,Z476,Z476⟩,⟨Z1315,Z5229,Z1315,Z1315⟩,⟨Z1975,Z6812,Z1975,Z1975⟩,⟨Z2818,(R (R Z7563 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨Z575,(R (R Z4820 u8 8) u72 72),Z575,Z575⟩,⟨(R u20 Z1418 20),Z5475,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2220,Z6989,Z2220,Z2220⟩,⟨Z3011,Z7694,Z3011,Z3011⟩⟩,⟨⟨(R (R Z984 u81 81) u84 84),Z4926,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R u93 Z1583 93),Z5668,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2359 109),Z7311,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3337,(R (R Z7836 u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3741,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1179,Z5106,Z1179,Z1179⟩,⟨Z1851,Z6755,Z1851,Z1851⟩,⟨Z2628,(R (R Z7469 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z502,(R (R (R (R Z4743 u8 8) u39 39) u72 72) u103 103),Z502,Z502⟩,⟨Z1342,(R (R Z5260 u39 39) u103 103),Z1342,Z1342⟩,⟨(R (R Z2080 u72 72) u103 103),Z6831,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2850,Z7602,Z2850,Z2850⟩⟩,⟨⟨Z615,(R (R Z4842 u8 8) u72 72),Z615,Z615⟩,⟨(R u124 Z1455 124),Z5523,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2241,Z7180,Z2241,Z2241⟩,⟨Z3038,Z7724,Z3038,Z3038⟩⟩,⟨⟨(R u20 Z1002 20),Z4965,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1654 u128 128),(R (R Z5709 u39 39) u103 103),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u109 Z2424 109),(R (R Z7352 u64 64) u128 128),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3460⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34287 ok34287)
