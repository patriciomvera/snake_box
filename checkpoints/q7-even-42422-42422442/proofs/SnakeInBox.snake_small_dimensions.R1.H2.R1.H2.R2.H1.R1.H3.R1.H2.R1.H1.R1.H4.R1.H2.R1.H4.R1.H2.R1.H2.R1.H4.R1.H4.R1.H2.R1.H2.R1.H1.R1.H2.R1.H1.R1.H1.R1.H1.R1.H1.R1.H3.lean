import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s24439 : Store4 := (node (node (node (node (node (node (lf 1161938600137375748) (lf 95668115193886) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 31339370061861) (lf 1130512370469748792) (lf 31339370061861) (lf 31339370061861)) (node (lf 183625824583694) (lf 129755660517446) (lf 183625824583694) (lf 183625824583694)) (lf 16577880243)) (node (node (lf 86321394720907) (lf 8855256905078282829868) (lf 86321394720907) (lf 86321394720907)) (node (lf 35737416605737) (lf 1153011673955860492) (lf 35737416605737) (lf 35737416605737)) (node (lf 53332287348821) (lf 114360349753382) (lf 53332287348821) (lf 53332287348821)) (lf 3359007)) (node (node (lf 117108525703317) (lf 1835104) (lf 117108525703317) (lf 117108525703317)) (node (lf 9076626847213796245654) (lf 140751448162318) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101321375) (lf 140753461166128) (lf 15101321375) (lf 15101321375)) (lf 3219847)) (node (node (lf 1269907) (lf 1130534358420930582) (lf 1269907) (lf 1269907)) (node (lf 4094074925) (lf 7969876227838769135638) (lf 4094074925) (lf 4094074925)) (node (lf 9076870068535266164902) (lf 8781623065464292442182) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 92369177608216))) (node (node (node (lf 1351813) (lf 131951999451166) (lf 1351813) (lf 1351813)) (node (lf 11611234443) (lf 114362498113606) (lf 11611234443) (lf 11611234443)) (node (lf 48933972254741) (lf 135254426697816) (lf 48933972254741) (lf 48933972254741)) (lf 135805189939383)) (node (node (lf 2080514063) (lf 7896026214343152943150) (lf 2080514063) (lf 2080514063)) (node (lf 16308936883) (lf 936857583540027404) (lf 16308936883) (lf 16308936883)) (node (lf 6510288921) (lf 1062963872409681958) (lf 6510288921) (lf 6510288921)) (lf 3211569)) (node (node (lf 47830836387863) (lf 1130522263121756172) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362543157) (lf 127553281785876) (lf 4362543157) (lf 4362543157)) (node (lf 1013431976714764496) (lf 1107999869891428408) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 6346391609265000529936)) (node (node (lf 86441664369572064459407374) (lf 16846094424) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575599) (lf 108862657576996) (lf 12953575599) (lf 12953575599)) (node (lf 15906726091) (lf 1071975472529522776) (lf 15906726091) (lf 15906726091)) (lf 131951596797976))) (node (node (node (lf 10134610055) (lf 95668786282536) (lf 10134610055) (lf 10134610055)) (node (lf 130303739076749) (lf 138004682899566) (lf 130303739076749) (lf 130303739076749)) (node (lf 9002984002601856041108) (lf 7305658340891777351716) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1693418338862694456)) (node (node (lf 1187857) (lf 105565196386356) (lf 1187857) (lf 1187857)) (node (lf 99517816152213) (lf 91268994875406) (lf 99517816152213) (lf 99517816152213)) (node (lf 1810643) (lf 1062950674377408560) (lf 1810643) (lf 1810643)) (lf 3375437)) (node (node (lf 100615985488007) (lf 891797947900542990) (lf 100615985488007) (lf 100615985488007)) (node (lf 101716973658265) (lf 8560262109091584475156) (lf 101716973658265) (lf 101716973658265)) (node (lf 7852564517) (lf 7969885260326791331908) (lf 7852564517) (lf 7852564517)) (lf 94567664025616)) (node (node (lf 99517145063557) (lf 1130512369127571492) (lf 99517145063557) (lf 99517145063557)) (node (lf 1153027620231151800) (lf 17181229094) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1957999) (lf 9076843038133824847960) (lf 1957999) (lf 1957999)) (lf 95667980976156))) (node (node (node (lf 92369178378372) (lf 117659019165736) (lf 92369178378372) (lf 92369178378372)) (node (lf 855780147877691534) (lf 91268860657676) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 122610110881943) (lf 7969885242734605287460) (lf 122610110881943) (lf 122610110881943)) (lf 3547567)) (node (node (lf 14161207443) (lf 116561118134336) (lf 14161207443) (lf 14161207443)) (node (lf 93694038668630720082395158) (lf 114358739140622) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 794717) (lf 127557308317744) (lf 794717) (lf 794717)) (lf 3408225)) (node (node (lf 10330573028832560988180) (lf 1130511268542185492) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1548443) (lf 6789140491931134230550) (lf 1548443) (lf 1548443)) (node (lf 7047274567) (lf 9076843027138708570180) (lf 7047274567) (lf 7047274567)) (lf 116557896908816)) (node (node (lf 96218610196615) (lf 1044926383417786406) (lf 96218610196615) (lf 96218610196615)) (node (lf 14362927238) (lf 129754720993336) (lf 14362927238) (lf 14362927238)) (node (lf 141303419363565) (lf 1153056760912593012) (lf 141303419363565) (lf 141303419363565)) (lf 6715371534432717832222)))) (node (node (node (node (lf 1138823) (lf 8855256897381701435422) (lf 1138823) (lf 1138823)) (node (lf 10920940896786848227366) (lf 1130533261190987832) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 16107839632) (lf 17181491270) (lf 16107839632) (lf 16107839632)) (lf 7852433461)) (node (node (lf 95117487743109) (lf 105564659515436) (lf 95117487743109) (lf 95117487743109)) (node (lf 62126769446957) (lf 891789696731316236) (lf 62126769446957) (lf 62126769446957)) (node (lf 6510288983) (lf 7305739406784581795878) (lf 6510288983) (lf 6510288983)) (lf 3522847)) (node (node (lf 99516339626117) (lf 10403020812) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953558581) (lf 1153049057485979662) (lf 35737953558581) (lf 35737953558581)) (node (lf 1585320401457348696) (lf 8707746009480191049784) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 5829855753602429288464)) (node (node (lf 10478164998020038606868) (lf 11141341222) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953559213) (lf 8560181045397803286550) (lf 12953559213) (lf 12953559213)) (node (lf 7584161833) (lf 8707908146763358076998) (lf 7584161833) (lf 7584161833)) (lf 6715425574329711493144))) (node (node (node (lf 13221601413) (lf 6641602578033813061672) (lf 13221601413) (lf 13221601413)) (node (lf 1053937981860438154) (lf 1130531063107223622) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 119311307530437) (lf 134155988795496) (lf 119311307530437) (lf 119311307530437)) (lf 1112522164304265398)) (node (node (lf 96216999387275) (lf 105564793733166) (lf 96216999387275) (lf 96216999387275)) (node (lf 1089971177462849682) (lf 9002902897670079692812) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 123709622509721) (lf 8560262118987189125158) (lf 123709622509721) (lf 123709622509721)) (lf 3522869)) (node (node (lf 87421443301523) (lf 1098963530625744908) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737953443865) (lf 17181081620) (lf 35737953443865) (lf 35737953443865)) (node (lf 1153045214430691536) (lf 9002983986652628320312) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 86871082516496)) (node (node (lf 999903581552459926) (lf 15973179502) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819226783) (lf 134151425392676) (lf 12819226783) (lf 12819226783)) (node (lf 9224444023324234301610) (lf 1062977069367787624) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 86871887822876))) (node (node (node (lf 13355901063) (lf 98967321215016) (lf 13355901063) (lf 13355901063)) (node (lf 1062952877763674252) (lf 1130533263338471512) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 65426915254343) (lf 828752495148138532) (lf 65426915254343) (lf 65426915254343)) (lf 2056427)) (node (node (lf 149536802742286) (lf 117659824472116) (lf 149536802742286) (lf 149536802742286)) (node (lf 134702591025317) (lf 108861181181966) (lf 134702591025317) (lf 134702591025317)) (node (lf 1827027) (lf 114362363183152) (lf 1827027) (lf 1827027)) (lf 3359055)) (node (node (lf 6715326495144419672198) (lf 972862741193359374) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 833265998702641304) (lf 90170020102166) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 15638241477) (lf 972891881875374148) (lf 15638241477) (lf 15638241477)) (lf 8855220860888101011472)) (node (node (lf 810742502202318980) (lf 1130533259848810532) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 140750441906360) (lf 1703984) (lf 140750441906360) (lf 140750441906360)) (node (lf 132507192058031) (lf 1153051261475323992) (lf 132507192058031) (lf 132507192058031)) (lf 98966515908636))) (node (node (node (lf 1006739467) (lf 1376296) (lf 1006739467) (lf 1006739467)) (node (lf 1071961176664227982) (lf 13959790604) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804116164807) (lf 1153030367264423972) (lf 135804116164807) (lf 135804116164807)) (lf 3457297)) (node (node (lf 46731190542357) (lf 117660629778496) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015777091751) (lf 7305793436785970806798) (lf 105015777091751) (lf 105015777091751)) (node (lf 761885) (lf 135253889826864) (lf 761885) (lf 761885)) (lf 3514795)) (node (node (lf 12416393367) (lf 16845553686) (lf 12416393367) (lf 12416393367)) (node (lf 1564827) (lf 9076536757075279380502) (lf 1564827) (lf 1564827)) (node (lf 7986798631) (lf 1153051260133146692) (lf 7986798631) (lf 7986798631)) (lf 131951059927056)) (node (node (lf 819750800968704134) (lf 138001057775664) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 5973270597) (lf 108864805060676) (lf 5973270597) (lf 5973270597)) (lf 141303419363537) (lf 8855193846986918133790)))) (node (node (node (node (lf 1409392645) (lf 7896071241543333707806) (lf 1409392645) (lf 1409392645)) (node (lf 128105521160359) (lf 1130512371275055172) (lf 128105521160359) (lf 128105521160359)) (node (lf 14430150867) (lf 15973613678) (lf 14430150867) (lf 14430150867)) (lf 134706416615604)) (node (node (lf 702640716170477700) (lf 117659287601196) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 62125695639569) (lf 1098955282677366796) (lf 62125695639569) (lf 62125695639569)) (node (lf 5973401625) (lf 1153022670817132582) (lf 5973401625) (lf 5973401625)) (lf 3162407)) (node (node (lf 6641530511650192507012) (lf 137998104920076) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737953558569) (lf 90169885884436) (lf 35737953558569) (lf 35737953558569)) (node (lf 193520556802136) (lf 7969885253729721565240) (lf 193520556802136) (lf 193520556802136)) (lf 7084234350616960499728)) (node (node (lf 990895282651873428) (lf 12349300792) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12684992669) (lf 8560262110191096102934) (lf 12684992669) (lf 12684992669)) (node (lf 131957033582820) (lf 8781713137456840015942) (lf 131957033582820) (lf 131957033582820)) (lf 100065759117336))) (node (node (node (lf 1105927) (lf 8264916056523206393896) (lf 1105927) (lf 1105927)) (node (lf 59926672416781) (lf 1130537660177088582) (lf 59926672416781) (lf 59926672416781)) (node (lf 121510599237781) (lf 17181802604) (lf 121510599237781) (lf 121510599237781)) (lf 7986913337)) (node (node (lf 96217938911371) (lf 123156980039726) (lf 96217938911371) (lf 96217938911371)) (node (lf 64325255864341) (lf 1062963870664851468) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311374647448) (lf 1153040263003439142) (lf 119311374647448) (lf 119311374647448)) (lf 3506491)) (node (node (lf 100615985504407) (lf 698140415144149006) (lf 100615985504407) (lf 100615985504407)) (node (lf 106115288719541) (lf 936856484565254164) (lf 106115288719541) (lf 106115288719541)) (node (lf 1925351) (lf 9003056044246666379320) (lf 1925351) (lf 1925351)) (lf 7084306408210998558736)) (node (node (lf 29140078370853) (lf 2097307) (lf 29140078370853) (lf 29140078370853)) (node (lf 11806208975238779568176) (lf 101166210285606) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 132507057873069) (lf 140753059315816) (lf 132507057873069) (lf 132507057873069)) (lf 8855193845887406506012))) (node (node (node (lf 11342651527) (lf 100066832859176) (lf 11342651527) (lf 11342651527)) (node (lf 61026184060967) (lf 1130537662861443182) (lf 61026184060967) (lf 61026184060967)) (node (lf 65426781003799) (lf 1062939679261065252) (lf 65426781003799) (lf 65426781003799)) (lf 17248813248)) (node (node (lf 14026940557) (lf 8855301946572114755638) (lf 14026940557) (lf 14026940557)) (node (lf 9002857885867424759956) (lf 129751902421006) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728715) (lf 1071964470836232240) (lf 1728715) (lf 1728715)) (lf 3539285)) (node (node (lf 7896026205551489900678) (lf 1071934784895041550) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 499763) (lf 108861718052886) (lf 499763) (lf 499763)) (node (lf 15906676901) (lf 1098992671441977412) (lf 15906676901) (lf 15906676901)) (lf 98965710602256)) (node (node (lf 1026919682631049348) (lf 91269867372582) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 14228693124) (lf 15972810800) (lf 14228693124) (lf 14228693124)) (node (lf 131957436235950) (lf 1153056759033544792) (lf 131957436235950) (lf 131957436235950)) (lf 105563585773596))) (node (node (node (lf 11476787339) (lf 7895990184446622285868) (lf 11476787339) (lf 11476787339)) (node (lf 26941189365777) (lf 134149814779916) (lf 26941189365777) (lf 26941189365777)) (node (lf 135804116066455) (lf 1153040262869221412) (lf 135804116066455) (lf 135804116066455)) (lf 3375385)) (node (node (lf 86321931657363) (lf 117661971955796) (lf 86321931657363) (lf 86321931657363)) (node (lf 135802102669463) (lf 1153029266276384782) (lf 135802102669463) (lf 135802102669463)) (node (lf 1826911) (lf 1071975465952673840) (lf 1826911) (lf 1826911)) (lf 3285391)) (node (node (lf 14563877013) (lf 891797948437413910) (lf 14563877013) (lf 14563877013)) (node (lf 2056371) (lf 114359276011542) (lf 2056371) (lf 2056371)) (node (lf 15638257863) (lf 1044949476047650886) (lf 15638257863) (lf 15638257863)) (lf 85772107743256)) (node (node (lf 1035927981531652230) (lf 16846028848) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15772246155) (lf 129755526299716) (lf 15772246155) (lf 15772246155)) (lf 141303419314385) (lf 7084324430306089467934)))) (node (node (node (node (lf 4630683653) (lf 116558836432926) (lf 4630683653) (lf 4630683653)) (node (lf 15637881001) (lf 1044942876092203076) (lf 15637881001) (lf 15637881001)) (node (lf 14430134419) (lf 127557845188696) (lf 14430134419) (lf 14430134419)) (lf 134705476960436)) (node (node (lf 774704907479523460) (lf 131952938975276) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1466419) (lf 7305793435686459179020) (lf 1466419) (lf 1466419)) (node (lf 729173) (lf 8560181054193896308774) (lf 729173) (lf 729173)) (lf 3309863)) (node (node (lf 7822230220957683957892) (lf 1130512367516958732) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3825655849) (lf 107762072190996) (lf 3825655849) (lf 3825655849)) (node (lf 123709890961617) (lf 1153030368606601272) (lf 123709890961617) (lf 123709890961617)) (lf 6641530507245635469328)) (node (node (lf 10551816850382935736334) (lf 13288824902) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362592287) (lf 9076897045045469675542) (lf 4362592287) (lf 4362592287)) (node (lf 131957033582760) (lf 9076897071433748742214) (lf 131957033582760) (lf 131957033582760)) (lf 8265096191712208519192))) (node (node (node (lf 1171591) (lf 6715398561528040243240) (lf 1171591) (lf 1171591)) (node (lf 90673421238059478307602444) (lf 138003206504536) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 134704470204565) (lf 17181868148) (lf 134704470204565) (lf 134704470204565)) (lf 7852597337)) (node (node (lf 783705509597364358) (lf 7084369478396991160372) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93091568007182266614972436) (lf 1153049057351761932) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 761939) (lf 1153052357631524902) (lf 761939) (lf 761939)) (lf 3473729)) (node (node (lf 118209782161559) (lf 85221681004558) (lf 118209782161559) (lf 118209782161559)) (node (lf 106115288719513) (lf 972891878654148628) (lf 106115288719513) (lf 106115288719513)) (node (lf 1876069) (lf 9076897063737167347768) (lf 1876069) (lf 1876069)) (lf 6420241635954756255760)) (node (node (lf 10773348927599370608644) (lf 90170355744804) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1441187618913452080) (lf 127554489745446) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1080994218402152620) (lf 140753998839926) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 7084324429206577840156))) (node (node (node (lf 11342651537) (lf 105564391079976) (lf 11342651537) (lf 11342651537)) (node (lf 131403384971431) (lf 9002650696090946486284) (lf 131403384971431) (lf 131403384971431)) (node (lf 103367511432038939215052822) (lf 8560118002699601379364) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3260675)) (node (node (lf 10134659219) (lf 117659958689846) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 17181032462) (lf 1499191) (lf 1499191)) (node (lf 1663131) (lf 1044943972181000240) (lf 1663131) (lf 1663131)) (lf 3473755)) (node (node (lf 48929945346069) (lf 140747018821646) (lf 48929945346069) (lf 48929945346069)) (node (lf 94905178124558540946620442) (lf 129752439291926) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 9003074085041038983332) (lf 9076770969544670511172) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 100065222246416)) (node (node (lf 10847144912193109426215) (lf 1130511269750145062) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 712775) (lf 108863999754296) (lf 712775) (lf 712775)) (node (lf 62129856946225) (lf 1153055660595642472) (lf 62129856946225) (lf 62129856946225)) (lf 131951865233436))) (node (node (node (lf 24740957921293) (lf 7822230229749414133804) (lf 24740957921293) (lf 24740957921293)) (node (lf 62125695688745) (lf 7231862344203410636812) (lf 62125695688745) (lf 62125695688745)) (node (lf 9076770979996205891734) (lf 1153051257985663012) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3391773)) (node (node (lf 117108525670547) (lf 131955757547606) (lf 117108525670547) (lf 117108525670547)) (node (lf 135801968320663) (lf 1153030365788028942) (lf 135801968320663) (lf 135801968320663)) (node (lf 778327) (lf 1099005860212703280) (lf 778327) (lf 778327)) (lf 3449251)) (node (node (lf 237595) (lf 1044920335768289302) (lf 237595) (lf 237595)) (node (lf 1548349) (lf 8560117995003019984918) (lf 1548349) (lf 1548349)) (node (lf 16040911015) (lf 1107999870830952518) (lf 16040911015) (lf 16040911015)) (lf 6346436649659320827928)) (node (node (lf 57727112241189) (lf 138004547862576) (lf 57727112241189) (lf 57727112241189)) (node (lf 182525104783372) (lf 17181474884) (lf 182525104783372) (lf 182525104783372)) (lf 1153054011597586640) (lf 7084333437505344225310))))) (node (node (node (node (node (lf 1106053) (lf 98966650126366) (lf 1106053) (lf 1106053)) (node (lf 57727649128485) (lf 138002669436984) (lf 57727649128485) (lf 57727649128485)) (node (lf 132506252353681) (lf 130855172161606) (lf 132506252353681) (lf 132506252353681)) (lf 16309182643)) (node (node (lf 95117487743115) (lf 100067101294636) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941055115281) (lf 9002758782482003574796) (lf 26941055115281) (lf 26941055115281)) (node (lf 5973401685) (lf 972868784883105830) (lf 5973401685) (lf 5973401685)) (lf 3408159)) (node (node (lf 99516071190661) (lf 1966192) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653869361651826838) (lf 8560262105793049591822) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14967038111) (lf 7305793459875714990136) (lf 14967038111) (lf 14967038111)) (lf 3416479)) (node (node (lf 1269899) (lf 1130537656955863062) (lf 1269899) (lf 1269899)) (node (lf 4094074909) (lf 9076680872263355498518) (lf 4094074909) (lf 4094074909)) (node (lf 1908841) (lf 9002983994349209714758) (lf 1908841) (lf 1908841)) (lf 94568200896536))) (node (node (node (lf 1613957) (lf 131951999451166) (lf 1613957) (lf 1613957)) (node (lf 15772000427) (lf 138002669551686) (lf 15772000427) (lf 15772000427)) (node (lf 64327403610133) (lf 17181638744) (lf 64327403610133) (lf 64327403610133)) (lf 135805928259798)) (node (node (lf 3154255887) (lf 100067235512366) (lf 3154255887) (lf 3154255887)) (node (lf 12282388627) (lf 7969885229540465754124) (lf 12282388627) (lf 12282388627)) (node (lf 729113) (lf 1071971071664439334) (lf 729113) (lf 729113)) (lf 3244337)) (node (node (lf 47832447000599) (lf 1044920335097200652) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339638497305) (lf 129752305074196) (lf 31339638497305) (lf 31339638497305)) (node (lf 1153045214564942040) (lf 140751448506424) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 6420178585559972954128)) (node (node (lf 105014031999119) (lf 15570526312) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953575583) (lf 13959987236) (lf 12953575583) (lf 12953575583)) (node (lf 15906726059) (lf 1098997070293794904) (lf 15906726059) (lf 15906726059)) (lf 1245208))) (node (node (node (lf 11208351879) (lf 6715425583125804515368) (lf 11208351879) (lf 11208351879)) (node (lf 846771849111306380) (lf 138005085552756) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 9003002017000365523092) (lf 7969741127546529169444) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1693418338057388088)) (node (node (lf 26939175854093) (lf 105565196386356) (lf 26939175854093) (lf 26939175854093)) (node (lf 103916265447589) (lf 9529851918) (lf 103916265447589) (lf 103916265447589)) (node (lf 1810635) (lf 1107986671322202160) (lf 1810635) (lf 1810635)) (lf 3391821)) (node (node (lf 118208171532423) (lf 1130512367651176462) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288604825) (lf 9002983966861419020308) (lf 106115288604825) (lf 106115288604825)) (node (lf 6778560549) (lf 8707755023276515573828) (lf 6778560549) (lf 6778560549)) (lf 6715398548333900709904)) (node (node (lf 99517413499013) (lf 1130522264732368932) (lf 99517413499013) (lf 99517413499013)) (node (lf 1153027620231151800) (lf 12348489776) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7584210991) (lf 1153049062452035672) (lf 7584210991) (lf 7584210991)) (lf 95667980976156))) (node (node (node (lf 92369178460294) (lf 123156577386536) (lf 92369178460294) (lf 92369178460294)) (node (lf 1071961176664260774) (lf 9395634188) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804250415303) (lf 8560181053094384680996) (lf 135804250415303) (lf 135804250415303)) (lf 3375377)) (node (node (lf 7748434236364146507923) (lf 116561118134336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 972855590743572494) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321693) (lf 129756331606064) (lf 6510321693) (lf 6510321693)) (lf 3440993)) (node (node (lf 1261056277933662230) (lf 1130512368053829652) (lf 1261056277933662230) (lf 1261056277933662230)) (node (lf 2056381) (lf 7305649325995941199894) (lf 2056381) (lf 2056381)) (node (lf 7047274535) (lf 1153049061109858372) (lf 7047274535) (lf 7047274535)) (lf 116557896908816)) (node (node (lf 127005338443943) (lf 1130531060959739942) (lf 127005338443943) (lf 127005338443943)) (node (lf 15436669062) (lf 134152767569976) (lf 15436669062) (lf 15436669062)) (lf 132507192107217) (lf 7084306415907579953182)))) (node (node (node (node (lf 1204359) (lf 100066161770526) (lf 1204359) (lf 1204359)) (node (lf 101716168335525) (lf 1098979472403497016) (lf 101716168335525) (lf 101716168335525)) (node (lf 131956429430928) (lf 14497218648) (lf 131956429430928) (lf 131956429430928)) (lf 134706483601589)) (node (node (lf 95118293082253) (lf 105564659515436) (lf 95118293082253) (lf 95118293082253)) (node (lf 62125695672337) (lf 114358604922892) (lf 62125695672337) (lf 62125695672337)) (node (lf 53332287348761) (lf 936849888703348774) (lf 53332287348761) (lf 53332287348761)) (lf 3178789)) (node (node (lf 117108525670533) (lf 16845471756) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339772813353) (lf 1153051256509267982) (lf 31339772813353) (lf 31339772813353)) (node (lf 1585320401457348696) (lf 9076680890955053170744) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 6420151563962208682000)) (node (node (lf 10478164998020038606860) (lf 16845684774) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953559197) (lf 9002902903167637831702) (lf 12953559197) (lf 12953559197)) (node (lf 860201) (lf 8781695123058330501190) (lf 860201) (lf 860201)) (lf 7084360455804573614104))) (node (node (node (lf 11074183301) (lf 6715389554328785485864) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 1130533262130511942) (lf 1417261) (lf 1417261)) (node (lf 119311307530389) (lf 135255500439656) (lf 119311307530389) (lf 119311307530389)) (lf 135805122822326)) (node (node (lf 87420906365063) (lf 8855392014166615818286) (lf 87420906365063) (lf 87420906365063)) (node (lf 1482805) (lf 1153030365653811212) (lf 1482805) (lf 1482805)) (node (lf 123709622493337) (lf 8707836071577133973542) (lf 123709622493337) (lf 123709622493337)) (lf 3359031)) (node (node (lf 100615582834835) (lf 1130537656284774412) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362543145) (lf 828743699055116308) (lf 4362543145) (lf 4362543145)) (node (lf 1892581) (lf 9076770962947600744504) (lf 1892581) (lf 1892581)) (lf 6346436645261274316816)) (node (node (lf 999903581552459918) (lf 16846274670) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 864796144030826654) (lf 135250937036836) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1941613) (lf 1071984268622545000) (lf 1941613) (lf 1941613)) (lf 86871887822876))) (node (node (node (lf 13356032135) (lf 7084369471799921393704) (lf 13356032135) (lf 13356032135)) (node (lf 1062952877763625100) (lf 1130534362850115672) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 48934106488855) (lf 891802890870849572) (lf 48934106488855) (lf 48934106488855)) (lf 141303419248833)) (node (node (lf 149536802742284) (lf 123157382692916) (lf 149536802742284) (lf 149536802742284)) (node (lf 134702322458773) (lf 13959806990) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827019) (lf 972885277557686320) (lf 1827019) (lf 1827019)) (lf 3457359)) (node (node (lf 7895918115861830975622) (lf 1130522263255973902) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 864792845495894168) (lf 91269531746326) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 15638241445) (lf 1044949475913433156) (lf 15638241445) (lf 15638241445)) (lf 95667175669776)) (node (node (lf 1026919682631073957) (lf 1130534359360454692) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1613893) (lf 14496235568) (lf 1613893) (lf 1613893)) (node (lf 131957436268774) (lf 1153052360986968152) (lf 131957436268774) (lf 131957436268774)) (lf 100066027552796))) (node (node (node (lf 9597722763) (lf 6641611587432091074604) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 118756651761676) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 118211661586583) (lf 8560262117887677497380) (lf 118211661586583) (lf 118211661586583)) (lf 3522833)) (node (node (lf 46732801155093) (lf 123158187999296) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802505339063) (lf 936856484162600974) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101305045) (lf 17181573168) (lf 15101305045) (lf 15101305045)) (lf 3539297)) (node (node (lf 14563877015) (lf 747682760361295894) (lf 14563877015) (lf 14563877015)) (node (lf 2056383) (lf 6789149499130388987926) (lf 2056383) (lf 2056383)) (node (lf 6912794663) (lf 1153052359644790852) (lf 6912794663) (lf 6912794663)) (lf 1179664)) (node (node (lf 1035927981531660455) (lf 138001863180336) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 7047012421) (lf 13960249412) (lf 7047012421) (lf 7047012421)) (lf 141303419347177) (lf 92369580261406)))) (node (node (node (node (lf 2483134469) (lf 105563719991326) (lf 2483134469) (lf 2483134469)) (node (lf 15637749927) (lf 114362363895876) (lf 15637749927) (lf 15637749927)) (node (lf 16309199059) (lf 16376266868) (lf 16309199059) (lf 16309199059)) (lf 134706416484532)) (node (node (lf 774698310208405636) (lf 117659287601196) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 62126769446929) (lf 140746883989516) (lf 62126769446929) (lf 62126769446929)) (node (lf 6510288981) (lf 936856485773213734) (lf 6510288981) (lf 6510288981)) (lf 3211559)) (node (node (lf 7822122132367603810436) (lf 882790748511567884) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737953558553) (lf 91269397528596) (lf 35737953558553) (lf 35737953558553)) (node (lf 123710025179345) (lf 8560181064089500958776) (lf 123710025179345) (lf 123710025179345)) (lf 7822104113566684741648)) (node (node (lf 990895282651873420) (lf 16845832248) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564735) (lf 9002983967960930648086) (lf 1564735) (lf 1564735)) (node (lf 1080992019110461608) (lf 9003074066341757288518) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 7822284261949826400280))) (node (node (node (lf 2617368583) (lf 8855211866882985787432) (lf 2617368583) (lf 2617368583)) (node (lf 59926403915789) (lf 1107994370387132486) (lf 59926403915789) (lf 59926403915789)) (node (lf 134704738771141) (lf 135255903092846) (lf 134704738771141) (lf 134704738771141)) (lf 7986815065)) (node (node (lf 96217938911367) (lf 131953073193006) (lf 96217938911367) (lf 96217938911367)) (node (lf 64324987297813) (lf 8560262104693537964044) (lf 64324987297813) (lf 64324987297813)) (node (lf 123159866687640) (lf 9003056034351061729318) (lf 123159866687640) (lf 123159866687640)) (lf 3375425)) (node (node (lf 118208171548823) (lf 10403037198) (lf 118208171548823) (lf 118208171548823)) (node (lf 101717107974313) (lf 936857584076898324) (lf 101717107974313) (lf 101717107974313)) (node (lf 1990887) (lf 9076843020541638803512) (lf 1990887) (lf 1990887)) (lf 7822176171160722800656)) (node (node (lf 10773348927599370633253) (lf 2097275) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 1441187619047702584) (lf 108862791794726) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 132507057823917) (lf 1071986467645800556) (lf 132507057823917) (lf 132507057823917)) (lf 92369446043676))) (node (node (node (lf 10268844165) (lf 7896071247040891846696) (lf 10268844165) (lf 10268844165)) (node (lf 61026184060943) (lf 1108019656671526939) (lf 61026184060943) (lf 61026184060943)) (node (lf 65426780905495) (lf 1098968476816900132) (lf 65426780905495) (lf 65426780905495)) (lf 141303352131776)) (node (node (lf 114358941237388) (lf 105565330604086) (lf 114358941237388) (lf 114358941237388)) (node (lf 9002839869819446395028) (lf 130851414065166) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056403) (lf 140750642249776) (lf 2056403) (lf 2056403)) (lf 3424599)) (node (node (lf 7896026205551422750854) (lf 1130534357884059662) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 499755) (lf 13959872534) (lf 499755) (lf 499755)) (node (lf 16443547845) (lf 1107999870696734788) (lf 16443547845) (lf 16443547845)) (lf 98965710602256)) (node (node (lf 1368103) (lf 137999849750566) (lf 1368103) (lf 1368103)) (node (lf 15302434948) (lf 16509747248) (lf 15302434948) (lf 15302434948)) (node (lf 131407344877742) (lf 1153051262549065832) (lf 131407344877742) (lf 131407344877742)) (lf 116558702215196))) (node (node (node (lf 13624270987) (lf 8855220876281263800364) (lf 13624270987) (lf 13624270987)) (node (lf 62125695688749) (lf 135249326424076) (lf 62125695688749) (lf 62125695688749)) (node (lf 9076798002144061571270) (lf 8707908128071660404772) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3408153)) (node (node (lf 99516071190675) (lf 123159530176596) (lf 99516071190675) (lf 99516071190675)) (node (lf 100617327796375) (lf 936857583674245134) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510338135) (lf 1108004263508508720) (lf 6510338135) (lf 6510338135)) (lf 3482023)) (node (node (lf 119309428007061) (lf 1130512368188047382) (lf 119309428007061) (lf 119309428007061)) (node (lf 1400987) (lf 972859988790083606) (lf 1400987) (lf 1400987)) (node (lf 15638257831) (lf 1062963874557165638) (lf 15638257831) (lf 15638257831)) (lf 85772107743256)) (node (node (lf 1384489) (lf 138003205521456) (lf 1384489) (lf 1384489)) (node (lf 15705137290) (lf 130855037943876) (lf 15705137290) (lf 15705137290)) (lf 1153054011731837160) (lf 94568603549726)))) (node (node (node (node (lf 4630814725) (lf 116558836432926) (lf 4630814725) (lf 4630814725)) (node (lf 1044936279962468516) (lf 1130534361507938372) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1089988771796639890) (lf 129756868477016) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 2023543)) (node (node (lf 1171471) (lf 1409068) (lf 1171471) (lf 1171471)) (node (lf 3691421747) (lf 936856484028383244) (lf 3691421747) (lf 3691421747)) (node (lf 5973385241) (lf 1153030367398641702) (lf 5973385241) (lf 5973385241)) (lf 3457321)) (node (node (lf 7822230220957885309060) (lf 114359612309516) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3825655833) (lf 108861583835156) (lf 3825655833) (lf 3825655833)) (node (lf 141302345474265) (lf 1044949475108126776) (lf 141302345474265) (lf 141302345474265)) (lf 7822122127965194256400)) (node (node (lf 10551960965571011592206) (lf 16845946950) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4228309023) (lf 91270471270436) (lf 4228309023) (lf 4228309023)) (node (lf 131957033566376) (lf 1153055658313941062) (lf 131957033566376) (lf 131957033566376)) (lf 116558433779736))) (node (node (node (lf 1237127) (lf 7084333443002902364200) (lf 1237127) (lf 1237127)) (node (lf 130303739125925) (lf 138004280246376) (lf 130303739125925) (lf 130303739125925)) (node (lf 9003002018649834406084) (lf 17181884534) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 7852597305)) (node (node (lf 783713206245908618) (lf 100067638165556) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 93091568025198314593222676) (lf 81373390077966) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 778323) (lf 114361557778480) (lf 778323) (lf 778323)) (lf 3506497)) (node (node (lf 100615985488019) (lf 137998239137806) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107875993) (lf 1044949472692207636) (lf 101717107875993) (lf 101717107875993)) (node (lf 7047258181) (lf 1153055657374416952) (lf 7047258181) (lf 7047258181)) (lf 7084324422609508073488)) (node (node (lf 99517413531813) (lf 137999715532836) (lf 99517413531813) (lf 99517413531813)) (node (lf 141300197744825) (lf 129753513033766) (lf 141300197744825) (lf 141300197744825)) (node (lf 131957302050988) (lf 8707908156658962727000) (lf 131957302050988) (lf 131957302050988)) (lf 94568469331996))) (node (node (node (lf 756688309946728580) (lf 8855392010868080934952) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 131403384971407) (lf 1152999579327774732) (lf 131403384971407) (lf 131403384971407)) (node (lf 119311441748167) (lf 8707691955289546227748) (lf 119311441748167) (lf 119311441748167)) (lf 3293443)) (node (node (lf 12013707411) (lf 131953610063926) (lf 12013707411) (lf 12013707411)) (node (lf 31339772698647) (lf 936839991487938574) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956932425629850) (lf 1062958370958917680) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3490139)) (node (node (lf 48932092846103) (lf 16845537300) (lf 48932092846103) (lf 48932092846103)) (node (lf 1564861) (lf 135249997512726) (lf 1564861) (lf 1564861)) (node (lf 1892455) (lf 1153040265016705092) (lf 1892455) (lf 1892455)) (lf 8855301925681393827856)) (node (node (lf 10847144907794660253702) (lf 1130512369261789222) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 843847) (lf 13960151096) (lf 843847) (lf 843847)) (node (lf 62129856913457) (lf 1153056760107286632) (lf 62129856913457) (lf 62129856913457)) (lf 1277980))) (node (node (node (lf 1946296333) (lf 98967589650476) (lf 1946296333) (lf 1946296333)) (node (lf 35737416622097) (lf 7305649320498383061004) (lf 35737416622097) (lf 35737416622097)) (node (lf 9076798002144061472918) (lf 1153052357497307172) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3440925)) (node (node (lf 117110136283283) (lf 1753174) (lf 117110136283283) (lf 117110136283283)) (node (lf 7010591510958326464662) (lf 972891878251495438) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6376054815) (lf 1108013059601662000) (lf 6376054815) (lf 6376054815)) (lf 3506553)) (node (node (lf 253979) (lf 1130531059885998102) (lf 253979) (lf 253979)) (node (lf 4362575925) (lf 9076626829067826954262) (lf 4362575925) (lf 4362575925)) (node (lf 16577781959) (lf 140751448621126) (lf 16577781959) (lf 16577781959)) (lf 6641584554839210524696)) (node (node (lf 31339370061863) (lf 130852286480432) (lf 31339370061863) (lf 31339370061863)) (node (lf 182526178721804) (lf 13960265798) (lf 182526178721804) (lf 182526178721804)) (lf 16577896691) (lf 7822203200455068467230))))) (node (node (node (node (node (lf 1138821) (lf 98966650126366) (lf 1138821) (lf 1138821)) (node (lf 57728185999397) (lf 1130522266074546232) (lf 57728185999397) (lf 57728185999397)) (node (lf 16107962577) (lf 134153707094086) (lf 16107962577) (lf 16107962577)) (lf 9224480056519836713138)) (node (node (lf 95118293049483) (lf 100067101294636) (lf 95118293049483) (lf 95118293049483)) (node (lf 62125695672361) (lf 1153012773467504652) (lf 62125695672361) (lf 62125695672361)) (node (lf 5973401685) (lf 1044926379994775590) (lf 5973401685) (lf 5973401685)) (lf 3440927)) (node (node (lf 117108257235077) (lf 698139315498287116) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653868811560468630) (lf 8707836058382994440206) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843297) (lf 936856486981173304) (lf 1843297) (lf 1843297)) (lf 3383707)) (node (node (lf 1286173) (lf 11007123492) (lf 1286173) (lf 1286173)) (node (lf 4094009373) (lf 936857584211116054) (lf 4094009373) (lf 4094009373)) (node (lf 925801) (lf 9076770970644182138950) (lf 925801) (lf 925801)) (lf 95667712540696))) (node (node (node (lf 10000375941) (lf 1294366) (lf 10000375941) (lf 10000375941)) (node (lf 11745452171) (lf 972886381565771846) (lf 11745452171) (lf 11745452171)) (node (lf 64327135043605) (lf 129757942218856) (lf 64327135043605) (lf 64327135043605)) (lf 135805928259766)) (node (node (lf 3154370575) (lf 7822284274044454305838) (lf 3154370575) (lf 3154370575)) (node (lf 16308953267) (lf 8560181039900245147660) (lf 16308953267) (lf 16308953267)) (node (lf 123709622509781) (lf 1098992669428711462) (lf 123709622509781) (lf 123709622509781)) (lf 3391797)) (node (node (lf 47832447049751) (lf 1062934733606715404) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825639465) (lf 134150351650836) (lf 3825639465) (lf 3825639465)) (node (lf 1153045214564942032) (lf 8560262128882793775160) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 7084261372214724771856)) (node (node (lf 855771350710796430) (lf 16846225512) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819292335) (lf 127554355527716) (lf 12819292335) (lf 12819292335)) (node (lf 16040943819) (lf 1108004269548552280) (lf 16040943819) (lf 16040943819)) (lf 6346391615862070296604))) (node (node (node (lf 13355835527) (lf 7084360464600666636328) (lf 13355835527) (lf 13355835527)) (node (lf 1062952877763674276) (lf 138005219770486) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 9003002018649834291348) (lf 8560036937906308562980) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1693417238545760312)) (node (node (lf 149534722342924) (lf 116560312827956) (lf 149534722342924) (lf 149534722342924)) (node (lf 103916265447573) (lf 101164599672846) (lf 103916265447573) (lf 103916265447573)) (node (lf 2056413) (lf 140749836845104) (lf 2056413) (lf 2056413)) (lf 3457357)) (node (node (lf 118209782210711) (lf 114359612325902) (lf 118209782210711) (lf 118209782210711)) (node (lf 7084382990303170461848) (lf 9003056024455457079316) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 15906709733) (lf 9076689904751377694788) (lf 15906709733) (lf 15906709733)) (lf 7084333429808762830864)) (node (node (lf 125906229502117) (lf 1044925283906158628) (lf 125906229502117) (lf 125906229502117)) (node (lf 140750441922748) (lf 13153894448) (lf 140750441922748) (lf 140750441922748)) (node (lf 13503521126143666995246) (lf 8781713147352444665944) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 7084360458003596869660))) (node (node (node (lf 92369178460292) (lf 131952670539816) (lf 92369178460292) (lf 92369178460292)) (node (lf 1071952929991475342) (lf 107761535320076) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 119311441649815) (lf 8707755005684329529380) (lf 119311441649815) (lf 119311441649815)) (lf 3408145)) (node (node (lf 1220629) (lf 8855401031261475225664) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 140747018207246) (lf 101717107957927) (lf 101717107957927)) (node (lf 761941) (lf 130855843250224) (lf 761941) (lf 761941)) (lf 3473761)) (node (node (lf 1261056277933662228) (lf 138002669142036) (lf 1261056277933662228) (lf 1261056277933662228)) (node (lf 1564851) (lf 7969732112650693017622) (lf 1564851) (lf 1564851)) (node (lf 7986864231) (lf 8781713136357328388164) (lf 7986864231) (lf 7986864231)) (lf 117657408552976)) (node (node (lf 100617059360903) (lf 1071947981182058534) (lf 100617059360903) (lf 100617059360903)) (node (lf 126458200121478) (lf 135252279214136) (lf 126458200121478) (lf 126458200121478)) (lf 141303419363561) (lf 7822176178857304195102)))) (node (node (node (node (lf 1204363) (lf 100066161770526) (lf 1204363) (lf 1204363)) (node (lf 11342766245) (lf 1130537659237564472) (lf 11342766245) (lf 11342766245)) (node (lf 131956429430928) (lf 15570960488) (lf 131956429430928) (lf 131956429430928)) (lf 134705544077493)) (node (node (lf 95118293049477) (lf 116559775957036) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416572945) (lf 972854491231944716) (lf 35737416572945) (lf 35737416572945)) (node (lf 729175) (lf 7969822193439333613606) (lf 729175) (lf 729175)) (lf 3195173)) (node (node (lf 117110136348821) (lf 738675560435449868) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339772813337) (lf 1153052356020912142) (lf 31339772813337) (lf 31339772813337)) (node (lf 193520556818524) (lf 1153029269094957112) (lf 193520556818524) (lf 193520556818524)) (lf 6641512492847125954576)) (node (node (lf 846763051944411276) (lf 1269808) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12685058221) (lf 1044949472826425366) (lf 12685058221) (lf 12685058221)) (node (lf 132506789404841) (lf 9076843028238220197958) (lf 132506789404841) (lf 132506789404841)) (lf 98966247473176))) (node (node (node (lf 13221666949) (lf 7084324435803647606824) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 1071965573368102982) (lf 26941055082509) (lf 26941055082509)) (node (lf 134704470319301) (lf 17181769832) (lf 134704470319301) (lf 134704470319301)) (lf 7986913385)) (node (node (lf 96216999387271) (lf 116559910174766) (lf 96216999387271) (lf 96216999387271)) (node (lf 31339638464533) (lf 972891878117277708) (lf 31339638464533) (lf 31339638464533)) (node (lf 123159866687700) (lf 8781623047872106397734) (lf 123159866687700) (lf 123159866687700)) (lf 3522871)) (node (node (lf 118207768879251) (lf 140747891376140) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362543129) (lf 936849887495389204) (lf 4362543129) (lf 4362543129)) (node (lf 1925349) (lf 1153040264211398712) (lf 1925349) (lf 1925349)) (lf 6420223621556246741008)) (node (node (lf 8191210140077751713934) (lf 16846323828) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1581121) (lf 17181212708) (lf 1581121) (lf 1581121)) (node (lf 7584194605) (lf 1099005866386817128) (lf 7584194605) (lf 7584194605)) (lf 6346436651858344083484))) (node (node (node (lf 10268844167) (lf 8855256902879259574312) (lf 10268844167) (lf 10268844167)) (node (lf 1433647) (lf 1130538760896692312) (lf 1433647) (lf 1433647)) (node (lf 65426915254295) (lf 972867685371478052) (lf 65426915254295) (lf 65426915254295)) (lf 17248944352)) (node (node (lf 9731956877) (lf 131953475846196) (lf 9731956877) (lf 9731956877)) (node (lf 6936804533563976614036) (lf 118756785979406) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2056415) (lf 1044942872669356080) (lf 2056415) (lf 2056415)) (lf 3539279)) (node (node (lf 7896026205551489900690) (lf 1130531059349127182) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 864792845361676440) (lf 101165136543766) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 16443613413) (lf 1062963874422947908) (lf 16443613413) (lf 16443613413)) (lf 95667175669776)) (node (node (lf 1026915284316102788) (lf 1130537657895387172) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 696389) (lf 15570108464) (lf 696389) (lf 696389)) (node (lf 1080995317913796782) (lf 9076897081329353392216) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 100066027552796))) (node (node (node (lf 11476770955) (lf 7084333445201925619756) (lf 11476770955) (lf 11476770955)) (node (lf 26941189365801) (lf 127552744914956) (lf 26941189365801) (lf 26941189365801)) (node (lf 135804116164759) (lf 8707836070477622345764) (lf 135804116164759) (lf 135804116164759)) (lf 3277077)) (node (node (lf 46732801187861) (lf 131954281152576) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107859607) (lf 7969876223440722624526) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101304989) (lf 1044953867785797680) (lf 15101304989) (lf 15101304989)) (lf 3195245)) (node (node (lf 119309428007063) (lf 85222217875478) (lf 119309428007063) (lf 119309428007063)) (node (lf 1466539) (lf 7969741119849947774998) (lf 1466539) (lf 1466539)) (node (lf 16040927463) (lf 1153055658179723332) (lf 16040927463) (lf 16040927463)) (lf 5829873772398985314328)) (node (node (lf 1035923583082487942) (lf 108862053597232) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7047159879) (lf 118760409858116) (lf 7047159879) (lf 7047159879)) (lf 132507057856721) (lf 92369580261406)))) (node (node (node (node (lf 4630618117) (lf 105563719991326) (lf 4630618117) (lf 4630618117)) (node (lf 12416524453) (lf 138002669535300) (lf 12416524453) (lf 12416524453)) (node (lf 14295916691) (lf 16510484598) (lf 14295916691) (lf 14295916691)) (lf 1103514964915290292)) (node (node (lf 774704907479523466) (lf 123156845821996) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 91882494649641645491191848) (lf 936849886958518284) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 6510288981) (lf 936857585284857894) (lf 6510288981) (lf 6510288981)) (lf 3227943)) (node (node (lf 7822230220957885309074) (lf 1130511268005314572) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4362543159) (lf 9932505108) (lf 4362543159) (lf 4362543159)) (node (lf 141302345490649) (lf 8707755016679445807160) (lf 141302345490649) (lf 141302345490649)) (lf 83572547584016)) (node (node (lf 8117414155484147122316) (lf 13154607172) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592311) (lf 9076770944255903072278) (lf 4362592311) (lf 4362592311)) (node (lf 1080992019110461608) (lf 1153051260267364422) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 105563317338136))) (node (node (node (lf 2617434119) (lf 94569274638376) (lf 2617434119) (lf 2617434119)) (node (lf 90673421184014633310388236) (lf 1130538759688732742) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 119311307415701) (lf 17181818990) (lf 119311307415701) (lf 119311307415701)) (lf 7986815033)) (node (node (lf 6420178585566483398790) (lf 131953073193006) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 93089501971846011145191444) (lf 8707836057283482812428) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 123159866671256) (lf 1153049059096592422) (lf 123159866671256) (lf 123159866671256)) (lf 3408193)) (node (node (lf 100615582834823) (lf 16845488142) (lf 100615582834823) (lf 100615582834823)) (node (lf 101717107974297) (lf 7969885233938512265236) (lf 101717107974297) (lf 101717107974297)) (node (lf 1990891) (lf 1153049060304551992) (lf 1990891) (lf 1990891)) (lf 92368640737296)) (node (node (lf 10773348923201055662084) (lf 2097403) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 1441187619047702576) (lf 13960003622) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 131957302051044) (lf 1099008065410072684) (lf 131957302051044) (lf 131957302051044)) (lf 92369446043676))) (node (node (node (lf 11342585989) (lf 8855301938875533361192) (lf 11342585989) (lf 11342585989)) (node (lf 61026049777679) (lf 1108019657007087732) (lf 61026049777679) (lf 61026049777679)) (node (lf 103367511432038939215151126) (lf 7305739405685070168100) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 141303352131776)) (node (node (lf 1204243) (lf 105565330604086) (lf 1204243) (lf 1204243)) (node (lf 9002857884217955877012) (lf 134149948997646) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728667) (lf 114362497417264) (lf 1728667) (lf 1728667)) (lf 3359067)) (node (node (lf 1253401) (lf 1107970730014720014) (lf 1253401) (lf 1253401)) (node (lf 516147) (lf 118757322850326) (lf 516147) (lf 516147)) (node (lf 16443547813) (lf 140751448604740) (lf 16443547813) (lf 16443547813)) (lf 7084369458605781860368)) (node (node (lf 30239724216359) (lf 1130504672680280102) (lf 30239724216359) (lf 30239724216359)) (node (lf 125358554259588) (lf 2097200) (lf 125358554259588) (lf 125358554259588)) (node (lf 1974385) (lf 1153052362060709992) (lf 1974385) (lf 1974385)) (lf 116558702215196))) (node (node (node (lf 7453250302387237781643) (lf 95669054717996) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 35737416622121) (lf 17181016076) (lf 35737416622121) (lf 35737416622121)) (node (lf 8191327264458147414166) (lf 9003056033251550101540) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3424537)) (node (node (lf 117108257235091) (lf 131955623329876) (lf 117108257235091) (lf 117108257235091)) (node (lf 135801968418967) (lf 7969885230639977381902) (lf 135801968418967) (lf 135801968418967)) (node (lf 794719) (lf 140751984590896) (lf 794719) (lf 794719)) (lf 3252619)) (node (node (lf 14564139161) (lf 138002669158422) (lf 14564139161) (lf 14564139161)) (node (lf 2056363) (lf 7305739397988488773654) (lf 2056363) (lf 2056363)) (node (lf 16577847527) (lf 1071971073811923014) (lf 16577847527) (lf 16577847527)) (lf 86871619387416)) (node (node (lf 26940786663461) (lf 127553751547952) (lf 26940786663461) (lf 26940786663461)) (node (lf 7315431437) (lf 134153572876356) (lf 7315431437) (lf 7315431437)) (lf 1085498367919587536) (lf 94568603549726)))) (node (node (node (node (lf 1155205) (lf 8855401012569777553438) (lf 1155205) (lf 1155205)) (node (lf 3154485291) (lf 1130537660042870852) (lf 3154485291) (lf 3154485291)) (node (lf 1744981) (lf 130856380121176) (lf 1744981) (lf 1744981)) (lf 7986667575)) (node (node (lf 25839664226315) (lf 7822230230848925761582) (lf 25839664226315) (lf 25839664226315)) (node (lf 12282405043) (lf 7969876222341210996748) (lf 12282405043) (lf 12282405043)) (node (lf 5973385241) (lf 972891879862108198) (lf 5973385241) (lf 5973385241)) (lf 3457325)) (node (node (lf 1237015) (lf 138002669076492) (lf 1237015) (lf 1237015)) (node (lf 35737953542185) (lf 13959856148) (lf 35737953542185) (lf 35737953542185)) (node (lf 141302345474257) (lf 1062963873617641528) (lf 141302345474257) (lf 141302345474257)) (lf 85771570872336)) (node (node (lf 10551960982613777399830) (lf 1704091) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228243487) (lf 11006246948) (lf 4228243487) (lf 4228243487)) (node (lf 7449976939) (lf 1044953874765250648) (lf 7449976939) (lf 7449976939)) (lf 117657945423896))) (node (node (node (lf 1368199) (lf 7895990182247599030312) (lf 1368199) (lf 1368199)) (node (lf 130303739125901) (lf 138004548681836) (lf 130303739125901) (lf 130303739125901)) (node (lf 8117540287063797563540) (lf 747687701318516772) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 7852466233)) (node (node (lf 783713206245908614) (lf 100067638165556) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 101716973740197) (lf 82472901722126) (lf 101716973740197) (lf 101716973740197)) (node (lf 12765696389844770111514) (lf 972878680487821360) (lf 12765696389844770111514) (lf 12765696389844770111514)) (lf 3522881)) (node (node (lf 118208171532435) (lf 882790748645785614) (lf 118208171532435) (lf 118208171532435)) (node (lf 106115288703145) (lf 1098992668220751892) (lf 106115288703145) (lf 106115288703145)) (node (lf 7047258149) (lf 1153056756886061112) (lf 7047258149) (lf 7047258149)) (lf 8855211853688846254096)) (node (node (lf 95119098552453) (lf 1130504672546062372) (lf 95119098552453) (lf 95119098552453)) (node (lf 141300197728441) (lf 130853024677926) (lf 141300197728441) (lf 141300197728441)) (node (lf 130307833233580) (lf 8781695132953935151192) (lf 130307833233580) (lf 130307833233580)) (lf 94568469331996))) (node (node (node (lf 83572548485252) (lf 116559507521576) (lf 83572548485252) (lf 83572548485252)) (node (lf 131404458746023) (lf 82472767504396) (lf 131404458746023) (lf 131404458746023)) (node (lf 119311441748119) (lf 1153022670682914852) (lf 119311441748119) (lf 119311441748119)) (lf 3449251)) (node (node (lf 14161191059) (lf 1490998) (lf 14161191059) (lf 14161191059)) (node (lf 65424767508519) (lf 7969741115451901263886) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810525) (lf 140750776483888) (lf 1810525) (lf 1810525)) (lf 3318163)) (node (node (lf 48932092846101) (lf 1130493676355878932) (lf 48932092846101) (lf 48932092846101)) (node (lf 1548467) (lf 17181098006) (lf 1548467) (lf 1548467)) (node (lf 7449944167) (lf 8707908145663846449220) (lf 7449944167) (lf 7449944167)) (lf 105562780467216)) (node (node (lf 10847144912192706764806) (lf 138002669289510) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 5839052807) (lf 118759604551736) (lf 5839052807) (lf 5839052807)) (node (lf 62129722695729) (lf 1153052362329145452) (lf 62129722695729) (lf 62129722695729)) (lf 6346436652957855711262))) (node (node (node (lf 3020038157) (lf 98967589650476) (lf 3020038157) (lf 3020038157)) (node (lf 62126769446959) (lf 7969732107153134878732) (lf 62126769446959) (lf 62126769446959)) (node (lf 9076798001593970114710) (lf 1153055656032239652) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3473693)) (node (node (lf 86321931657349) (lf 131956428636256) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653869361651925158) (lf 1044949472289554446) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778271) (lf 140753058463792) (lf 778271) (lf 778271)) (lf 3539321)) (node (node (lf 1286299) (lf 1130533258909286422) (lf 1286299) (lf 1286299)) (node (lf 4362575917) (lf 7305793441184017317910) (lf 4362575917) (lf 4362575917)) (node (lf 16577781927) (lf 8560262136579375169606) (lf 16577781927) (lf 16577781927)) (lf 6715371531134182948888)) (node (node (lf 57727649128487) (lf 138005084799024) (lf 57727649128487) (lf 57727649128487)) (node (lf 7449665551) (lf 118760544075846) (lf 7449665551) (lf 7449665551)) (lf 16443662547) (lf 8855220868584682405918))))) (node (node (node (node (node (lf 1204357) (lf 7084369466302363254814) (lf 1204357) (lf 1204357)) (node (lf 57728186064937) (lf 1130531062167699512) (lf 57728186064937) (lf 57728186064937)) (node (lf 15034097808) (lf 135253218738246) (lf 15034097808) (lf 15034097808)) (lf 2007157)) (node (node (lf 86321394720901) (lf 7822284272944942678060) (lf 86321394720901) (lf 86321394720901)) (node (lf 35737416605713) (lf 828739301008605196) (lf 35737416605713) (lf 35737416605713)) (node (lf 48934106603545) (lf 140748628820006) (lf 48934106603545) (lf 48934106603545)) (lf 3473695)) (node (node (lf 117110136316053) (lf 1130484879725854732) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515577) (lf 8781623034677966864398) (lf 1515577) (lf 1515577)) (node (lf 1585320401457348696) (lf 7969876246530466807864) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 5756068777307456864272)) (node (node (lf 10478164980977407000588) (lf 16845668388) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953559221) (lf 7969885235038023893014) (lf 12953559221) (lf 12953559221)) (node (lf 7584161833) (lf 1153040265150922822) (lf 7584161833) (lf 7584161833)) (lf 95667712540696))) (node (node (node (lf 11074117765) (lf 6420241649148895789096) (lf 11074117765) (lf 11074117765)) (node (lf 15772016811) (lf 1130522267014070342) (lf 15772016811) (lf 15772016811)) (node (lf 102762974726248130400632852) (lf 130857453863016) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 135805928128694)) (node (node (lf 87420906365067) (lf 8855301942174068244526) (lf 87420906365067) (lf 87420906365067)) (node (lf 16308920467) (lf 8707754992490189996044) (lf 16308920467) (lf 16308920467)) (node (lf 119311441764505) (lf 140751448358950) (lf 119311441764505) (lf 119311441764505)) (lf 3424565)) (node (node (lf 84023517546404981246148614) (lf 1130533258238197772) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825639449) (lf 135249863294996) (lf 3825639449) (lf 3825639449)) (node (lf 1153045214564909264) (lf 8707836081472738623544) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 7822131135164449013776)) (node (node (lf 999886538786652302) (lf 15838961772) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819292319) (lf 129753378816036) (lf 12819292319) (lf 12819292319)) (node (lf 15772246187) (lf 140751985573976) (lf 15772246187) (lf 15772246187)) (lf 8855148809891132719132))) (node (node (node (lf 11208417415) (lf 98967321215016) (lf 11208417415) (lf 11208417415)) (node (lf 1062944631225090188) (lf 1130531064315183192) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1761367) (lf 9002758795676143108132) (lf 1761367) (lf 1761367)) (lf 2056435)) (node (node (lf 1225005488064806924) (lf 116560312827956) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 101716973625493) (lf 107761669537806) (lf 101716973625493) (lf 101716973625493)) (node (lf 1810587) (lf 891820483057057840) (lf 1810587) (lf 1810587)) (lf 3539277)) (node (node (lf 118209782145159) (lf 138002669092878) (lf 118209782145159) (lf 118209782145159)) (node (lf 864792845495992472) (lf 1153049057888632852) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 16443580645) (lf 1153030369411907652) (lf 16443580645) (lf 16443580645)) (lf 7822203192758487072784)) (node (node (lf 125906229436549) (lf 1062939682415673380) (lf 125906229436549) (lf 125906229436549)) (node (lf 140750441922744) (lf 13288128560) (lf 140750441922744) (lf 140750441922744)) (node (lf 132507192090799) (lf 9003074076237361938520) (lf 132507192090799) (lf 132507192090799)) (lf 98966515908636))) (node (node (node (lf 1138699) (lf 131952670539816) (lf 1138699) (lf 1138699)) (node (lf 1071961176664260750) (lf 108861046964236) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804250415255) (lf 9076689887159191650340) (lf 135804250415255) (lf 135804250415255)) (lf 3440913)) (node (node (lf 29139004497941) (lf 117660629778496) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802102669491) (lf 1153022669206519822) (lf 135802102669491) (lf 135802102669491)) (node (lf 6241820701) (lf 134154378182704) (lf 6241820701) (lf 6241820701)) (lf 3490145)) (node (node (lf 10268893333) (lf 1130537656821645332) (lf 10268893333) (lf 10268893333)) (node (lf 1564843) (lf 8560027923010472411158) (lf 1564843) (lf 1564843)) (node (lf 7449927719) (lf 9003074065242245660740) (lf 7449927719) (lf 7449927719)) (lf 123154966773776)) (node (node (lf 127005875364007) (lf 1130537658029604902) (lf 127005875364007) (lf 127005875364007)) (node (lf 126458200121478) (lf 17181376568) (lf 126458200121478) (lf 126458200121478)) (lf 132507192074449) (lf 7895963155152276619294)))) (node (node (node (node (lf 80273610948740) (lf 7822284265248361283614) (lf 80273610948740) (lf 80273610948740)) (node (lf 12416524455) (lf 1130538758749208632) (lf 12416524455) (lf 12416524455)) (node (lf 5839167571) (lf 15839395948) (lf 5839167571) (lf 5839167571)) (lf 134706416615636)) (node (node (lf 6346382602072256233604) (lf 116559775957036) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 62126769446953) (lf 1044912086343614476) (lf 62126769446953) (lf 62126769446953)) (node (lf 5973401625) (lf 8560118003799113007142) (lf 5973401625) (lf 5973401625)) (lf 3227941)) (node (node (lf 117110136283269) (lf 1130493675819008012) (lf 117110136283269) (lf 117110136283269)) (node (lf 3825655861) (lf 82473304375316) (lf 3825655861) (lf 3825655861)) (node (lf 193520556818520) (lf 936857586492817464) (lf 193520556818520) (lf 193520556818520)) (lf 6715299469142098378768)) (node (node (lf 990878240020267148) (lf 2056240) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12685058205) (lf 140751448227862) (lf 12685058205) (lf 12685058205)) (node (lf 132506789388457) (lf 1153049061244076102) (lf 132506789388457) (lf 132506789388457)) (lf 7084369463003828371480))) (node (node (node (lf 13221798021) (lf 7895981175048344272936) (lf 13221798021) (lf 13221798021)) (node (lf 59926672416805) (lf 1130534361642156102) (lf 59926672416805) (lf 59926672416805)) (node (lf 134704470319253) (lf 135255768875116) (lf 134704470319253) (lf 134704470319253)) (lf 7986913369)) (node (node (lf 96217938927759) (lf 117659421818926) (lf 96217938927759) (lf 96217938927759)) (node (lf 64325255864357) (lf 1044949472155336716) (lf 64325255864357) (lf 64325255864357)) (node (lf 1008925627905638552) (lf 9076770953051996094502) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3359035)) (node (node (lf 87421443301511) (lf 140754333827084) (lf 87421443301511) (lf 87421443301511)) (node (lf 3825541145) (lf 9002839851673342902292) (lf 3825541145) (lf 3825541145)) (node (lf 1990885) (lf 8707908139066776682552) (lf 1990885) (lf 1990885)) (lf 6715371526736136437776)) (node (node (lf 1351717) (lf 16846340214) (lf 1351717) (lf 1351717)) (node (lf 11806208975238779568176) (lf 11140464678) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 13429734148749317144620) (lf 1108013065641574504) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 7822176177757792567324))) (node (node (node (lf 11342585991) (lf 100066832859176) (lf 11342585991) (lf 11342585991)) (node (lf 26941189316623) (lf 1130534364192292972) (lf 26941189316623) (lf 26941189316623)) (node (lf 47834326425623) (lf 1044925280483147812) (lf 47834326425623) (lf 47834326425623)) (lf 17248944320)) (node (node (lf 14026940559) (lf 1474612) (lf 14026940559) (lf 14026940559)) (node (lf 9002857885867424759972) (lf 127552879132686) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1826971) (lf 1062957271447273520) (lf 1826971) (lf 1826971)) (lf 3391829)) (node (node (lf 7896026202252887867526) (lf 1071941932995690510) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 516157) (lf 107762206408726) (lf 516157) (lf 516157)) (node (lf 15906676933) (lf 1071971073677705284) (lf 15906676933) (lf 15906676933)) (lf 7822230214356251344912)) (node (node (lf 1026919682362613892) (lf 1130538757407031332) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 15302557893) (lf 15838576688) (lf 15302557893) (lf 15302557893)) (node (lf 131957436268718) (lf 1153055659521900632) (lf 131957436268718) (lf 131957436268718)) (lf 7822284264148849655836))) (node (node (node (lf 13624254603) (lf 7822203208151649861676) (lf 13624254603) (lf 13624254603)) (node (lf 35737416622125) (lf 129751768203276) (lf 35737416622125) (lf 35737416622125)) (node (lf 135804653068487) (lf 9076770951952484466724) (lf 135804653068487) (lf 135804653068487)) (lf 3277079)) (node (node (lf 83418980840614172431630340) (lf 1572928) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135802102669479) (lf 8560172033800502018062) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832803997) (lf 1062968266563715120) (lf 14832803997) (lf 14832803997)) (lf 3244399)) (node (node (lf 12416393365) (lf 1130511268676403222) (lf 12416393365) (lf 12416393365)) (node (lf 1466523) (lf 8560036930209727168534) (lf 1466523) (lf 1466523)) (node (lf 16577798375) (lf 972891882009591878) (lf 16577798375) (lf 16577798375)) (lf 7084252369413516525592)) (node (node (lf 1035927981128999046) (lf 138001997414448) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 7047159877) (lf 127556503011396) (lf 7047159877) (lf 7047159877)) (lf 141303419347153) (lf 6420241643651337650206)))) (node (node (node (node (lf 2483200005) (lf 8855392005370522796062) (lf 2483200005) (lf 2483200005)) (node (lf 15637749925) (lf 1130522266879852612) (lf 15637749925) (lf 15637749925)) (node (lf 16309215443) (lf 2097360) (lf 16309215443) (lf 16309215443)) (lf 1103514964915290292)) (node (node (lf 774704907278172292) (lf 131952938975276) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 91882494582086001678942224) (lf 8707691942095406694412) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 53332287332377) (lf 7969885243834116915238) (lf 53332287332377) (lf 53332287332377)) (lf 3260711)) (node (node (lf 7822230218758660702340) (lf 891797947766325260) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339772715033) (lf 101165002326036) (lf 31339772715033) (lf 31339772715033)) (node (lf 141302345490641) (lf 9076689898154307928120) (lf 141302345490641) (lf 141302345490641)) (lf 5829873768000938803216)) (node (node (lf 1302559) (lf 16845930564) (lf 1302559) (lf 1302559)) (node (lf 4362592303) (lf 9076843001849941131286) (lf 4362592303) (lf 4362592303)) (node (lf 128108541542568) (lf 1153052359779008582) (lf 128108541542568) (lf 128108541542568)) (lf 7896161310237346398232))) (node (node (node (lf 4765048839) (lf 94569274638376) (lf 4765048839) (lf 4765048839)) (node (lf 90673421238059478307651596) (lf 140754334302278) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 134704738771093) (lf 135256305746036) (lf 134704738771093) (lf 134704738771093)) (lf 7986683961)) (node (node (lf 711647915559436422) (lf 1425454) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 93091568025198314593337364) (lf 1153040261258608652) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 778333) (lf 1153051258119880742) (lf 778333) (lf 778333)) (lf 3440961)) (node (node (lf 118207768879239) (lf 747682759824424974) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115288719529) (lf 1153030366190682132) (lf 106115288719529) (lf 106115288719529)) (node (lf 133056612319460) (lf 1153051259327840312) (lf 133056612319460) (lf 133056612319460)) (lf 92368640737296)) (node (node (lf 10773348927599102173188) (lf 747687708499165220) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1441187619047669808) (lf 118758396592166) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1080994218402152620) (lf 140753864622196) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 6420241642551826022428))) (node (node (node (lf 11342651525) (lf 105564391079976) (lf 11342651525) (lf 11342651525)) (node (lf 96218744414351) (lf 78074720927756) (lf 96218744414351) (lf 96218744414351)) (node (lf 103367511405016791359471638) (lf 7969822192339821985828) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3162371)) (node (node (lf 1543675923) (lf 117659958689846) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424645268) (lf 135249460641806) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056395) (lf 972886377069330480) (lf 2056395) (lf 2056395)) (lf 3391835)) (node (node (lf 31337759301653) (lf 1130538755930636302) (lf 31337759301653) (lf 31337759301653)) (node (lf 1007679) (lf 127553416003606) (lf 1007679) (lf 1007679)) (node (lf 15369543845) (lf 8707836088069808390212) (lf 15369543845) (lf 15369543845)) (lf 100065222246416)) (node (node (lf 10846928735012546469894) (lf 882796796832153638) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1630279) (lf 107764488110136) (lf 1630279) (lf 1630279)) (node (lf 62129856946281) (lf 9076897090125446414440) (lf 62129856946281) (lf 62129856946281)) (lf 117658213859356))) (node (node (node (lf 1155085) (lf 95669054717996) (lf 1155085) (lf 1155085)) (node (lf 26941189333009) (lf 6789140486433576091660) (lf 26941189333009) (lf 26941189333009)) (node (lf 9076798002144061571222) (lf 1153049058962374692) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3375389)) (node (node (lf 99516339626131) (lf 1736788) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802505322647) (lf 8560181040999756775438) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510338079) (lf 1062977062656868400) (lf 6510338079) (lf 6510338079)) (lf 3424633)) (node (node (lf 972878684850667668) (lf 1130522263792844822) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 9224227824150015983770) (lf 7969822184643240591382) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16040911047) (lf 1098992671576195142) (lf 16040911047) (lf 16040911047)) (lf 86871619387416)) (node (node (lf 31338833174565) (lf 138004279394352) (lf 31338833174565) (lf 31338833174565)) (node (lf 182526178721860) (lf 135253084520516) (lf 182526178721860) (lf 182526178721860)) (lf 1153054011731804368) (lf 6715398556030482104350)))) (node (node (node (node (lf 1220741) (lf 117658348077086) (lf 1220741) (lf 1220741)) (node (lf 11745468587) (lf 1130538759554515012) (lf 11745468587) (lf 11745468587)) (node (lf 64327403610181) (lf 134154915053656) (lf 64327403610181) (lf 64327403610181)) (lf 135805995245751)) (node (node (lf 25840603766799) (lf 98967723868206) (lf 25840603766799) (lf 25840603766799)) (node (lf 12148170899) (lf 8560172032700990390284) (lf 12148170899) (lf 12148170899)) (node (lf 794713) (lf 1044949473900167206) (lf 794713) (lf 794713)) (lf 3178801)) (node (node (lf 30238650343447) (lf 972862741059141644) (lf 30238650343447) (lf 30238650343447)) (node (lf 35737953542169) (lf 118757188632596) (lf 35737953542169) (lf 35737953542169)) (node (lf 141302345441489) (lf 1098992670636671032) (lf 141302345441489) (lf 141302345441489)) (lf 6198817656675055681552)) (node (node (lf 10551960982613777399822) (lf 2056400) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575607) (lf 101166076067876) (lf 12953575607) (lf 12953575607)) (node (lf 16040960235) (lf 1062968273274765400) (lf 16040960235) (lf 16040960235)) (lf 123155503644696))) (node (node (node (lf 1630343) (lf 8855220874082240544808) (lf 1630343) (lf 1630343)) (node (lf 130304812884133) (lf 130855843618926) (lf 130304812884133) (lf 130304812884133)) (node (lf 9003002018649834406036) (lf 6789149506826970382372) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 7047159865)) (node (node (lf 783713206178758790) (lf 7822284277342989189172) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101716973740181) (lf 90169483231246) (lf 101716973740181) (lf 101716973740181)) (node (lf 1827037) (lf 1044936275599491120) (lf 1827037) (lf 1827037)) (lf 3547567)) (node (node (lf 118209782145171) (lf 1130511268139532302) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115288703129) (lf 140751448211476) (lf 106115288703129) (lf 106115288703129)) (node (lf 7315693605) (lf 936857587298123844) (lf 7315693605) (lf 7315693605)) (lf 94567664025616)) (node (node (lf 125905692598437) (lf 882795697320525860) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115624304824) (lf 135251071254566) (lf 106115624304824) (lf 106115624304824)) (node (lf 131957302001836) (lf 9003056061838852423768) (lf 131957302001836) (lf 131957302001836)) (lf 7084333436405832597532))) (node (node (node (lf 92368641507460) (lf 8855401018067335692328) (lf 92368641507460) (lf 92368641507460)) (node (lf 131403384938639) (lf 90169349013516) (lf 131403384938639) (lf 131403384938639)) (node (lf 122610110881991) (lf 8560172045895129923620) (lf 122610110881991) (lf 122610110881991)) (lf 3482023)) (node (node (lf 12013723795) (lf 7896161332227578953792) (lf 12013723795) (lf 12013723795)) (node (lf 65424633159703) (lf 1153012773601722382) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510321749) (lf 118761215164464) (lf 6510321749) (lf 6510321749)) (lf 3375457)) (node (node (lf 1261038683667218452) (lf 1130504671472320532) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1548459) (lf 6125057705276382412822) (lf 1548459) (lf 1548459)) (node (lf 7986815079) (lf 8781695121958818873412) (lf 7986815079) (lf 7986815079)) (lf 105562780467216)) (node (node (lf 100617059377319) (lf 1130522264866586662) (lf 100617059377319) (lf 100617059377319)) (node (lf 15436792007) (lf 127555697705016) (lf 15436792007) (lf 15436792007)) (node (lf 132507192107241) (lf 1153055660864077932) (lf 132507192107241) (lf 132507192107241)) (lf 6420223629252828135454))) (node (node (node (lf 3020136461) (lf 7822239236948668891180) (lf 3020136461) (lf 3020136461)) (node (lf 62125695688721) (lf 9002749775282748817420) (lf 62125695688721) (lf 62125695688721)) (node (lf 1777753) (lf 828753594659766310) (lf 1777753) (lf 1777753)) (lf 3522845)) (node (node (lf 99516339658901) (lf 131956428636256) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076653869361651925142) (lf 1071971070053826574) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101321431) (lf 140753326932016) (lf 15101321431) (lf 15101321431)) (lf 3187075)) (node (node (lf 1302683) (lf 1071941933532561430) (lf 1302683) (lf 1302683)) (node (lf 4362575901) (lf 936856484699471894) (lf 4362575901) (lf 4362575901)) (node (lf 15503777959) (lf 8707836089169320017990) (lf 15503777959) (lf 15503777959)) (lf 7084306412609045069848)) (node (node (lf 57728185999399) (lf 1130511270958104632) (lf 57728185999399) (lf 57728185999399)) (node (lf 183624750645262) (lf 127556637229126) (lf 183624750645262) (lf 183624750645262)) (lf 16577880275) (lf 95668115193886))))))
set_option maxRecDepth 524288 in
private def p24439 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cc05c4f3f800a02e2775c57b1dd51b3e38186ce9c9b012c7264f3d81ba136a781cf030c453cee12a81da85f3011c17c8eca9e7301141f34f158afa3c5279bc57d0c453cd62d084da9e67167c2da446f82de3caa234c46f08d139ae0248e6a9e6310ac26d4127806a049a380c5710deb00fc1f146ed8e021bb2377c6f50ddd3cbe34882969e5b05c4795c01f00c11abe38286af06b13ca62b785970a5e1892793c2db1e113c960b88f23803e0172790c5fb0c4911160b380608883110426084449e3f13bc0c7469f86da0982348c69f0d213c761af82609e37165c29786229e330e7c17d835d077d0b162b982131d6d0afe16282bf06ed39ae2b88e6a9e2f00a41e9446988d2136a75bc5490b2d15a62b48eb69e2b0bbc0f7447b88f616d2789c5730b213c4633c86829e1f089c1bb4f0d8bf6188a785c5e50b213c262b581dc9d0315cc7404f078006154c21983d49e0b15d47178f038a6a1732780c5350ba51186230845d09b53bfe12881da88f714d4307447988f2132423d4e5d8096397277ec41108ed3bee2a984331d393be616f866e860705ac01d806086030c041b283029def0074066862a9deb151c2cb46f1800e000c0a446978006052a337c563006a0772093c0d702ae0b6c0ee81270d2e1bc43374ef38432018a16bc04507c50b4e16b835d05a53bc627584ff0a4139160258e449ddf04cc28184769ddb0404277843e9dd7118c1ef415186f60df443d414d82a2002c0a64ee9804e0722744c39909ee3a22185c32306160c743c74b0f865e0cac3c546198c322c7c5ee815716a9186630c8b1702b62c3a30cc15d02b22d32309c0d9022116fe30c852f0c2516ee2df852d0b751a76379869c9dcf18244704ee58c9e149a771c55703a13b862cf85cc9dbf17ec3084edd8bf6154c3084edb8ba617d20d5c36106b614040d54ed985d60b9c1bb4ed7874a0bea76ac0d902953b4e295852d0b993b46009823303693b3e03580b48c5701ac04946278c4e14cc3154ecd99c633942eb8ce09d8b03e47624ecb8afa07c2764c3a11c9d14a61b382448a4f14a425f85269d8f18743c84ec589de0ee2761c6250c460be423a4ec185e211d20c9c17d03253afe03580909d7b060c0be80909d77104c3024cfb80d602da661ccc319f53ae6110800e9d6f0b740ee4eb587420efa759ceb30c7618e46954eb39a7218fc6e64eb1853a0dda757c6310c5e3492756c5790a6d3aae070845d08353aa606980629d4f083c2bc8ea5807a07b2751c21504851d463a886090ec11a8e37a86a28d3f1bfc34f4ea18016003405b4e9f843e0982506ca0d055a259a74ec02307a93a6e3168c1291a30cb418d88d097730e5c1d846f786fe0eca32ec65d0ded2e6e74d8b9b177207d45d24b9b840607f45cd4e9b973a2f340fc8bae9d3300ec02e4e9788fa12c274ac56d0b213a4e32385fd09b53a46156853d002e06da04cca6901862b2a04ac095000a02626fec3a71bf93a26744850a9d1f05ec1cd811f03393a360bd839d014a067a745c50d1d130ed422ac6e70dd21aea0d4c17f03510f2626f84930a0d046e22a86d30d09045608a800702350f1e0108555059208540e7406587920d6c1e3406380ca000c0314e87805a0f42742c5a507e53a0e0248e828df31b8c33ac6f90ce93a0e238857b07cd33ee6768cbf0c6e33ea661ccc3197a18d46794cc38c7e18cc66143cf8a920f3a740c2ed042207ba73fc53d036939f6152837687cb15c41f24e7b853a0bf273cc02d022d39de2a783ce9ceb087c121494f92a6253c26d4e738aae00bc1e9468d8e021a32738c3090ef539be23283e09cdb15c41f14e6b88ca0f92734c0db06ed01d60c180749ccf01cc05b4e658aee398e2bf82629cab06f400746618d12143433086ea8d0339543404e618cbe1a1a72fc59f0b9539762bf83e29cb7037c0a44e5981b205226f2c4ed1bc9395e1c881909cab1c1436f4e53821603e40074e5181ea04140074e4f843e099a0c8c4ef032139362bf83e69c9715fc0f84e4987160f12721c17d1c851b2638286c88cdb1bc43364e478bf6183a354c6610d5139162bf81ee8d9719e4370465f8cbe1b2a369c65d0da5390e1c581929c830e2471146a78d4e1be433d4e3f8b3e16da71ec21f04c538ee2b785909c73151c30885330b2138de29586248b37166c31c863b17b9166e5ef863d183116662cc852b0b3538d65f18c1f0c7e30a2719c5330a6a172a718c52b0a5a172a717c5750c4938b62b685989c570e241df4e298712389e1a183be9c4b0cfc6f44e23843e0922710c6310c5e2f7270fc35f04c53876317862d1831386e01c805f000a02da70cc041016d385e32f8669018d385635a86798e0619e2709c1bb071a090a708c0b303551a9638186a49c1f121420784269c1b0a4c1da4e0b853a382610f838d06ed381e07281609c0b0e3c07f83b89c070e341244e018326063c1c781169bff0a6c1714dfd82fe04c40d44dfb8a8e16426fcc55307a9174634585cf8dfe1a4205ec5cf0a62174205dc0bb001202f235ec6610d7937de1d0864e9beb03640074df382fe06aa6f8c411087d37be3598ded8e0a1a026f5c33d1bd30e1c1df4de7871a09126f2c3910325378e27a850c832305f40808190877305f40c843b787720d3c1db451182f2138c1bf81888a1f05ec27b8399033912de28884b70a1d) (q (ReplayFast.packedGroup 6 0x69283fc4e320da41f6365850aa0f713d483cc4e320da41de365850ca0eb02840cf8681096d41ce25b80c70cd719ac37550718506032a837c4d1099611da1a9c19f04731a04285423584720d4c11a5063894e418a836c38500f2062a835c4f7102938fe2f18e3ea0d3077c13244878b420fca134c40f090e109a132c26906ce0992833c1011e3d413e1c7904ea0cb077c1805063820210f27a8c1df1ea2098a830c4ed1c09417e3278522a0bb13fc2548520a0b70e8413141eb8afa07aa82cc0f120af106407150558742389a829c04303d1414632680648d531aa432242bb870206c419282baa09f03fc0c6504d87423892825c1e103ca0d22824c5ff0835411e1a882e09feb13ac7fa504583be098a11bc21d04e608da354c6a90df9410e0f28ed68b6316cc2d8853696c30e7c5b0503f866e0efa37dc6d70df540a61c8808b031a03c407e804d00b23ae48144089811240fa820c1bb059940fe041800ea07b0a7416846d18d521b4281dc11d060140e62768de50772009404280f1001d40de2a983d2a06b13b41dc502b872240aa819c41501c540c633f86d0a05f1af437e502d8806149a815c4ed1fd940a6045818d0492090c07e9024a04f090c812c551039d408e0dd82cea0430e24803501f882211d280ec5272037100c481501989fe12a429150178086003a7f1c52f1fc540562048526a02702ec5724ff3842a3fca730ce61080140462808dfc9ffb0ea47fe500f891212da806c0e70311402e2a285b50a621642804c10d0771401e1d083c4a00b12346c250038742099a800c4ed1ec50b8e09182e29fff132421d4ff589fe3fd27fec0af0e053fee2558ff989d6148a7fbc34300c93fd625285228d8b1b1433e4ff3804201827f8c57b0de93fbe1f984da9fdb022c0c94feb8cf219ca7f4c243044616d27f3c58b10cd3f962a686111fc714d42da4de9873e0cc46f44fe1805607227efc1df04c13f762a581ca9fb713b47214fd989da064a7ebc39f06720f0a7eac6690d0d1c2e2a18fa48e131c2c05287089fa7152c7e8c0210399359e2a385491acd37d60208df49f9f15ac0ed4fcd81b60aa27e5c5e90b95097e021825e8cbf01147a345958bce165225ec65f09793f261c583be9f8f009c0e64fc58a0637ca7e1c02907a13f0629e8fa49f7b155c7de4fbf8a6a14b430a4fbd805e0f5222fc45f08b6136a7ddc4351d0d3d760168f5c9dff159c77f4fb9858e073a7dac2af1f693ede0248e6c9f6b15040db4fb3853a0bfa7d8c57105ad3ebe2b885969f5b15fc0f64fab819e3cfc02e4fa982d63a627d3c0330ba23daa7d2c013045a06d27d1c019055a06da7d0c021042e0c0a0eec03505b607727cfc555039d3e7614e83a505fd3e6e25f84769f3314ac1f14f97871a388a7cac12d01c53e4e01d816900c13e462a581cc9f1f13242904f0b8ada3c2a7c6c021048d3e2e2ab81ce9f130e241df836704913e1e2ab81cc9f0b00ec0b4805a9f0700840e44f31807e017a5b4c02300bd097e12f857903e12d965b2844b16d110c62188f3096c30ce41df423d88962d82114c23d0b4608a27c0c39f07813dfe14e82cc9efb15f40f64f7b844e14da7bcc0e3001d319e29885b4845301b41144b6398ce2d8a7bbc1fb0db93dd61d183c48bbf15b42a285df0b252d7e2258b5e9ee719e42884f7186be064a7b7c39103293db6275843c81f703ec0714f6b849e076a7b4c21300c13d9e26585249ecb15bc2cb4f6387160ee2637c3a303492da62298c6e96cb2d942248b689ec3081c5ce4f1b853e038a62cc56f1e3530fe109803d00bd19b63368c59187e07f46244c67889611346334f5f8a02069a7aec4391bf13d6e01f83e087cb00fc1f24f5980463d5e2a483d28d330db4182465b8cb61a627aac03b07c13c9e0378e849e0700cc127856303b53b0e2bb83e683af1a440eb4eaf8a9e0f4a71ac3d3088538462f285989c0302040074c4f9c623a52622ce331e8530f632580648e0b0e9c381c5011be51bfe276818e8cdb19b462781fb188919b60ff82071879000633680008de715f476146e982fa3802373c5751e05166e2cd8e348dbb00dc79346d98c5a3aba0c4c179031106660bd8198833f05ec0cf418b82f2062a0c3c179030d06860bd81a0833b05ec0ce419b82f6066a35fc3a91c211ab635f86ac8d131afc344467f8d7e19fa335c6bf0cd51b5e37486e68cb71b7432d46c58de61b1234dc6f30d3519a637986688cb31c0c32c46c38e061b0a36ac7050da91aae38286aa8caf1bfc32b44bd8db212f236ac6d50979196636b84bc8003196400046578cae000232dc65b00013c7e0be8f1e9de312947784f5382ea3bca784c0371e113aee3238eba9da314fc7684e8d89fa3a32748c2051d2138ae1d08e2a9cdf01247374de582fa3792071c18101c518163238604831b05f40c6418f82fa063a0cac17d032916a632485a8834f05fc0d341ad82fe06b20d2c17f03493a060238e809c97012c7254f5186da0d9c17e4f4f882211ca36dc129001d0d662ea85ca8497029c0074247848e0d7c125425d897a0d6412e86da9e9b15ec1f1408f822200340474f4b807e3d1e2bb83e29c17153c78b46b1874a382a12ec6e90d610966107803d1d4e15e412c825d1e8d3c5601e820f1e293d2626084729e8f07bc7a2c2e506ed3c062ba8f011c5d3d0e2ba86229e83) (ReplayFast.packedGroup 6 0x43061bb82230a6d42fe0e28246a17b06a46f9804101710ebe6f783ae8bff17fc29b50bb807a07a285cc0a109fa067a15ec2bd06ed04360868194944313bc51050b780fa031a85ac6bd076542ce27d819ea163047c0cc50af874e0dda856c1bb12820b327d1c38f1f4542ae09284fb0339429e19483b6a14b03fc1c78194a1330e3c1dc5097871a071483ac21f048941c603e9070a0c7171c2e48536a05326a4814503989ea41d22a0c5531d3906de2a081b6a0471044831501789f64262806c383201940261c690229ed700cc7b54fed870a28fa7efc03f21413f3e01b8fce9acf15146b34fd387223fb27d1c4ef20113c0e0fe8f029d670e8c3814d299d6618b431a86331a511afe0bf86be9f0f0e2c0c84f13805e3e1a771c2171fa53af60178ee29d530e8c8414e9589c2143251fc4e9212d28ce27483b31c2a425a516c4e30706128428586cb212128967398e0b048528861dc819300d6394a085c10b032927ee0ef8ed693eb0df414383ae93db139c836493989d224e24dbc391207126a6045904e934f078c2e48e3c9323047c287498989e6138c2854921865a0eda48fc921123e136a08dc11b033925fe1b3835b048925e60cf8fd5019125c61c78190800301a4008800092db13ec090819c92d7122c25b4955874a3f7a4a4c131074e0bea4a0c36d06ba06ec122493d84c6099c0359016927301ec0c545c58b3a171239ec551047e073238cc03b01b2059c0a7447b8a9a11ea0dbc2b3036d0dbe01c836e84d709ac01f894089b3017402f8175043509ae13589a70a9e42b2135c9a70a8a24f4789893d134e151474a893d04d60dcc1b482631272250401c84d90e321cf44aa890506e60d8439c872d042e090a39ec90506c20da41158599009e086439e47199282000c49e89490e32255602785988e3328fc1b9836904c61c624a4c0d11d79251600d8543036924e649c8941817e007484e493993da27ec01c83fd127124f64d385eb13611c660bf80bb128a0ff4510470d8a863e8a383c7070e1a03a438c470781da03ac383426b84d6269a120c027048124c62a290a68bbf04e40bb42418aa209040e6426b8bbe262401e826b131a24dc85245df84d626440fd898c86df033405f426b84d624f40f9836f00a642721b7c9b700bd09ae49e816902ea07cc01c803d007e265426784d508ea0dcc1b4836f0a8a177c7b2826b060a24c44c48949128228cc5168a2504aa0b7c22688a0929326a41fe894912aa112c16f88d8926324c44bf8970927b07cc49e89f5007200f401f803b12d625b4498897103fa25e42ef897f87fa25fa4fac1f3017e274600e8060927b24f400189b7803a02fa49ecea9023a07cc1b0836906de26dc01e893d0a8a3d942cc83050bd60f141a549b783e6018249ec9b713ea24f44e84ea9a15607cc2a881cd048202fc01c81f31d5142ae85580d1017e00f40f98925132942ae0f98062a1530dcc1b0817d0306024404a802704894286068801d00bd3eb6163843e9e5f030405d4e3f9d1a26fe6f783b2933b012c7d64995931a268c0fe8988930b26e45098296921b09447978efe81df0bec0fd82db1071000600080ee8d5f1abc36f49098bda164a482c0bf131a2424061803912651cf61df873c817f2674482836106e642740108243132a38fc2a7890d03e626341b48909135226141338263017e084c85649858042261411689bf1266030c12990a0932b24142a2852b120a153c1f190ac921b42bc84e90ab215226348588909132a08b44dc868f0d4624347a380bf135224cc2ed89e0a16300844c250afa13a0084855898d04062612856c90d132942ae4d190a9933a249448250a78bd6164a852c98504022642851c98904a226a2850c73900aa209a84fc1810306008c007454f8a9e008c1e94fc1855e20a2731c2430b751d261b08369077d1cf63a4873d0e7609cc3ad473d84de09f439e47498e721d241448744943317440ed40bf86e60da40c1817f017e398c16b49b984063f024ccc59f1d5924f60fc89b892530bbc31249258bda1662491c5310b79246e2a285ed0b21245e16e8842920b26344d3836106e6092484e893d120a008c1fa8994922708642cc490d93320fac4d149058046008400f8913124a245c4918905123615b42f38dfa920b2414486891306c2131c1b784d512520b542218a18922f3d1c1f58916a137147c2024ed18bce166249ec373213a0da449e826700463b44067891a9da3060c0bf837306d224f405b826694331094159887894271a3435049e585da1bc24ebc57f05ad24f649e8908937f060c0bf909e927b4274011893713521764492818302fe275c4df8ed10d1e1a8c1fa891b13c2427c49e49e184a6030c14b49bf804626fa4ebc02313ae26fe1fa89be93af07cc011820303ea0fd450c89d7138f15cc0f6493780424272492c9372136249249bc22d0462271a26cc4d904a6093c4f244d989b2133c26384d5126e253e128894e938b0e641d9491b92360fd450949b7938a080c0fe89b6938b27140fa89e0a13f033c05a509d8302060c007509b845e243284cc1210335425e03f818aa12b153c2a6843aa12719242d284daa123138c806508f827a050c007508d89c20fea845c3a70a0605140d446158a6614ac30a508989c641b2843c3a702620692842c5030266069a841c503026606a2840c3a70282))) (q (ReplayFast.packedGroup 6 0x10ea860c38d2181477627184df0fa5438e8718d1ca3b719e47f650cd803e433403051d9803e0b52403c80706560c543f051d7817e136a8eac37f06fa1eea3cbc4a10f2d474e0b781691ef1474601f802100bd1a06340819ca39313dc11c819ca1a70e648694797891212543cb42c38042437a15ec2c3057947161b6835f05a9237e244849511bd432e1f3853308351f7614f80f301c51cee14387dc8e571cac39d44419ce60b242204bbda1960dda436c253049e2ef239dc86d0e764724416486d90da20ec1418744995b094c1278cac8e57471439551cf84aa33c23f1c5330a56183a392c49510311c8e39187e304f60a343ef47238e461c9413a871e8fc71fe413b87e2989b2a341198c4ca39b13dc1cc91cb8a1a1a040cf409380d6007404947f18fc61fc41418724900f1f8c18c8806a39309b41388730a38f1304071435389ee0e641a950d785a217ec8a790d68e571cac39c82810e594716143827b051a209a8a9c4a10c851c3e18a870e8e7f0df439f475586361d52395c26f04ea1caa39dc27704da1cea0d0c4fb024a068211bc07f0b5a08da812c24900564092353c6090d4d3f86248812122a625b2774cee91fc206328e1c37705ca0982898c121226123ce18d8162919723cc465502389de408a8e0c4ef032546fe19b833d055102d601c80b500b946f6020814aa20706f488151bb811a03f40c642f58c7636c206fc2f501bd455e0029156a37305a40d451b7800a000c05b45ff8bfe136a06fc0df236b1804154518d82564632170c11f05c11bf60af86fd0331042e2778391011a042a15ac6a5056944fe0748b2891ff06c45ce48b1916244fc47f4c8784aa321a897d175224123f620c80e306e2136a458c8eb11fa408447f912f116146ce7188f3291fb16ec6188895912a16b447e4f119e2242e28d8c321076d46be0df8246a35b090c2cf85510b691a9e1c186a722f9190630e84850c8146ae006800b017123ce30488f2a1a3124486846038c06106415451a9854a0bf28d3c1df234b0e9471e51a3a106189a8d0c00d000e024281fc39f207d467e18f8e1520191a9e07686a6a33b00740484e278746389a8cdc3a323330e241e2519786be010a8cac0a1202d464e27483fa856f03b430482b6947f15c429b4145874e051211bc2370cfa28fa32dc0370cb63f3a8a8d15112a90b861cd86ab1bda0b840cc81d3013609828c8c263067645461b689fa8cf7454433d518f86420eca047c025011d463615189faa3170cdc032511d84c60d7c1df4949a10e04c488e8948a31315448c042f385e609828c3c245230b009c8c1c54b039d460601081cea2ff152c123517d8706139c0768188a2f70e541d950ab873642aa8bcc52b0c213e2e33c8188805f00bc7c551778a8e18421e0c3a107811a9e35382b69f3f092412280271f3d044e00181128087099c131804319f545d60048003012545ce1c79172a2d345a401082cca2e703fc7e3904e8f33128c24c87988b27151c30785330b2545c61c38eb4a2df152c2a382d2a2db3b8c16946fd8cea1a12356c6ad0df945ae6608c4904662a1a8b4c2cd229e07328b3c03919f545960f182649e1f1924787516384ae3b5a70bc0a11c2e457a2dbc5310b6d05060a0813b001d45868ad804704c1457e1cd90b8a187191c861515d804a009c169515b84ce09848acc57903dd455e00180b8a2ab17ec71b860e85c7187417150ed871e042487643b586fa0ed28a9c68522a319d40b042698c0e03941344fc7a29e3f1c166514f859a155416850af853a42ba0f8c21b007a07c28a6c01f0225452e1d18df2a2930cbc0b141458a0605140d651478afa18928a2c3a31c4932161028c84a23b447417f5143a2563df417f514185260eda89fc29317a9385670a83b2823713ec08d4feb9fd6059289ec4e701d20622821c039007a098209ac135208544ee1c681c3220544e61c681c3222144de2818143035944562b791150c4944d603d8186a267132c0428074a26344a4342512f84fe2f52896c0a1019144ae14e82faa25319d40b15127835201046f95125871a0424046818c80b7016c892801f03192ebe5d78ac304aa2f42892c01d00b5448e01d8148a243007402e511f8ade246a88ec57d008607b288dc56f0c49446601c805f016b001405a5117983630742eb8c18a22b14bc2c951138076053a888c01d0485443e1338261221b15e4885c03d03dd44261d08deaa20f086c01e8ecaa20b007c1694e098752382284bc5b3212d440e0468242a203128c0b2410d89de043287fc1eb1c9607a40238478a1fb0e5418983b292f3028427e8978a1f70db416a50f98ca22f5287bc651136943d60998176a1e7041c16950f1866a177a877d0b90142385a788cf11127143b60e082cca1d70dfc49c4a19806a2862874c16d0351439e1cc90b8a1cb079c71e50e387ea3412870c4dd1c09088e324822306ed1b6e09786daa1bf00e402f4e179c2e1a1a86ec12920653bb625384111dd9436e1ce819ea19f060414f8e08a16702cc867469d813e0e74859467d8d3a19f286ccdf300d642f286bc60f05a1435607b8109001d434e6f7819ea1a3048c0b050cf8162003a866c0f3001d432e14f800ea193098c8648266a18f0ee48638192a193010c0f750c7804a024a862c19307720094315409981322f22861c2a106ed18a6297852b0c51) (q (ReplayFast.packedGroup 6 0x1f82034c00106d600ec01e855706e201a41f683eb0ab60c1c17d865b0ac20d8c1b88977078e25ba32dc36306e2277c4ec83c782e20f1a2b0c2db03fe21422adc36306e207140ba817113fe0f1e77d82d0838b049c26284d3246615847de83c71f5901a6000803900d226942b6893501df0ff44d540d592f6278c1b5837101de281a034c36b06ea000401c803d04c201342ab86490c8e14dc2a581c513ee389439540018aae008402f806106ea135c1b18371000200440348a1f0ab600ba034c4d706ea155c010805f000200440068061024e0d8c1b88a1d1e5a05d403480891f8e0722034c5570042018409384d706ea017c0008011143a05d47968303246a0304324864706c60dac1b88075015225d47be9169229e08ac12485370b6a175400aca3b13e2280c4ee92270ada07ec4868a408023428406780748003155c010806102aa017c093864906ea135c3238363099a0dac262837109a6003c06a8965143e42840678975055643340718169025645a48a7915b049214dc85d854f246600045138a4713e6247c50b894b140a277c2b68cad002a01a432d40018022276c48c89431422258c0198421000100461f48915127e27644f5896113fe0044034824f0cb707ec32d4a1f824e39cc50eca1514720fa451141278aae008401f806123a20dd426b81271fbe033c03a800f12ea1ee47ad49758aae0dd41b181c9039e1544124496586063cb40714127824e28742ab8021007e0184739896702ea3bac50f455b9df648ba093c03f143a48b41f786470c9214dc2bb855b23e6155c1ba84d706e2134c01091d100c20734115923706063cb40ba80e3001e022403a80cf1eb627c44ee897512ca280c22381fd024d48de0608a391496033c4a589f313be176c0fe8033121948be796817505a148b601f8f98a457094c4394a1d934a152c50e51f38c92191c8f952218a3e0efc3284f378c8e3cda231c64708c5279e31689e6a23719242e944638af6118c3114a3f8c920dd41b585770cbe09842e94a3188ce188a50ec6490c8e28fa219c4330c1d228616f8453114128261b1836b077e193a4c1c6472235155e0f9820d042a48ac910922f1fe2155a4b3d2371471155e2ab837106d60bec26684d308ea189a2b0ca0507da28022abc02106c60dc47758a1d0aae3ef477d843505a207447758a1d086a3bec2b0837106d60bec1ba83630c4e111c4b38a090b5648b24b3c63b13ce259c0938982943b15841b8836b05f628c41f5896f13b227fc323863b0c4a189c50e852b088e183c093843712c128c62b0837106d60bec3238a0113b625cc3138447024e258c31d8625146214ac91dc4370c1d48e623b8f5aa46f0fbc50a48a184a2228250fca1f0c6a27fa917d22b042a264c31a89aea44348bc7379236941f283c9105237842a48bc741922b244248bc10a8e83141e48aa917d22f245548c6918899aa46b288c1f58a14a44348845025233a4660fac1f68a16a467289c1f78a10a4630fb44d0522f93360fac7398996a45b3c5c124522b842e2692914c57b05ad489e4ee8037144548962958622a44715d42e945618ac2158c4ed4a0f8c7e18cc50752218c6a2932504c54f141129262a78a48a43f15ac0fa8f6b243717444a2492d880617a42f38095125a2ae2509c03d041e017a497c94514260a520dac22f036924b620180950bd23d2c55583eb07da299401183d307a214b4275892f125a2adc289921b0852136c00483f294fb08bc53e521d807a0084106805ea437008c02e84ab07a1486628c845ea42f154c6f84fcd87160632160c2c11f990bce1b682f28cf703a433d913ca42b0e6427b8e8aa4270c548bd52118a020e8c0d444458076007c2224691806e094477f86910529483e01c805ca41b0abc6a84d1f9746347c596c2b3165906e600d81b8a4170d6c1ae8e831c9a0bea904c38b2381481e27f901e8227002c0895205894212da84ac11f073647226f8c4eb094a37c279ad0950b6a192479a520387122d82900c3b308aa12da8ffc4e30e390ec618483b0a31f0dec8c751fd89e61224285513589d244d28fcc5ef2135473e1bf91f883430e6c0d0518d8676463286ec0f521b906de00b81b6a1230e0c8484e1586e609ac2d583610491320e1bf8e14960f0e5c1ca88a295c70b3c7ae82cc95bb320c56e8b0704a22b8a641ccad239e320a8fdc385031547e61c28888a3ef002400180969c2b38540c547b981e61ee28fac4f709e6207a86dc4f70e5125b61cc896c8def0e6437b409f813e436a340c6810a1947ce2bf8536a3e313dc83b51ef84e2222a8f6c27b050e21da8aec835050e1cd2857c36506b60b3a75dc4b708aa0eda305c3f514d104361c7810c81f7105407d42a18542182a519c17f215d248e1c28a328fe343541dc47bf86fe062a39dc7f10e760a3475d473b8e761c7a315d15d0c551ee620c89228f6f1efc3dc827b0f6d1efe14382710f7d3df68298f7d1f6547ae09c912a956308bc1168ab0a3d339cc74e8e870aa60b4a8f3c4df11c12e5630e8b94a3cb122424a88f0a3c710f421f860d07a547568ea89c485930be423942c7858e0b223d2c07b0f493e5627b866103350b2673982c881f70a7c07d4923853e3e52221c52b12450b261648442a3bf39cc8ef4441858e11028f0cc0d182618ec5ed4ebb8e420a043f8460b8c163aea8efc43d0596) (ReplayFast.packedGroup 6 0x243a41ec839042226d42cc83750bca0dac133803d138d20e6380883c8b2b0dc41b5830513ba07d441c859503ea260475b897c907320e44158251139520f64da899b107a01a410c85990baa17942f58f53018247cc4f892271482277401b890d045e28f241ec9b513d6266c10c883c939f22bc2e188f8907b134c266847300020dd41b1836b0b3217942f585f104c609144f889dd139e48bc4e5825107b220f24e5c001139608bc527522f800207d45d149cf800220bc0fa89c31396273c224825110e120be1ec882ea3e307d44134eb784a208bc41349eb899a134c4c191f105e211d44cd806913060b642b7922f13ba3c24349868d043201a44988eb713e247cc50a89eb147948be03489f123e6489e0fa89dca3e700045d151f18c8e15bc31151eb81a244824c2c0c3130928c6323836b06e20bf417d856f146136c6000864706c60dc42a38db122ed468e00f803b02ce01728c1c37f09c647c40c54b19863e2c6221dc411094a10ea0c3c0e9030d3956124824500d639528a7c36d06be0b324c2c203045a261211ac1b1046938060438e008ef7453c3bf83210ef5453e193832d10891a5e0038696a27b17ec8d44d9f9b3e2ab41fa8d48a1f70c7414083b6a08303fc8204f9d866a3e72866c28d076d40e62298bfca0630a1c1da4fc786fe484a7d9c3a702620cd47d94fc5815e421a7dcc2931d753eb61cc90389e273c4c5fd4f739ee61b827c2c37b063e0eca7c0c4c5099a1492436c09b10d9102e205864d182d3df614880c8990f12845084ae595ca321c6804c8f874238f25d7c38920a921b64368bae990b022c1214c7f8cf21b84902466d8cda31fc100820303ea323a63fcc7f03ee32127a2c17502d211e2789c3fd15953a7e250850a9d2f0e2c5b04ce3846608b46714e0f80022e8c11789f0995b0dd46564e0d867230f263fcc7f03f232fa12cc38904b137be19c8e2a9b6348ec1664d559a3634141f58d0e9a7b12fc23e4d3b870e28a2294c52923312846508909099e70e247134975815e25d2670c0af22b5336e66d8ce11bb618c469a4ce18c5a18ec69e4cdb9a76378431a8dd893470d0c7e4498d84d626342ee89a28c172fac3058c0e995b00041224c4b9aaa35ec1f58db084b314fc12c8e2a978741dc7f64237870a08da5c9c00106ea0d8c1224b738912308a58fc39906fe383258cc96d1bde271255ac4e306fe4852544d13d01d23faa11cc48b047225b2523c455076522868ed86e08fef22843fb4a3f81ce058251cc4e70c12383a213d17d2062109a51bc41f163d28d619e806494530cc47c04a238c3a2dea50fcbe908a62fda458c653116128762298b92928325048044a17853a0cc41cf82fa94231b2c25b4a0788021b2433b4a05842e073a501c4cf0a4528064a58b5493ff080c0fa8ca88b47168c66b49f789fe11d24f9c3a31f8927be66d8c4b04662a2229fc3a11d3d06d629f81b493d708bc4a249e3845e487a4eac4bf0771274e60c897b87d62fb24bbc22d15691a0627b839b0d0125d61d48df292e717447da496f871a06ec87d8e1292cb0cd48f54963875206a24b0c3870789168e679845316e50ba61748f448b3f167c2d182668b6f14ac2db41d985ba09440ec4957807a11ba4a9c38b200d253680891a2923f247c605494b92962d442268c069297112c2248b5a883f252c58c841f1649252e211842117e924ee21e9037087d24a660c8bcb040e2f72450c203114124965ec863b1809247e60683ed17f524662758520922b24545e6820517852456101820117bd22863fb820519751fde68d820119c11f8636b850a8e871d0c4e981ff13d11d0e0fe820713a91cbe282864c8cb7010467d459585be26ba2bcc17500c1158672e8a3e8ab707f44c545578c5a18e4522846314710f1e324837506d6172c05e857904c10b1e2bc85d2839300f47c282ed019e07168ad90ba824f191c2be892881df033c161402b80563ee2034c51f00d103562b6859480d317c43264001824e155c1ba8363004200040349183039200bc0e7855101aa28a491a923301de018c068824881df00f401d897313b600e44a184cd06d60dc40268175078e280206ac55700d200bc0109183000200e401d803d024e03bc4ba80d100c6265c1b5837504c20fac1f489f7129a278c523824f02ea0352077d235147501a6093806914460004077804d0182049c0348e73246a287401d803d0072155c3248647099a13142698a3b1dc6152c1158537038a17542b082c70ab515862958f651d2d156e91a801481df049c0348e73246a28741b580010072155c323836306e2018c4d2817502e2152c1df82d10c1e12ac3288a3701de24d20e2c36b06ea09844a380bd07fa2902034c1270aae0dd41b1806900c603444cd81c507d6265c789854f049107160938001007200f401d80690aae018c068837506c607144bd8ee3124a09220e2c98b13360dac1ba82610c92191c266837109a607144a6893b0a9614dc2b7856d060a11f44ab88a112a507164cd80ef8c92191c4d2854b0a6e15b4077406986d6000401c84cd007606b401e81270c920dd43238371009a01a44a189db12e60714514854b0a6e09844f7856f049e0c1451a82df0e8602843fb41c5800200ec0938973007a276c01c8943009a155c266836b06e20f1c500817503890f1e0d6830703fe0b6c17d872f0142)))) (q (q (ReplayFast.packedGroup 6 0xb6e1f1853107e50b564928bfe859f033c86f42118042281200ac4351cf100464da8011002a0d8c1b59221133d0726069805c832b008c1e84015832a005400881c90c8e133426986f3141d072672e8195832a00542c18011136a00041b1836b06e21d0c10d81c9088a0b3491889871316264c4ad8e83055a0bf448b89ae83930dac1b882fb0002160c10d874306ea0d8c918899f12d2263c4c589931fbe17bc16d82430aae20aa0e2cff108e906560088a09136901a62df8edd087900564d28011136a00041b1836b06e20efc00a82cf1b62084200ac9b5002226940ca836b06c60efc000864906ea191c0e482d500d2193c2f58245002a14dc2c78303003a0bb200ac5d51cd605ac2c685730606018c00e80c1038a00520e4c9b500220dac1b183bf03920842158c6490a8a16d20e4c9b506d600441b183bf0c9e0ac42b7857303910ac64da8011032a0dac1b183bf0c9e17ac2f2864700020dd4122864906e214dc2c782b105f600f44e382671dee0bb60e2887a8563191c32485370b1e260c88581c986ea0dac2f282630bd601a40008363048a191c32482b10a6e16340e442b18bca01a41ba836b04c600041b185eb048a163c0e4c9f10b2a47ca0cac36b06c60efc00083750c8e131415591770392007c15882d5032a01a40b8864f0ca228c42f285eb1306098c12282ed06b2002400581111746431c027859486b307240b8801f0c92191c030858d0b1e14da176c01f007603640a78ef1022d0b561b58363077e0842158c00113d226ec15789fc84231334262864f0ca217c429041c9800207244de89cd056225720e4ca0d055e0acc4af41c58002155c4dd8911046627e20cac03d04263cb2093c5730426442a008c0110422269205ac05d003e0652008c0b5136a0b542b08011131e13342698ff1024e07140b481752471049e2ea909b024d07161ba836b0ac2098c0e2803f23d600044c5890b130e24d448e8984838b00fc7d541278bb617745258a4f07de153c50d40b5824e26bc4da82d5024e263c008855b13360fb40e283eb0c8e0bb431286270a5602d42339233039248dc01d81690046017205ac37506d6098c26684d3035211d484d851f0baa17bc32883ad02ea26ac4c586910aae034478b80b507fa24fa176c9b505aa263c008855b06b20d8c918909b0a3e19446f48b61066e26d42f78363098a018c06881930aae1eb44188779190e20a20e2c647099a134c2f4909b149a38bc7608f42824f26d416a898f06b200441ba836b024e071417683c70bd2098c517825110ed0f1e84d8633144d0bb600089c1045e28ac2f785ba838b186c4c782d5136a133426983ed038a072484d851f02ea0bb20e4c001138608bc0e4435986c632b423185ef213648ca176c5ef0966155c23e803b23d507265249232838b0fac4da82d5131e0044093855b0b0a18b4918909b0a3e17a432883ad0d2229441ac8a1a824f276c1f683eb13be27641ac89e680230b544da8127041e00440318175135e18cc4d0401186e2083c4ab84d305da038c01e81c9024e19241ba84d7099a0dac0678011001e014c0e283c7133a11f4919851f09650f1e13381e71f95071601e837506d60712176c03d041e0dd41b582ed02d23e4c4f290bb19c2018a0e4c20f12ae00f41ba84d706d60dc4269802316d207240088f7886b3191c2a9843285ab263c1e380231d5e08441e3846306ea13341b58359007a00ec01c89dd035a098416a8947049e16f439c80a10fdd0b5641e803f007a27740fa837506d600e413084cd0076118c269804f05aa16f423a8827105e093c4a142d5809a013c1ba803d06d600e4130803b0046118c000864906c60dc478388390ba614ac2ba83d5060a10d416a834886b3084451d89b504220f1c231883d0abe249c0f9820f1262008c00084d913ba20e4324837506d614f41ac82610ba6241e29583d286b3030477d80230c9203342ab83d307a214ac21a89070d1e1a8c88d824d06b20a5a483cfa5036624ac159890690730dd41b585f504c628ec487890d019a20e2498c55f123d249e011806102ea247a2afc02308c60dd43238363099a0dac26284d3124e3e4c03081750a42269449889dd0abe09844878ec308ee38bc5b08650926313342698f1508ee3932493ca3b041e2774107802308c60dd41b5855f04c23d1c487c5f5121a243a48ec4d7099a1314269824f129d243e2de8a412456251a2afc37506d6197c2fa82630abe20e4486c5dd1479157e266836b019a157a41cc55710e6094452045bd9c1e28f22abc0010aae24344e44557845e08b4493446380020dd41b182431c1632b21e3c211134a118c4da83c7148220e491a86490aae290c2a685bc9073176c0008ba30406285400d837506c608ac1218e7f0d1e1a8c91a8967003a00fc0ba883900ba27740608251052d0f1e2f083c700020dd41b18e62878f243c1e3801d06e2134c066806b23a60172487c039078d20f60008986907300741b884d3041e255c01e8a131f26038c044455f80ba46e47674463932e28f441e88390abe48d44b38463148920f61088a3a907300041ba8363048a48d44b38ba31c1e006c1018e7f007e05d434585cf07ea247477b801d128e01847b5820f13b908464da80010c920dd43238363107215cc10885370b3224c42a485f1048a20f450a8a3d07ea3bdc48e490d8462) (q (ReplayFast.packedGroup 6 0x2dec2248b768af3034400e80391d7e26dc8f540ef842e03ba2b1c18d031e0d6c29ec4bf035114ee28290f888cb13b482e43c78c3a004a1d5c3ab1779077619689f483b710442528476836b06fc83a40d592721f6a049c0210435004e5e9801301aa30ac0498bf707d6301c01f83ef036a3082009c0d51856024c5fb8c1507d6301c7a58c33078e00fc1f78c2100262eac5e985db03b61a543778c3b23f230bc1fa8a73214208345df82510b89076e06a8c2b01262fdc1f58c0700262eac5e980211e9600fc1f78c2103b611945ad89c3177e15fc10682d7121626740308f9d13d23e0a0edc0d51856024c5fb83eb1eb6301a009c53d17ca024c5fb80d518560fac60383c707de3084009816b02e22d6c5938e910d16173c0ee81da8027024c5fb80d5185630541f58c07007e47ac5398bd301aa30ac0498bf707d6301c7a58c330a76176c009453d81aa30ac0498bf7182a0fac6038f4b186600fc1f78c210a7605d48f58bd314e6176c7f98bab00273e94009822d0d1e2efc351857f13c20b5c56b43cb93aa06a21e3c0d51856158c0ed41b5840606d40108baa858b05ac2ca40d581aa0f1c1e58bbe81ab0b145d5854b01aa3ebc60340d5858a2eac010854b182a03541678c3307fa2b5a162c2c5078f084c29e8a7301262fdc2b98c15078e0fd4617453d807a428460a43cb842e0f2a049c0930a7a30ac0168f5687970f2c5d5453d81263eec0498f5d186e18e461042c587962efa049c09317a5076e72e8bbe836b07cc1038578812714f40498ad7058a004c5df8c2b0046275c60381b5182a2f9410782ce812739cc5d58013177e0b146158b27002e024c126825318660b146158ea717ca16740dac3ed03b5024e01181b5012629ca2cece5d180d06d64c285dd1d5e30ba049c02300262efc1018e0b185e17740da822f0d1e1a8c14b80c11e2e284c2a980928af315e45f242c5858a14f67398baa858b0f2c1628bbe8797004c5e9409381262f920edcc211df6024e31d8c368027004c603809317ee1c04615853d1e96153c6198c2f0bb608bc2ce81db15ae3c0c34986ed0b5d076e0098c0701262fdc011890705ad024e0ed8ad7182a033c0ed8ad70036004c60381f51f623d2c61580931cfe1a2c2e789c316b60fbc7378c20812708ac116809314e5076e0098c07007e06bc0e981db14e600741e580c11cda30ac26c83ef18410f2e60a81db14e600cc127809b0796004c603803f03ea074c7a591eb01a230cc1328eff0d261a344a2822b012a0f343a390231eb5076e0198013180e07d4385868b0b9e3bfc7a58c32802727e42b5803703ea27f45fb801b07d2305461080131ea62f940ed86930d1a06d44a28fb5185e08ac61b85ed0b6e37ea0edc1db1ed607741268ad716b6280e01c8f3f1f5127f67ac89f9985615ac0fa81af03a60fac1f68c1517ee308400989f9004613644dc80390d162b5c2e78f6a93f330ac0d781d314e60fac1f68bf71842004c00e84d9121e45d47e184ef072210d41dc40138ad607d406880cf14e62b5c11680131ed6487c3498bf70d1a3d6473f8c2a93e3000c1f049eb8672189a2abc1a7034a12fc2ab414f800e000c0a748498302022470a45a190921ed443188610f02424436585a093d3087c4aa886893cf0e9410f82611c9e191c3248b931d5a16cc71847f78fee2e8a4f2c3211391277e1bf86b30d6a37b433c850f02b206224eecce3151508fe000823e89cf0dec58c418789ce061a4edc0ed1471150e0bf8e0885e70d941794433894a10ca1e0c389078110ee275843a8373150c0dc42118a9608424ecc3a523851fc61c787f085c70c6c17149cd8636434215ec0010579272e1cc90309393291c285498193022c341278cb893830e44642486d90da27024e3c0cd0485270e01a8eff18663be461349c195822b4c1288ac2937f0e0c49c49bd88523aaa4c3c585130d26ee25490f4935f178c13249ab8a3e2f524d0c16902ea11da4cfc4eb07a610ea4cdc4c71405249e1998926933307d41018cb2931f12248e4494f923213ac7ff493d927e29bc49e894f14bd262e27f847684ab09541298c80888b125c2224987876640bc321498384da06c4629409f89ee027a4c0c5c115ca094c1288ade92fb252c2d14969988607f4635496798ea07f4623495f98b633041168a9692bb0284063495b96ca2d8c63049578706467a4a7c22f14c5251e0b386129287434c1db493f927a2e9c1168bce927b08cc1188b9c92630d6c17d492b810a0234007492783be39ea492c07d00f61ef248ec2671332098248bd0b304cd24460008375195a090c2f0893c921f00240018090921b0494187861d073637fa0cec9bf0339242e106910a9213041c6f8483d89d201ec641483987b24012418cbe517ba18cc5ef482f87521c0a415ca07127120a627092148f5b048424591c88ef30ea405781a48e8703641dc45618752158239cc26f17711bce2a38e468abf0e2c2768fd90abe0ee22e9cdf3224e28822dec0770189168624589888b2b444c0038fa88abf48442af8eb28acb37b428742b18002263c65689870562080c4d245618a021c0c6fa81a8884f139c0768426847f08ec11f83768abf01ac0128df48ab737cc2abc35b0325118e02283e0888b137c285443389fe3d3a0ecc56503f607621e3c54512110d662f8859886071684176c06f07e5) (ReplayFast.packedGroup 6 0x1dd44018819064e03ac30482b89dbb0af412142e785ce3b72111c54522fd07d661981f504463d727b8c3a31d52422c1a483be83eb141420381f49c6f14bc71b41f59866088c031838916c242ec0fa41fb8bb630420fac09917922b2c5da824f108207ec0fa81fd17b62e8c606833f23093d7688c8ea900c53d46762892a844730cc1118389077e0e8c05d8505080e3c545654f3f837a4442796c4170c493c5e0dd914f1c253be62088a030eee01724dfc9bf119d3a6e11080749407008c00f843c8eef00ec01f901e8d2312843bb42f985f211d2124c2490aa216d2206ce5d1fe20c02111c505080e30cc20682231e7e0eec1a18f1718660cf41a1822b041e085434884bf1405281e74d8c0c9407026400e805d001600fc77c8f63002a3cb2348cc330686083c2ea801103e60e241d6822b0132007402e803f1df213bc5038bc917f62ed43488c10881b1414206822318660d0c1158a0301762f2456580990ffa3d4c1078215003a303402e85dd007e303c7058f2c9407088c61983bb0a0627cc50181a89e7f088c61983430a0a12d2796cbc915962ed45d18bfb243e2faa111c505080e088a78dc069087d088e61983bb0686088c78bd1570176140c893805c8447088c61983431df111a600084da844730cc1c4817d07760cf41a1850500223c6c277810b1d8a0ee40c985af010a101c619833d066e0e2478b91b504460fcc2348219123d3c6e61983430a0a101c3cd8c0a9e2f468c60a4f158142028c40041ad801a001c8d581ac9c83461c1244c67843e0e248138e40946f14ac633460389aa180a212ca37183e10945f649d393a62ff2766cecd1e2a36a42ed8db29e2b17642ee8daa9cd306047344f079fd2091a77ece4b1d9611e277cc0991ddf243c8904ee781461e1a2a8c2490aa2090a301c4d30c060dda5fbc22117ed3b7611185368df303ac24b86f90a1139f673e8c2c9d9f029473547f98142028c3fc41b997f21a340dc4ebf871a42b2024c41108e6012477e4eb7880e17da617c505185d3ab6149827b051a20fa755c39510193a9e2b884789d270a4c13d88b49d2312544e4479789c61e5a743c27b100139f61f58c089b73194461c4a0d8266140c5068eee8e9f0d1c3c78be68e370dfc3ed47138c6236e2383c7070e361c4c073874e8e230e648c7470f8e1e1c423aac32d0ea939ae27b91ca8b4b16944c2c07307e51e3e73589850f1d39ae4c28e6a9cf7051c09f800e9cf306ec6f34e6b865a0c843c4478f8f1e0c9c45c4e639dce2302730c58b0e6d382670490229c1f13047cd4e09a06e3bb26ffc6210c3e14da6d8ceb900e922f6189831f117919ae25b866b0195124e24984b699c70b6c26d4ce1898601d2656c21f195932ce00684191fdd14d629a83f31d2532b61c89102990b02146034c53843e384c028913b18a5320e37586bd231d301e09b8c068f371254250879a98eb457c46a4c53810a003a623c3f30a6a14c43124c3b80ba3ea401c81a6986f140c1d48df3035204f48594c338a0a1944617c407182d30ae2708de2984316c45c94c15807e11e2603c12d001d2fde0428075098616725f2c045001d2f4e23a8ff108ed2efe1c89040977b3fc477e4bb985d22b5c83182629287002c00181168df31be44eb46458142250a159c2b30c892eae2e18400973b0d0c61e46db874a4112353c29b061e1a9a1e5c3a9043e0e445ad83cb145e42cc36d91331be50f2e09480f10795054e01d815296f7243c67d4b779fca3e7a5bac4ab12312d960c8906706b643625b1c3cd07f12d6e1c891ba8cc3412426d409f89ee198404f4b2781fa02347e64b1986362dea56fc39511b12b5e3238e7c956b0e6440f456189da158232bc6570d15190e2c28642905713f4050882a95633f0c74386fe952f2fe428f8bec922f0e5c45740b3843e0e441d4817f212e430c89d906304ce245c05980b1219e13143f84797a3062ad406191cc8d531e5c2578bca83d3414c0f4804718dd0aee2c382bb064a1aa2539c3a9105e06a409490b2938716c44e14a5f873e0cdc7e44a518b8602947308e8c949f08b45d64a4d865a2722525d0630085254e3258952949311549094a47866245c2522c44d1a8906b6281908f0359290e1bd9212948306441ad908294630644833835d06b6021c0408a30947b01ac01c801d001d28ee3dc904f0ac7013470040ab8156421407e80f1049502ae0999083210a158c1b2835b01560ee48e38e009473106409e80f71e350ffe27a83fe9463437412586db0349155e2ab824b8156092a517c3a921660692515ca27074e13bc0d28df30276132c70087471441289e05590809443394c78f4a1b87160e8c2e9453d874614f47b141db89fe076a50ac01109b5284e1ef83e10a56000c1e94a0f891a302a506d22908e915861c88de5010a0ee4046856094130f4474e80031f31281e0be83b903263c9c2184a058a5a0fca4ffc02313fb00fc02e49f9800a0f4a4f8c9f107a1109e304842693eb189c1e349e18c9646624eec50109da14924ebc32302c91ff605180a10ff925a64ff896893ab098439549c3843e0d7415182451c46009e013800e936f1b2c4df499d8722022c7114985862a0c6c187878a8e8f38047b880748e172ac44ee46ef874a0cdc7a846ed889a11245ba45c5844a01d22d7c00f0222045c04291c08b3b0e440c9459596ea))) (q (q (ReplayFast.packedGroup 6 0x2d7402a86128fff1bac35e89c511dd1cbe2828651136226d4358872f0f070d345f3877b06470c8c587472f89ee469c7d78e950b82026c36f86c912211be63c1807107421be43978e48813f087c04f47838f0620923d0c38b24123b1470047838df201c427b8e950dbe1b8c6f686751d1e23741d08fc9060e0e2c52f8de90f063ba443488cf113612840d887a111ee16fc3d2c60917511e862778f6301ca05923c2c08b1db91e0e04582c88eeb1b7c3708ded0cf23a3c813477198fe401237cc7db104a01c427b84e10ba61b8433c900d0dbe37b474788dd148e233a2e9c4e11d3d125e069801d012d0b2610f8e751c2a15440008bb8846f127c28341fd9fda226a084c87b0f0620d437c888c813f0e2c04589c1204a3f32038c071013e04240fe807d0f0a22cc2d692050dc21b0c84641fd813e07f43a54109813e07f40188874813f138408481fd00e21dac04f82bf04e201f411b82c90d22140c50d914b0136031c33286c307f616b43d0849711e90b2603e8271014641ca11bc1fd00e21dac15f82c909421e8411b87708593138425b86e10cf241b43ed42bf8062226a038c071116d06b603e87a480e307f408487ff00e206b415f850314361e6a15fc4f51d2a1b7c6f68e8d0d2106b61c58031211e0e8c281914b0352422c862877509820b22038c47f0ffe07f484785030212452c8ab83a3035a0e2c0be80310ba6436485e90c51f9a01c42628117057e3f223ffc1fd0d951dd66058c23176e2f2c2f4904e8d9700c404a8505080e3ffc53442f989ea1b2c74a41fd893e07f40848505212e0be43ba87ff0eea0e1c7ba84e11fc91ffe51a8afe8eeb1dd40cb84e119c90be60fe81091e5a0be41c38f7510491f062d990be85f33cb425b86e1104a0be48cd904083fb127c0fe88b68eeb12dc37186750ffe0e8c2819127035204f408e87751f9238043c383071c0e3f323bacf730f8107f6084909b214e07f417cc38b096e1b7c3648505104a0e8c2818a1b2296449c0d4813d096a026c70083ff1222064c1eb85c120d6130417c41fd82122b8484d90a70eea20941d189f31bd6414c43480cf206217940fe4775896e1b843d18c8707121dd41d1850313e606a409e8f7100aa092a853c4e1032e3cb4672cce50f0d42563d1909511b9426e24f9097a11622dc847c8251e5b3cb425b50418f46321e33c87db1fda321c43e4f739ee61e1257fcc2300ca12d47d1834895c31cbc820425595fe0954570825115b540c65e48c1104a22ed23bad0310ee942062d687f2a0d72f2c5db904f84a23072820c505080a305a818c7ab14222012813c7cd1fda221217cc2f908e528fe1938a3ea00b1fd47f687aa9fcb3f943c34fff924a1c7403f87409fd309c413f88989fcb33943e18d3b1ee7284444f4ce5914642544004aff99ca328c1278afe9def055c7b94b2d9e2a2cb247ec18111f915e62bc8ef693bf138c4ef4f5187223d425dfc341177d3aae1cc8eaa9f9700c447d4faf843e2552493c3a5124d3e660608f989f570cf42df4edd9c56087c1d08e1507123b720cec399033908e627d82389f4b0e5c3a64f9f86fa29327cdc37f149b12845264f9389c60dfc4e44109821222da787c28f214d3b661bf851102ae2712084c4e11e1e042476c88249e1f1384787810920d61434796c6df1bda3a32787c10910293b6605291cc9d9f0e747674923872a248a619c37d21f904264778ed91866422c58381090f46138427a850d0dd61af47c288ce9db322dc3d183970fb6396e1bf8e5589420cb49004e4b84ea429a51cc39704de0ed245fc37d24251ce63e88fed1111156e07488be8aaf0df439c41098a0628e408480870102092c84781a68213140c51c81090aae423c125855a82130e3c084818c99c347b48f788a88ab737cc1b38ce10ab5156610a8558991f086c010805c83af087c0eb4295843e0a5486442bd857a45c2617c26b1f263852596c74d014a1ca2572c57108e528660108a18806300c43b54a4b9a5236fa50cc01f229e44e20fecc0d176a07f45e442c99c960b22503c389207d270e30f91a8930339cc5128244926f26045724031806230ba173c61f0c420b9a497cf2d08f115764dc855d04a22862488c4f508011afe1cf8ad68a530e2429442e5855e2cb20fac34f033d075e0f289c3126e0dda018c1f503ae30cc6f7803083af30cc0fa8f990062413475483a1043e0e24282905503ae46dc7508c6700863c3c154852f1c660a560e785e10489075e1c490551d92443429f4031986607d41d0821f071214147cc80311c56422c6f483370e5e075c8db8ea11222319c76c8bb90086004c2d985e90bca3e7c50341d79d9214fc1728f0e806330cc0fa8f990742087c1c485051c561afc3268031057a430c84b8a4b1ce900c62ea8e2b0742087c1268389075a08ac1a481f3125e46dc750891106ee396c8da80131f36082c64785e10bd239545e48b53176a00c414a82df03ad3e6e10f8e7520ea1784021492f843e0e24764853f0bc2082c12246bf83ea30cc10f8c370e5e44e428183a1035204f44f986bf1c56087c1c483ad069239542f0892f191d3c3e78785c90c993c3e1d0821f07123c3c1bb85cb0bc22e4a72dc0411cb53e6613589051f2716ac854492f8baa087c126822b03e6082c83a85ef144a2f245d1892f17d5270e15281e713853d7630488188573) (ReplayFast.packedGroup 6 0x1af429e88611c963c3c45781af11f114f604583330376384c8a78221009e4352288c917156a02bc0dc41fd9f0a1aec36b8e9482b70514038815b11f625ac370867921d61f6a0adc7db028a01c40ad851109c213cc245850b0dc219e40fe45118fae224c27a8fed0cf21b842e9415b89c2056c47d84f30916142c36f86eb1bda1aac35e896d0a2214f438e87ab0f861f3410f83a9015e0c4c1ca812304c245ec0e990468a7b0dfc29e839511b914f628586eb0d7a0ecc18988dc8a2313cc245850b0dbe1aac1cb851106a20dfc17187cc8a230e5c526415b8a7a14440ad45439c2a1ac2288c4e109e6122c28586df1bda25b4288829d075a141441288b721ee150a288c29d0a161bac35e8e4b072e1f6c28586e10cf20e341bf85111392039418382cd037621a20adc29d0eca1f5c0ad881f0aa222bc2a180af13cd15461cb8e5a8a7b14f4270855109e6122c28586e10cf21c6436f8ded12da0eb4282876b0ca220940578faf0e2e168238cc89f21221f0a38bc1f30f05154627088c90fae0be4806453d89c20e5c29e84f30916142c37586bd1f0a3e6c3e4453d9192255c3eb450986524332198c36d06be0b42136c1bb1ce90516038814511f6122c282865104d90b7e734811684db12cc611414584da01c40a288fb00e2138416f431b8c3a214216fc551091613cc28586e30cea0b7c52f886885bf0cbc29e82de857f23ec4fa8758828b05143ed8c7f03f9051615f84e10ed63f2c24584f30a121b8c32e86750dca1a6c37086790dbe1aac1c485050c9a1c5c51a8a290e3221a43ec81450f990afe270876b1f96122c27985090dc619d437086790dbe1aac03887170662189c38c87cd024618744e6831b01ca1c8415f88688e4328d419e8d210bde3afa38cc939069e0d4417188dc86631dac7e584e1091613cc28486e10cf21c5c1c480710a0a0cc4523829d116e1c6443481bb059a039489a87da8e330cbc13b84b319791c5e4df87da8a7b05940b180e5023a14f211ac28504691a6605786988df3425441246cb8e32069a34cc3a71be6069425f86988d4302bc8b087788d33289c515813b1c021ba400f818e89430e9c34c8df284db1284038826d0d4223ba354c627078f0f1c46a46a18d4225d43bc84bf1ec6390c06c803b1c011a861d08fc9060e13848fa88fb0916142c371867505bf2094090816284db23bc250807105be1a8447d88b70aa2141452f8a2710d21e8444d826d0d511a861d1808b1fa63f3425f914b0d3306a4053801f1be90b7e16f88fa8d23187440642df89c2209416f88b68cef048c090880c894301c4250865391f6154631380130a07187446e44a18fb623bc6f484f5145a233a16fc39d0f59056e1bf84e309ee0e640ad850b13923bdc8e442bf862e058a0a2c31b09420a442c3915304120b7c0b14109850a23fa038c7a30a0601c432980310212051415f837d0c250afe32982be828b13840a2809b1bc61b94334889b050e42da281c0710ca600c433b87410eb20df42a840718d2219dc329810900e200c4281869911de0ea450d8fc903521e6c183811d096e1b9437186690cea1dac0b088f720e203ac4349109119d1a661d4888509420c6c0d484b7023a44a437146918ca61b2a2b2c5a50aca0fca33bd08b0211194e084850312ea01c2309c4f51d2a23743758395062642d22a8c3951ca908fe14281b118a10776143837d1051042608487a2831317248b24109847e0424412415d874a3ac2084c50502ba04240ee803109c219442508c2303123e8c25a41898dd61af40c488ee821315440ee86df1bda13dc747815d0062237430986e50cd2138452f8de9021241c4434461389de1284371867514be37a47b188cf01ca275c434455182ba1daa15cc71700fe1c820eec1dd047f174c27b823e83bb057401886e10cf2401437586bd0dc219e436f8ded02ba00c415c83990a1e3b6438e81dd0f790ae60ae82b90dc219e401887388573057427b86e100621dd46f48c868533087c4e0423f8d2212da0d7c3a502fa0e4410f808b1c46154456b85b120c643920aec15d1049042e1d2817d0722087c04589c11c4606e40d78001047e02a405686b105320a8c007810b057115961138262869702a4056800e8647077c34c895483af00040eb418987323e1427b8f9f10f905760ae84f7031201c443a839909ee138474a86df1bda067c04d81b9149a07d61be889a83730e940be8391043e022c4ce8ad70aa224720aec6f911dd056e1bf815d13be271433b815b0ac90576288837f13be05744e24189831222cc3b84189831221ec412418980e21be40c488250a0a194c28290f713621ac427081b917ce0c8c3bd89e90c26026c1a988ee837313dc183834d1f5e026c39786df0ffe37b40fa4189904a06e40c486a083730d2c0c480710a0a1be406088b30ca22f9c3a781b9100d22ce0c4887b89ee21d639786df1bda3a3c46e472f89ee3a521a5c07103121be41a58347060e141406081b90d4220343d587f512462052350c4f70eea3a520dcc65117aa0aac0f985d5049a08ac10f81bb071a0a5c73c8bad144a06e43504189904a01c437c872f10ea14143288be7094213dc270850b0dbe1b846f686790fb6473c0c48fed02ae143c445487580e21be439783070942138427b850b0dd61af437086790fb6473c7f689c51115184e0ae815b1652)) (q (ReplayFast.packedGroup 6 0x6b43288a748e7f13dc28586eb0d7a1cfc8ae83b69053028473547ff89c213dc28586df1bda1cfc63a875c8e7f13dc28586eb0d7a0e644e490cd0e7d0496092819c8fe30df441a47d9a2e21942079c29d026a03cc07bc18301ed12ce35584b3028b1de409781291f8a02bc1d4805300b20512259c7d907521aac259838f0322420c47d85050ca22dcc8418505095912ce1d486ab09660a740988fb3066a04d476b81e7210637f484384c9016203cc0718a2f00423c3416944b387521aac84184b311f51f661d48e250d5512ce31380130c3a1f3425987588f87004c5a9845317f51eb68858264838f3a848de410f821e071c8e2479d9f161b823cacda7171e112c6bd47939cca3ce23c8c5dd10651e2601091d8838307048824145828a456a3c3cb8f1a46055c59f4783866645422bbce4d0aee09923c0cd5908a62e023bec92f08e915de1308e331c6215dc7bd477b824a2e52384cee70e111dd6092898e8ee342ac6f686df201d0b7616e88da8e5f22dc39788248edf41f47f644a180a612823a7c5c310451cbe2708ece8e33138438c87219d9e22da38ec97100e11c660ea88248e2f041c25390f08df3138c3d446d181a600e403046cf80a6003a34fca3b00e1167614e838f01fe167208dc12502351a0619a81390c420c042bf84788a77049434041d58a76075434f889f228a22a234fc1d50d3d1b2e299917883ab075446746c581263ea20f4d157241d07560ea853b03d11ab630e8758896713cc244907f0d7d07a68a288ee83ab14ec0598795074637ac28287811bd21e440f481d500e21e7431384890c3a12cc657453b8a76233a2d0c6270026228c30e88ae8a7714ec35586ad0b42194a281c50311f51afe449861d11091ab61d3829d066a01644a446ab81661e8a352c5c31205168602985a08d4341dc875453b8a7622da34fc0b30f0d1a6624488fa8a771dac13d83ad0a751a0e3ed889b21121daa33ec90d0d5a1902321c38b1dd108d6029816f1ef1062e11a867d0315074e0e9903a8c270d9c1b6833b05f5174e2958e312191168684287b90495167602c9168895f129c20884ae8aaf06e41f1455186ba24c229ec2a301ea40ca288c055001d14262c38325197e3f7462442b793b61b4415b44f1891a190a262c48d130d0c8e1d28322860b1a7c18244af941a4212245c3350915063e10f84ae81fb03f40c742b787060ada257cfc5075201643504445a31a11147d744a1809a003a245c29d22e5111605680a900ae003a0d0c683034103ce0798103001d109e2538f4e87f7103c24284268387070c00743b389ca2d8a164c3210aad010e617821f07420e2416486bf16f6010c4ec85c918410d46325919a86230cdc61e42e385c60c4473842e38efa0c743c44299a36e483a11cc23907bd09b67648043236e319a134c4e90b5a01fc7f686c507f509660098e1d183e18cc614423988c606e20fecb1508422f2a0fac76f0f2603b43c541b98aee397413241af84b23b220adc92b1bc905461c6826c82370e6c30e811a828b0894007413b866644aa086c34f127103de112815c81670514196814501ee01c447d896b0dd61af405983b702170a1c44d40b3828a03dc03888fb0916138411c815b0216043409d8151065a02cc7dc890282a323ec2458505029a20340918fa3095e2d5209dc96b0dd61af44678a4311b9043647d896b0dd61af436f86ab09c20cb4583848b09e60edc4e4827b06a20b8c451410b828a03dc03888fb12d61bac35e85090dbe1b2408588691f5e469c04d85c11221042e0a2832d028a01c407b88fb12d61bac35e83b704f622da07bc15b028a1384038810b01ee054408684f30916142c36f86e30dd637b433a86bd12da04ec0d781b90e8230cc3ac41b98752122c05781a51be6047425f909901ca0cb40b041af8fea30cc406413b89e6122c28586eb0d7a2c1c0d78313027506be4428a39114504ee279848b03ea2722086c76511b2224c189837d027613d4086415182a2184a09dcadf11b20ecc35986bb1bda1b5c4c8881f12ea13c474a40f789c204ec0d780f711f61d64279848b0626142c4e486df06a21aac17140f78722022c47d848b0df244947e9818d097e03dc12586ca827706bc45e813a835f0e4c1ca8b071d561d6410f80af0d42098410682988277138447d84f3091627241bd88ce8217056c0a284e100e2042c0d781b903fa13cc245850b0dbe37b44b6876b027620920fec765112613d40fe813b815e25d45138779097e132c09d87470fe107f61be84e1156a29320dcc10b09c206e4279848b0a161bac35e88b71472226a0dcc4e11126245c27a8f9e835f01c40a2815b0216138447d84f30916142c36f86eb1bda1af44b6876b035e1a6441241af916e0e5c51c8f8510f904361be84e1122e2932085c4e107220434279848b0a161b7c37086eb1bda1a9436786bd12da06bc08587291f461d8c0dc87371c963c3c3a680b30ed106e614e833303760b341349008821714f40fe810b037107f60458391224a16740c68a27098a03dc75c8a328373200472587ec835f043427084f30916142c36f8ded12da06bc3b581b9015e20920d7c10d09c213cc245850b0dbe37b44b686eb0d7a06bc3a98fa51f0906be0d78f85072e22da0d7c08b072220142ce818d097e1282086c765011613d428881fd1192043447884450dd6) (ReplayFast.packedGroup 6 0x2bc3ed866b11ed03f647b816d11b9029e0538824810f0514445849f010e03f425b86e50cd201f405080c481fb029c0a28812810f021c0a2875e810f127c07e81dd02023c7c0438e09014e051407e81dd02023c7c409826f078507760a280a7023614148f3881309ee142c37086c311c2230420e83cd0c1216fc1fc83f7046619446b68ebd18f905b6304830f0cf905160ee816d09c213dc1408711028909be17c856283bb137c0b6c26f09ee13840b6811b07660772140c48b0d7507760ee875284df05b4053811b100a1ca4143807d23621ae433480ca82db143c07e811b02da09bc02c84f709c20df418484a705020b2442e428189c20df4140921484df13841cc84f706fa0c74423832b094e231424a83531d12272404d826f060e0c5445b915111750cae08e8139033a0c5445d431d89ee0df4140832b1d12067424a811d094e2312184c11d0272067418e8309109d05b607e850f014e046c401837d064214f40b684a7103216fc3048be30676202c9098455092505b609681371c02419c40c85bf0e4a18245f1816d183d129e08084a70822064478f817706ba020402682348a7b1fac87d86bb0dae30aa164c399059100a608090231e3e00a4704448989e612221d8c3950761143e47d80a7104a47d408d84e107320df4467848989122792092c8cf024a237200cc0190cae1c32283c35b232d0e761ce88a8863336a46a583f5155d0be6095853c859313dc2d440fd81fa0be439c40fd8592141c18c849f01f90c6608d831910f9141e16484e10a1e13dc1d9c3b30a190b2605386f9059213d428686e123b61fd207ec39909ee03f226fc0a70fe90496184812487670e6464142c9814e1eaa055c11903023cf2053c0a7059223ec0558a410766141c27a84df0f79141e83d87da8593226c16480ab0766419c0c8807706f23e1c27984e111de0a1c2868e8b0dca0e5433480c70136421c46e43b3814e1daa164c4f3014e0b241d984df89c6046c3a0887d090326dc28643b38f7a0b2627987db09c62f0a0a2c11b10f904a668e822f1975029e05584af0252051405388d8828b051409480ab0592029e8438a270262029c29e86ce8593138c44288a123f904a609480ab095e23ea0a2c0ab14621f6a094c2d9088e27d207ec3211f2502ae47b80fd01563aa447740ab815623ec2798481025104be27988dd09661bec1e4412989be141c370876b11361b0c03e83b281fb0eb408d8505015e16fc3288609187102be08d88ce815723dc08d85bf0156051407e80af03aa046c44d88ef0c120e2c7138ee9130621a2055c8f7113604a40a280af03aa02ac27a91e509be0b22094c14501fb22dc057c9750ef202bc25f84cb025e04a4700874701fa003a259c6090965051634c8641028a41ec44741458c8205143b146998faa19063ed8145023619048be875313da21f2341c33b20c9051647b814503aa1f6c335d17d0c8319e437084928b530c84748450f82361f2225cc61d0f990b2628386eb0d7a0b22259c30f0c810ade14d830f056d12b67bd85a8876b19347fb411b85561c6439a86ab095a25c43ed811b0633127c27184f70edd046e1da871f0d5612b44b883190966046a1dac71f02361aac2568717113612cc1cc83b523b61ad21dac3b505023f1c42744b380b21aaa1e1c8e70ee2234a18cc3c3063247f444843198dd61af48ea832b1069046e33588fb201e046c287866b11f61aac2568107063212cc36f86eb1bda1af4855888313961d5a08dc50f0cd623ec35584ad020e0c642598f870d061a7c25c88d30d32046a34fd1fd11f51a0e287866b11f61aac2568107063212cc7c3873a8cd712b438e850f89c2143c27b850c8a1f1b8433c868289670e3c1a0850f00023dfa256c4b3095a2092287c341071e0a748c680f7026a43b400744ad8d56143c256859d1c0a137402c866b07321a7c39f88d723fa1bac35e8883076a0a04427473f87321aac70284dd09ee1dd434f86ab1c0a137428686eb0d7a22fc448466b8d56143c256859d1c0a137482684f70cd6237c473850b0e771b7c6f6873a8cd71aac2878a3b095b0c64884866b0a0a1a6432884ad184519ae270849f0632226c39f837d09ee142c74482870d5619ac1be8a490eb11cfe18c91090eba1aac335850f21c2442424f84f70a161b7c6f68c748e7742ac469459d866a1672335c3a50cd5143e44d850f0e6b12cc412450f893e477439a84f70a161bac35e86df1bda1aac82687d106fa3a241a9850f0502026c08e87b30f06484c3e54735a3ba127c38f84f70a160e1436f8ded1d120d4c28782810136047452488dd0f0621a238fc6ab209a23ba335c1df12c9122e36b850c8787138c3dd4319893e1c7c18c83c30eb90c6638f86ab0cd61cd424583c311a6215c18c87fe8e6b1c7c33584f70e6a0f0e1d086ab067e0e1c28287d907851cd63e8907f111119ae38f84b30e6a1aac07f87eb0fe6204c1418fcd00ee19aa39ac4b30f521fcc27a907e8e3f127c38f873b09c21cd238fc49f0e761c7c355880721c21cfc744832b0fe1201e146828710691f863288d2c8e771aac38f80ff071e0eb4259873b1d760c1c403829d22d11c7e24f871e8d671acc6f690e68e3f21448ff871f0e6b1cfc19587348e3f0eb4259873b0e3e0cac1db86bb21b61f82428cfad075a214243aca0300bd21462598505012a))))) (q (q (q (ReplayFast.packedGroup 6 0xb041bb41d78742180c719864d1c5e262a098c125026e408474b839120aa0e8410f8b2700e223ec754817d09520044326837703aa04c415441d58a5e14cc14a4137824a01c447d8137095213fc276905d0a46192c20441a190ba18244234137824a2c9c09b81a108163a5c71b805f03aa3d947808eb683ab0044092807111f63aa42058e97013604dc71b81e7034243fc1c8817d001646d40ea8f6507760ddc05d8f01080e17d4114809883ab2c9c74b8e37039e0e447e4836703ae07520f3c137024a2c9c0d08e9703d638dc0e78f6502ea0756018866d10c5068603888fb024a2c9c75489a306ca01440d0831c826f0494593807111f63aa40f3818d01e207540f3807111f604dc60a41e7824a2c9c03888fb1d52079c05d8bf7063a0d944d1805e83cf01c447d8391026e05c401f83b9098234f20ebc5eb1c81075600781a181762fda0c6cb5b07220ee40c68c851c1d05ce6148bf507de307a092c391024a064403888fb09fe13b4254852302e60ee482e85f10b7e05bc2cd4173824a13b403888fb09fe12a482f412f86f6182445688191d5638fa092c03107220644085c5bf119636e2038c07120c202ca038c071119d03f62808a7280e3042c7c380710166157c09280fd1049049680080e5071641547c389531bde240c43488f7025e226a085c1a1088e189c0ea8125016601c4223876b021612ac0c888dd104a0d6c1af861d105e1e4c41c410b91ba209447b83cb021605ca092c1d5034204920eac1a105f2111c0bd41a191de02cc8088825064213ec0d08e570ed6226c143864483430c842df88f70c1212145f18175183d067e30085c90c4505ee3138012824b0dec27d812482e712cc81782e682bb00c4431413180163a848ad412f8c12121415d411b83be4642038c0710166418446740f786b64312038c8b700e202cc07b811b072e0dec80884470c4e140444d88dd0c3a087414d84f916ca0aac2df88f7081e18242728a5314aa097208dc4ed20220e4472b83b9055616fc223862711ba23dc190861d090a18246e681731a7103de05980712022111c313855f078d035613f88ec816700c44804071916e01c43b5837b0642209413d8397075e1a7204dc0310ecd01c601884f9017623bc1c58f8700e2240441288f7165a192c0bd84e5081e25647eb865903422372038cf87017613e441288b7120623dc59680bd02f61a940384087806223aa038c40f09ca2eac4a884bc8063021c355809b09c203dc27980310e360352018c15d02361aac038904d0136087c01880b3075204bc35480f6825f0e345198131066a3ecc79b912a816702cc271815d0d5603dc279809b00e2413409787290d422052097c15d0d56026c08d8c2f0166138c0ae811b0d5601c48268505013603dc10f838d055643dc09786b10f2e07520aec15d119d0356043876b20ee03520aec49f02b9063e0a4877c82bb067c0ae80b301ee262437086790706021c06a876a82bb02cc50887a281671f6c043c0b30f4605740388087079620920aec15d09c2063a0e1c21f074a2b5c83181c283ab14ec46a41c3843e0e9456b8e3d03ce075c2d88244831f05ec07b88290142378c1ab8f950dbe1b2427986d5089e0ffa0aec19f0ed504be03887530e5205743b8875881ef021c04d8fca80e322dc059872f03aa01c407b84e1033e1dcc38a84f5090103de270819f0e5e07540438fcb09e6143437086790ed61f6c1c180d480e301c41ce87a280e31cbc0ea819f00e2138447d818f033e01c447d872f03aa23bc47b87a31d2e04ba079c38d066a03dc079829d1efe04d40e1432b86561c9a1cece57010d01c60388031010d09b610f826c87030d24032437d8ae60c021a9c4b90fad0cae05187fa831709fc1458291104d031e05080c71faa066a03fc38300fe16b40c5431d980e4164007430f83ea08dc2ad42f98c3a23520d2c3e11eaa01140d2423781ce03ac3e7419f81361aaa0c7c37b072e122204dc08705f2138c187821f031e13d418e920307422ebc11b86df1bda209446e839b033e026c887431d861e0be4271808709ea08dc18e86eb0d7a1b8433c801111de138c3df8fc700ee23742a188ce863b1bac35e8087031e23bc3888824861f0be418784e30e422092187c08705f20c74754830e863b141432882f9182e0c7424f84b70dd61af44778fc711b90c760679086861f0c7404d84e3061d0c761c483a3077e05a4637430f9bc61b7c36483ff06130f6447d42f9810e40a43ed42eb8a5614b476d40f3866a03ca057c009015d0b9e1bd83b0813f1e1404f42c98f361e62159c39907390ac64d4859c821f183408740b382aa02ca137c2eb05cd06060c08cb2815f00343a340a786c60ac2043c89b014e13dc0439079015e1daa0b6c70b174502be02c80870566046c7c180a7070a138c27b811b119e127c0b6850b0dc21b8c33c865d23f624fc05785eb04de162c43440af949e2f52043c087015e3e1c3ed42b3810e14141da88690a0a1664326858b18590a06067910e84df2e9415682b2815f02bc44d423386be400a0eec74f100105160a28c4d046229f20a2cc6d12ee33ba057c087028a02bc05384f702f63a5c1c5811b0b7e07741a189a320aa0e4c1c088dd11ee22dc187829b0c120f2410e8a0b0d5d07760438145015e046c2df864310d223dc0d887a482db13dc3ce850a828b) (q (ReplayFast.packedGroup 6 0x41140588e311e16024a04fc16114be027c059838b1bd23ba44a9815d0b76226c434826d047d05861d082031c9100c605983cb120600c44a987da80633ff44128de900620cdc19c83cb10d209d4205841d119e240c1d089e104ba192c7c18379203a11fc18380e702c222440d8846f162105860908fe102c2226c1aa867303620ad220ec03106721e8a205c18520363bc42df81150f46102c46688c50c9644fa205c0e7164a1824594864b11e910162028e3d1c5a38c48c08b9a880b087c05382e8879700c419c87a300620cdc2c285d50b3210141e5840a881f039c07488c4881700c419b85d50b323032202c4a3183109d601d82748307060c05b849687ff10bc12c43058d963bd213ac031067237a482580ad060900c60328031040702cc3258902806337a401886ef1c56057444d886903620a14284415d9bd2233a018c03100c9042e085916a806337a41d28eb506ba0bf41c481df1f060ffc018864b02ba09d4716820284eb3ad41c480310c9609d20aec3a505fa077c4344031874a3ad41ae82fd03be00c40ae420384061014628820718e51016102820119ed00c66f483a51d6a0d7417e838903be102c1ff82ff0b323e0c0188203080a103a205ceb5071237a41d2835d05fa077c7c185e50815080e6608d2f0406316a207cba304020cbc661816b0f45102e0ae8915174a3d845cf43ff8bc216ea182c3a5060900b6016899e861f159c79d4237861e08dc3e2402d887600b46f843f9954635fc1fa8d4087ef44847c643f19af236bc1f58d52852b3d242914141852a0504598815716fd05061f5814102ae2e120eec095022a1e3c1a38b2b150e249438340df894a10cc06f901e814b077405288408797147c61643c9984e1c0460143ab875623b21e3c4c11f1d0f0e64b8caf08a62db21dac2e306161e2a1d9c6ed1a2d0ec6224844b172d0ebe22f90ca8757170c454439d81ee21621cbc439026d0e3e2618f66849303dc73142219c1e4172095c12b0755020e110808300ea0fc41244381843e03440678e230486079c1c04383809a014c06880cf1b6212820a4c41102921bc472c8181087a14b41e9438184ca28dc485437b8822106408b43579b2217746c5432185f223a218ec5dd1a010b9e4b083808583128c88b42bb88da311c26d42b786fe19ea154c3f5156d0a9609680f520ad0a565c68d1b02ae2cea13ac89b04db16b448140b786de060c0bf8039016d0976325900680030dc400082cc8387157c0594087810e070a07fc29d00e203fc1c78fa311f63dfc86b8139243a0c02043c32d010d08f63f18ef4846b05a411a421d9832112c5ff41f98abe0632018c0311129070e018879e837b38dc71d41b58fc637ea09dc13b036a06f40fc8b790896344a0decc8908962daa0dacd2503f2323209dcc57047a3152058c0a90439022e04591a7016206d405891a72366022c05891a703ce070c7d7865f06ba077c09d844506763b5c362891e82773ebc10f91a7011602c40f3813b048e06f4054835d03be0e9410a8ed705fa087673d8c44837b0e94821805c8277469c04580b1037a04ea0e1c0b11f5e033c20441b58ada088c2c8414196760fac599413ba366091a058d1a7016217842f18c168163022c0a08faf234e022c0979063074a0a94123813b00120034058821703be44f44e18ed7029605ac2cd413b8116091c10b808b048e06f41d28e15043e469c097906315ae0e241528faf03be06d476b813b00b2033c3d185f91ce6194410e851b038508761d2808b1c2a087c8d3812f20c62b5c1c489a70b8e17e432882471ce6077c8d481791f5e16942ff85150387128c6cf41b58116050610a82468277050470c412f8b6646ba045cfaf00d609740be8391011608740da81c281170974656808b1f5e01ac09781410cb504be0ef83a50276097452f808b04ea23ec09787a304da158446788ef09ce2092136c03104d909d6845825d1f5e022c8b3426d9162026a12ecfaf045301ac066919c843b16ac2d9826b0385079e10f91ad1c45075e5aa81c71599067648790a0831b13b4702802882f3191c324853682e709e413a875a825f04945df829f18a5042e4af822f046229da07bc8fb0062240407b85d5119e04bc80885010fb6193c7fd810a825f03dc467832106f604bc3ed4131929640e4009412f82f21754412864f073213ec37b89b309d213140ce86b508a2196207bc8fb0062240446780f70fb5042e46e82b711ed03de481840307f623dc2558a0e8053049403888fb005213b4085908501ee420a085c02909da01c447d84a9021616fc01484ed00e223ec82e84a909fe148c09885e90be204940eb81e702e6398c2cd818d060e05bc13d82870dfe0ee4283812f10d505ce014807111f613fc2548131156216fc276905d0a4617c40b941e7805201c447d84ff095204c455885bf09da417429185f10ea205ca0ebc02900e223ec27f84a9026216fc276852320ba17c4092859b09da01c447d905d02de0cec37f9175214107567ae8802831b2f2c31c8bcc826304c40144137826e292c6948d310c6e375a09bc6070db234a46e0863d1a6504c6276807111f6102482e410b9dda10448118a03206d00a603888fb005200c40854125824a2c9c03888fb1d520e440be8137043e0e8482a8e972042319c0428c07026209b40eb81d50bc238bc5c98245031a) (ReplayFast.packedGroup 6 0x38e28081a906ca3d7c02980cf04960f1c071421d843a2d5a158c99912cd0a9e7f889a0818f13f4063423785720a9a110c4a9044107d611b81f483cf42940f340df89fe037a06ec2b101b90bbe1d680f682e709dc0b9403380660c3a0fcc0c103f10b9e060818c80030d8c00040438062010a171c0730ac905e60bc90c085af0ca418f831310850af617183b50efd0a3e27686ff003e1ba2144c4eb03b610446f8857b087a0f8c001903684fb0a3c144827d104d0ae61d88b9108a63702098c13114010ad66cc8d83171611e422688fa854f2e246be844d1b1909be13787688543028405187de852b13fc14a4281a102208213ace7323d243cc216860d14060f4a136c28d04d909be2e1874c84db0a4413b88a6829700ec8898705029507ee60681fb179107f603980d2839307f45e241bb804200fc7ad81c904da0e340dd805f00c2034c3dc84030106003a0e4c51f09520722136c6f50a5600840e782151eb61c047f88de51ce609b429585330c2e04da136c4eb0822076c4a3843c84d3085c2cc425f9cfa2fe212dc3a52239095e2488a3e84870ea4732826904720b5c89b423782aa08da073c0e701d221e211ac6ad0ec908b64f7822d14f608bc553422d845a08c46324227a01a039c7f542258eaa1c3a105c4590976115a101c07317c9079e721802883c71f8c0d741cb80f6464a0dccbd50bba30b20d8d15721bd06be0d88dd9035e37820d8c1b10c5a18e46e841b19bb618bc6e141af8c66373a0d6c1ad0571064618b88b88307132c29141619f7a2b8a0a4c3d3242e0f4208dc3a5023505061478bcc82232b3456383ef159d03fe27686ff0772448401c81aa813f027c466408f81ce01e458a808f14c503ee1b6916281bb0cd407f40db83721bd2056c1610c960e841c4821f1c5602b406d82430416079c13140db80220e840b0864b071202b4715834301ba036c29785ab04d6087c1bb91bf0016044206ece2b015a087c1c482150489036e2da80cd0b3d02b610f80310742004406e904d015a443a024c0110092036c07d804f02232124715821f071206bc7f989c681f7036c008804901bb38ac10f803107420d248678edd2086022206dc04907120584325803107020e840248e29209a00445ba84cf035e02b602980cd18cd012605680db074201241af83bf00623e8c3d0804f069102b60568ef11eb6058432583a100920d7c1df80dd0a2a02b401880db044a03ec24b410f8cee3b1a07dc91304b6095c7788627044a089c1ba83730b0203ec1a5805506920a84087853681f713ac20a8fee81eb176460740dd815a0f1c2758ef100623ff406d8161074201241af83bf0c96037410c8239123d0376501814d069203ec1a585770b32247a06dc0ad074201241af83bf044a0db425580bf878e013411a40ad80920894113837506e613ac0b0851707e6136c20a84a109d601241b981610a2e0dd4113822507e6136c20882390062189c1d0864b0b76147c1af83bf1ffa053405685990692110406880bf238a10b449e89d31296224a05fc59907fd02b6275804906e6058428b8375044e08941f984db082a02a60278510809305841d08ffd006202a4056851f0a2e004405f87a30502442402480cf04c2083c30c404989d605346f881490d963c8402440bf80620e8402c8280815b02a427581610c960e8401880ad209a12ac1e3843f087a1b2c2a986111c66016486440ad9de202a427581610c960e847fe8031029a02b400380fb082a40cc1ae82a7077e0d2410782631c62184471a40ad9de200c405483a102c2192c05680bf036201541a540bf9ffa05343d180550696098413382131c9a38c41e981411aa902b605490010306058432580310742174c05682bd039502b67788031074205843258627015a034c3c9834b004616641f886bf0b7624f2056c031074202b4066915a81530e8482183a1006203d4795805509d602a41d0803101ea03741a580db221202fc0b0864b0b76033c0088ef106ee189c1de811104c6084c3058435072d044612f8e311e1604160e8821a81bb02fc7ed81610c9600c41d0826104ce456c06981e32212145c02a85cb0222037484940f581ea04141a5805922b502a61d08031004a02b43d08097001a02a48ad910900b20442056c3a1015a47dc1308fa307163f240c8904a82c301941d083c502c20d7c1a18031050201940b081750a4d058601883a105ce0f141af806504060582134ce6507c505861d08065078a0d7c01882e70362058410c820f04c6197c625425d881e08fe3ea80eb0f91058611f803107420b9c0b083c506be0d740328ffd07a23fd40a69033069606c211fc03107420154173416180620e841738e4912c2045427583c506be01940b085250407033c0d8416180620e8417383c506be01940b081b1841e09820b0c161019e149a0b0c513182d0576348881e816f18243e940b1822a10c47fc407f8a5e4892018c0b3006230f405880b3006230f4715807f02ba37a47c1889710ca06c41928b9e813f182447a4031816600c41d082ef013e0e244f08e3d0a7e311471880b704dd027e44d815d1bd202cc19b807f1f0621a40d889030c962eb203fc09f00fe38ac3ed8269113501fe04f803105de0cdc2ea815d074237a43ed886909d201fc44d83890a7e02dc20240b180620e840ef8337231640fc78c835f12aa))) (q (ReplayFast.packedGroup 6 0x1ae6e083eb1ab100e601c8289016500e60d280c1210a455c01c805f016601ac0fc89bb02660694808908500723bf406a822106f217c410d82cb0b35080e101828704f621ba101c88704e222920fcc34100d101ae0bf80b30a0204cc84281a5018246ac841836b22ae080c0fc8229023226ec034821900d60f4449283ca851340440d282778c4e1684009827b064101ae841908522ae46ac1ad836700d628f4751420389d6104480f820309b501ae841836b06ce421409984a90a0200e44dd800f00d601cc7098377095e02aa06ac1a504ee3a4c06a88a882e70304756817284ef06941448fe9116a0a2c43b418b831609dc4398283107d09de138827710650a260d28cf30512210414888b4851309dc13f8866850b16840098277063506960d280b284f323ec313801306420a4c125c61d11b5069607e80570752420c80881a503d907260118374834b0ea484188fb1c4a14040fc81c9034a166410e821f1c560e24874898106e908762cc824b043a0a2c46687b107f60f64246885b09562ff210ec5991066161410e424b8b1608761ec8bfe83930ea405990112106072410e8c3d06a227ac47d801306360a0c35f421d839202cc1d49083202207b647d862700260c84146831a839302cc02b80fc8173100c2cc406b80d633ec61b80b882df008c91683d2828316540a08d1108a634aa0a0c44b0765038e07182b4826313b4038901911f5038e15c8a1d1b9901a6040833f02de02cc0b4817501c61664098814110d2162403481c91832126446341c9816602040718599026205044348589067e05bc0ba816900d216fc80081c90faa182424c8dbe839302cc04080e30b3204c40a088690b120cfc0b7817502d201a447b80ed09322d02034c4eb1be2104403481da8283038c433817502d202cc040833f01c604c40a084ff054e162c040833902ea05a4059833f01c604c40a08e450b320f1c208901b0b7e027c8e882b119f1050627f8599203e16fc04f88670b1630a2098c1750166020407189eb02d2484419c81410b0a162c098885e828302cc040814101c616640b48175062e166447c8861179a09e414288af015a224a0a0c08101c61664059816924220ce40ba88fb13d61234098823719da370472691d112d20c6a098c48d061e16142c5877b1099038e040833f02de02cc8008169067205d4325902d06f2038c29189eb09920d2c7b68f5b0c96149c0ce92111c3623ec2df813081c70204059817502d2192c1bc8f5b02de40048168527033a484470d833f067213ac47d85bf01c604c609885ed0bce049c108826512b6091c24685a3028a0f0c56e91f08263192c0d740e382ea05a404080b30c960de44f54081816605bc04083970102008c071805f007e05a40ba88fb076a04c2071c08101c602cc0ba816f08060a82040c24b01c607b4059816902ea05bc0e48081080608847ad8375047a0502040c16f02ea02cc0718081039313ac7b684c9078e10442918f5b0be20dd2040c24b01c607b404080b302d205d40b78289066a0ec41899019039241740ce85f10bde3e5c10e43b182de05d40f6824b05120cd4059816906ee0c4e47d8f5b0c4e04c2144c5bf02830c4c40d40e3816605a40ba816f01c616640f680b302d205d40b7830f164230641d88289091a20743f3814110210ec618783b1101e205c0a087e48763108c2108c290a822fba189c41f0849072605d872315860724195421d835a02541e541ed843a16641d880b302ea05bc0f682a1878e0d2a0f6c21d08120ec401182cf0a9e0a8404080b302ea05bc02680d1032a0f4c7398247127a0d24295855309a21054250831300ea07b48e28b9b05de20b21d8c3b1043a16621d8c2a102ea3d6c1ba42a1816605bc1cb817502d202cc1bb8221043a166427f816f06ea00fc7ef8ff11e8e397437a906f0a5623f41508053019e0e0c2ab886d0b6e07341d844059736209a150c175043a16641ba8e5d007e3d1c0cb8e1b23a2044406d82a086eb0dd45ff8c1907d22fba1ffcbeb07de302a1e5ca6b14da0fbc53243bd98462fe41f78c2c854321b45cd82a10e590ec65cd893d104d0db62f5860a843b08741b6816902ea0ec47ad8c59026108761b68f5b02d205d41d8821d02620dd401183b580fe0f4a1d8c8fb06db0db40cb80b302d205d40b7822106ee100c80c8e1b0be20e5c08880a10ebd0e5e011814886eb0dd41f683ef17d10dd64bd8bfc86db0dd47ad836d010205a40ba83970c4e01fc19a8f6505de23ec730821c872f05a40ba8381826223ea1bac36d016605a40ba822108061daa1b6c197016605a40ba816f01820db470d837506f340641bbc4c11c1e3fc44fb4375844217c41448195014204421b6c0c111f6065c0b481751eb6386c0508acd1592112c55e435580f6028406286630cca37b433c810d821a42e21a5c02307a20d26275893a86530fac6a8432598d6318c1f48c5e862f3d6c11b422189fe0f1c0e282208307130c0c1431386961712144c4ff0512407a187c58b0b0a1fa215cc44b08922e62136cccd19b20fa4676418d99960fb466340bf8f023502040c0b3031a05bc27683b906ba1bfc0ba80d1010202fa125c16f02ea05a405980e381c63d7c12590de82e70ae4136873102e61d12136c26d04fe20ea15cc85504da1da2125c16f02ea05a405980e30a0206a41d491571ebd) (q (ReplayFast.packedGroup 6 0x324462e89e315cd09b61fa8aaa84a301643d180d119a6351c128822f046229e2128c3d9112210ec446849b152d02766b683f5150629645548a9113c629fa04dc52b0dea027410c85450a8e163c04d82511b26359c1f48dc70a3e377a128c58f0a8a152410c809d042614ac37a809b04a209b4032851f04ae313c1378dc51b220fa46b2426d842608642a585490a8a033c068805900ca09e43d142518b1e15142a48219013a14ac37a809b04a2345468483e91a4e147c69b42518b1e1514109864f04da32dc67f824d04a23b4c6ee426d8a8a15242a582130a561bd40f98cb71ad2365463c826d1f9d09e628f893d179e128c6ab8c6d1afe2c1490f8caa8137026c02c90510caa021c69b427189461c22136c01b12e5096e0b586971f51095e1d083bf189e387a04ec58f0139092e28e8a14843b069428f8374841714ac502800907c501d619a829d00ea17141b3835f22d2059c8a140b7816e1f1a0fdcb0b1bba0ff46ca40f181e21bfa0fac1b11ab907c60ca8e51069507b60fa81151cc62cba0bcc24b11f1051e8718a94827f3eec0a483e681cf039c3de40dd8166037428c851b182d037605984eb032a02cc0f581ed016613ac06e829d098e12fc26083770e0204fc2398147229a0bdc310861f0de645bc0bc916c83db02cc254813906ed07ae1de851d038b0ffc6064147897e13040f540dd89da13bc0f680dd096a12fc260814705e207120a3c4ef09da37a406e84b50ca212fc260847708e6051c0f1ce6d03c60f8a0f6c4ed1bd2037404384ed09de37a406e82c9096a1f820f5cec108e5076e1ec83f883a319d412b41bd87b2123c10541b187de0fa46c441a597f62fac1f58c0c8323087c1d286b105bd0636136818b831a0fac1f78cd682e70d6c78e412d866e077c12d411b874a087c82140d7855a2cf204fc2bd013e212c1868844813f0c2c0c8409d81821022049cafb15fa0fb4579409181222bb457a83eb160502460488ae907de2bda048c3e907da2bba01ac03515662a941f48a9e806b00d454e83eb154500d61f683ef153100b654d8aaf07de2ab2013c0b30122009c0008035068600b404e8012805b2e740de83430c4e01447658e370e922e740609107012600b41ea8f4d06e900b6016890903a100d605980270686000401a80130c4e38dc8aa85fb1e423b7c2758411228e15bc083843d007339cc10d40358166009c5ce80910002030430d8039006a0d0c02884ff173a027c3f181f10aaa183c20b83e308e5027e2048ef0807323ec2d0827f049500d65ce8051036a39b42194027800200d4009809f004e01a403885930139009e048809f031602cc72b84eb071200d400080c1007213fc0ed8411025a01a41df836706d20dac01384da813f027c0594035816600d404fc069187900d604881eb01660004060818b1c6e3c1488a809f005a391c06b859b067e0eec01a8c3881af062c1c48069077d00b631384ff09d610440168f351725027e8518995131a20fa016c62708223fd472b84eb09fe136c016836506ce0eec152802787123cd47c4824500de243c013402d8c4e38dc7128edf005902460598067187a0004048859b013a06f4009409d9c422f8c31b8c1e812302cc0338c3d0742389400086cb1e4238e4038c013106218dc31a8c1880cf0d0c034403991f6189c009824b05220c6a01ac1a10522027a000c0b3000212ac2548175187a019428f803900ce01fc3138e471c7640fc6f4835d241605ac74e89fb006a1b9c0fd809e80cf00040ba801300ce12a42814039800205d461e84a911f600e40098067050a0c6c715829105061874440406796c20e7c1ae816b05fd00e60008175187a12a4060801911f6189c5b08de90712482c10e401980e223ea000c0c102e205ac0ba8019016612ac25482e70072000403387e30122286402f90df0012243c48280990a32144c04e81730f8214d4307409d8d6207b2048c0c10e5607b47868f9c80cf0304169833105864874033835b071a2752033d03d03d900e605982e70956006401c80c10b7e019c0488e1b15a9024606080c318260674538406783420a34731403597ea30141f58c28803302cc02b805102ea05ac0b880c1095612a417388fb0236069428c851f0a2606c47cc809d04e207cc13c8c3f07ca085c5d98b1b16a22f645338ba1006a035c0488067003109e653a8091234201bc6048e4d219611a426c409d9f3203041f58279018602745368b57134a02448d0845300de1984009409d818607cc0608c3f042e027452e8b4b16920254115921e813b0f742298013223e02745f08bb113c62e7a04ec0c3175a027459189e31625027606b80c100321c34033809d0d1646742e78fcf14c109e61f581f3157a2aec5628acf187e085c5608abf1eee174438641b180a2046c0d285130a3212a447d82e70956015c0b581b084e3030c56c41b181823e640ca8997158e2d3c0618a650122468403784db075e412450f41a582d6046c5a98099018212a447d82e70956015c02881f302ea05c41f081950122019c5fd83dd17b62c745f580d707d6006460682171745067e1ec8bfa8237067c01c816b09523cbc13c811b188a1a0a0cfc03902d605d42548f2f0ca6046c341819f13f500e606081a50166404401c84a9058a484413b403981aa02cc0d280c100723acc5ce81b080d701ac1f683e91ac1) (ReplayFast.packedGroup 6 0xee40598047010a0054015902b024a15841a680f90096391404f80a680970e4410f80d9074a39a4025808c81f3011c02580b3205604941c884ed03263d4425840d981660214815812500560d342b0804700963b5400a837106d63cdc17f809f13250236495808c809700f400a404781660e4427683b901660054815812501b2000c025804712860dec25289f681b302cc0ad80b3010a00548158125072205f4003800b083203e406c8117016613fc2be857f08f9045e0f780110321021600a8cad03c202cc815812500b9016e81a80b2802b02cc815812500c602cc656805b205604941c8821f09da483c02e826504c200fc1dc80b306ca002c6568085005640ac0928117002a129421584370f1e0d1c3138605023e00048318c4e823f086c0df90631bee09e206fc3eb170d027e04f82bc80b702cc06f856120560e44276819322ce099409c805b010a00ac092815f20ea085408f415f816646cc4d785e10a4d016e059839101be0214015902b024a15841a2805b007e047a09cc03f1d85047e3c780a681bf02cc04280df2056049427f811f003e0dec5e9411f81660e4481a40df816640ac09283910ac213b43a19122814f23ec0a6862702810216059839109da02141dc408d9bca02ca045c13b040a07dc5b74085811602cc042808d1bc90216059902b024a00ac1a680b3072213b40c9808502fa087c1d28ad72056049413182611bea0c0417d8371054606442d7804501be3d0a015c0b30722087c80089531c56047c52f80a7234a38c4799802b0489029e05989530722087c08f8a5f16ee3f6c0428e2b200205f40f282e91ca626b405381a0823f02cc2b08825016638ac8158125060e0e8480080e50f46087c46788dd023e0a6c0af82e10ce103ce2b981b2813b027461840ab800a000c00e8a20810316fc6094075893223da014cdad1aa20fbc6d1400f801e01d4079840704fe1932007c075002203cc09c84ff095214740cc8081081a177c80f89f7003e003c26880ab0052079c7068fc305120dd20ccc19900ea03cc28e84a909fe004409c8081001e033c029840d0bbe27dc2688419015602be05784a08513166419d8001020504b609680b283ab07543a88355016d03ce0798135895202ca081c0dd06fa1642079c0b30272088206ec599000238ea040c3390676020203ac0b3095204e41bc400f81ba406409c87b9095213fc19a840d08ea134426980dd20ba177c081800f0d020a3403a8059081101d67528288801f0cd414e813513f603cc00790a1059e01d2146c0dd066a04e4206905d0be2065410e4289942e193a0ccc4a509fe04e45de9206825b12a41bc404385420284152828d05221e8c150864b032e0a240cc80c50cc637b415782a7025a010c1e0412d851a0a8414887a3054a066406286631bda0abc153828904fe24b40968062855f0e6c85842898542066406286631bda3a3445b4199851a0664157839f04fe0a944f08ffe83330a443d1839b023e0664342867505110abe15282a1054f0d543e642a5851a0a443d182a10c9609fc1c58fdb200230f41e280e5060e0e4c1cf80a10dfa018c8f5811f02420cf44a18ff511b10a8613f876a85230a3461e8b9d00d10a3613f8406829f00ec0a74289823e128c47942858946058a141c1950ab109fe20180b284f7033c3d642799a6a34341f58d1884db33741f58cd2824b4184092408f82aa08ac04740b5a24202d2126ce1100023c2a043c0370a3e021a04fc2d7013d07d61f683e9179a3d645e241c18bce10220a7c4eb00ba053c2528ef88377084c13141b3837616620d8c1b1036615b42f381bb800216420d9ced103633d2c5f88c2507d63002094c6f50a563d6c068803f00423f440e7806103761ee425481830705021e6a68da907d635ca01bc037036207d41f68d42806f355c6dd83eb1afd006e5f883e918010006109852b0dea08640438545000234742a38db50a962e8c0f985491a9a006c7da868b0b9e32842c78d73006e3f3c0d98eff04d9000600080870a561bd42a58ba3043215242a2854703e60704349868d025233220e0c2190a9207cc0d9ccbb1992320466a83e9006e1b747848cdf0ad22dc416c8ce908ce18a2000c54b010e2e8c10c85490a8a151c2c7852b0a721bd413c80c11c6200041268255017603540f4400183e608bc0d9868b0b9e00046458fcf1a1d000606081f3045e06cc34585cf00023f3c69f8d771aea0abc01985d907ea2bcc4668aa1128218aa000c0c11926329464a8ca307d20abc1fe85d9193a2b6c46680010382483a13cc1f30a72151c2a285490432021c2a58ba3045e06cc34786a30d16173c29586f50b1e38c481882970bb235d47e78ca2836704a40d9920d1a0909b61268ed31b6504a600d894502523ed4673822f1b6909462ec8d97197231ec6b589e31619088e2ec8dcb1b2e0fa46b5409d8bb230d204dccd319ba0fa467a4087810e163c2044087813615242c780d100b2021c04e864d0a3e1e8c2518a8d07ea332a04ec08700b2026c2c7864d0a3e406c3d185d9189e128c60e408780b2033c04d852b0dea084c10c854b0a92019404e8087198a343413c8d18813b08640688223019e026c29586f50426152c2a485470a7207cc04e825104da09ec1fa8a9284f709e413d83f5150109ee157822f03661a2c1fa83db0b9e2a147b58a5a84f3)))) (q (q (ReplayFast.packedGroup 6 0x46848ce822900da0234130811917b6014457d8c9d16720ab444e824f19bd014631e808080670c340528059032a00b410b821917d60f340078095124a05b40a38a8b10fe009c18a8886805b06540288135005a00cc7a3813e806704d40ca802d00a236746a583e91e8e35c2016c195001e02941868135006608a46cf802d0632249409f83ef1cba3fc46a78d4d1926354c2eb8247042a34142fa82dc8067065402c81f301aa2e8c0d780331cba081c09f83e91ae100ce0e583ef063236ac64f803315f9072e6d08d9f193a2bec019c095006608ac90d41af9a92352c09f8ff10c66354a06ac195041a17d413282551d9a22ac1e68aeb199203543fe413f840e0fb41f78d3e82570014671410d83961b043638ded0cfe0432080c1bf0366037457240f788220c42078c48709b502be0d980dd1d4d029609a813901260a840f281351cee07aa049c5eb2015023604a806d1bcd00c60268085099206fc1f0808d006203dc0f882f102020c4a018c08d0272013404281bf07c2016403480f10062170407b823b012604ac0ad85f510b2382c1208207031a04fc10f40938476023402c806901e2033407b80310b82024c05287f710b102961198eb4812700c42e0805901e20334132809300a6073c7c1852b1c9e0e9488540938476023402c806901e203340268085037e0f8407b80930062170425f84c904ea081c0c6821f04a6029409f82410bea3b348ef81af22e202bc47241af939e120c45540a5809a02140df83e1011a03dc25f815f01e200c411d8275040e016403480cd012606bc0f7904d014909d602c806904e908ee02c8069010a06fc17780f7011a04e402683e1097e09d410e40f79eb203da10fcd0507d2343a04fc09f181506be246885281ef02346058085037e023402683e1013d00c60468139006201647088c10806302340268085037e0f8407b805900d203c4066808d027201340d780bd0062193a0d7c085037e06bc029804d07c202340f883d500fe01640348df9026d07c610e8138835f023409c815b010a06fc2648053062e041c17788ee81e30234042805300b203c40d784c91eae0c5c1658107060906be046804d010a06fc1f0891e8257273c2468d9d0b0a3f9a07bcdab1b420fb46ba40f1811a02140788195027201340df83e100b2166410e40f1811a065409c804d010a06fc1f0821d011a04e40ca836c815f120c471408d810a132c25f808d01a2014c02c82cf01e202ba046c08d0256016403480850172019413f804d037e0f8425f88ed01ee09d41ba412b84fe01642cc805900d2021405c806501a2014c167827f009a06fc1f0815f099e133426584c903e228dc2a78e5f031a06bc13d8ea5043e3f448c4873d04760e0c74d812b0fb9087e336827d043e3c1c1c6839c84f709fc51b827b074a167c72785b8835f153403f81ae83e301640348085017201940688053059e09fc02681bf07c2132c25f84c9067e06340ca83d304ea07c48338e3105de17141d58bd0867f01640348085017201940688053059e09fc02681bf07c2132c25f84c9067e06541e9827503e2419c71882ef0b8a445c1d58c2707da0d5a19fc0370bba363c6e183e91ac509f613e882d04e620ea025c3ef00950cee51b86f4864b36f41f58d80840f35246b783eb1b3900c675a803122b205ca100c3210822059c18b413f8402081c19240b3827e02ca078c0f10165092e12580b2810f021c05941f183e202ca0a7c14f0165087610e80b283d707ac0594339872e02ca098c13101650cd61bc80b28643481c059431b93ee02ca18bc34901650c4e1a580b286233db4059428f851e02ca0a5c14b0165088611080b28307060c059430f933602ca14ac295016502b605680b282930524059430d88ca02ca058c0b1016503fe07f80b280930124059430b871e02ca17fc3c7016503f607e80b285cf0b9c05942f7862202ca178cab101650ba654b80b285c3254c05942df93ba02ca16bc57901650b2e4a780b2859310cc05942c3905e02ca15ecf8101650ae648c80b2856b253405942b1925a02ca157d00101650a9e90880b2854b486405942a39d6602ca150d05d01650a767ec80b285373f6c05942918e0602ca146d01501650a2677280b284f34044059422da03602ca10fd02b0165086e7af80b283df30f405941e78dfe02ca0f2cef1016506ae0d580b2837f13fc05941a18a2a02ca0ccc5130165064e25280b2832312ac059416f89d602ca0afc5010165056e32580b28273149c05941298a4a02ca092c5230165047e29080b2822f147c05940f98a3602ca06cc519016502e628b80b2814f13b4059408d8166016405c408580b201a4029808d014e2f640428bdc814f023402c8069014e302c0598bcb0806034406c854f1eb239cc60d893d125230641238790814f02cc0468059014e100c06880f901b22f1c2a78f591ce630045ff822d048e1774103883281f302cc068805300b2100c03481f507da03640ca854f1eb239cc1e984eb174a24f4123855304ea08047e08c2881b316641ba40a781662dd40ca809f97f60fa45f5408d8e0202cc0298059009a02345ba8521032a07aa046c0b308060b3c0688f4b1cba1bd42ab8a37025221b449e8247080902161f683e917ae3d5c5ef404b9e9605bc66785d719a1011e4d580b2805702cc48984031ea5005605984ed0722) (q (ReplayFast.packedGroup 6 0x28dc0c981a9222d012e116827f00963d64011854f07a60294718809c814b006c0258f59014a1e8c2a7822d022e0b040be804b8096087402580b3049a02ba059c27f01e502be13f801b009602bc08b80310f46003406780d104ca02cc1348247127a21c425181da815f045c05740b3819e21b2057c4110201012e02580af0166033c0fd40b384fe28dc0d9825e815f012c13f91b30361012e0258177015d012e2d580d100962ae41fa8d62815f16ac067822d04fe07140c581b304d215cc1288046813b02cc0e281d880eb05bc0cc84291429006e13f8075189e006c13f8a37036601d200dc0750e02027408b80750b0602bc74e822d0372006c1e485d91801006e00d85d917e60fa460e401b8036306a0dcc117178e07d45e5409d97aa0274116418b8136088c043cd951ad20fa46e44075810e01d40578e9d01a2062c67b8a8f07ea33320c5c18b010e01d41168f4b184e1764612418b815e3a741ba808700ea08b408b80b3022e02bc74e8087045a06e40d840e182d61174070814a810f01d40068c2c80eb02bc74e822d04fe012c0068a3700ea1bd413685db039d01d613f8f328097012c0d8822d0bba01d47a5826c80eb045c7a5818a809708b402581c50bae177408b8cd107de445a025c22d03b2045c043911700ea012a0eccddd0bb633fa059c1c51ba502be05780b3185a08b413f8e31015e02cc0e2852b03b2176c67f8e770dea09b20ecc22d04fe38c405780b3038a14ac6ee8e770dea073e6b583eb1b2d07160e285d7063907166ea85d919f902ce29580b2815f09fc718852b045a045c00686f5032a06cc88b8087031a17642ee80af07d2357a0d4c4a30f4505f613f80231c620f4a0bbc27f189d05b656483eb159d04fe0df816f08222852078c19901b20014001801107e6475a059c27f036502b60be836106e6427412291f6814b06440184099920e02ca014c117001a3b340148e73127a225a014c11703490036014800d1cde003408b802d0a9e402c0d2402d8052003407c81170b560044135805708c200b4041cfa9000a121a02bc5eb0132003408b81a5001a020c25885ab04d6068407c801100ae3aba04cc0291cde0032041c02902d60032014c0290106003408b80f90bd6153c04c81a50b5609ac008802d08bd02660068083022e17ac2a780939eb60692022c6930d2a1a343518945052e2f12014c54f010617842f5800d01f2045c0d280291eb600442d5826b034a117c72e830310da099404c874a80530044006811701f2068404185eb0b5609ac2a78029034a01140498e6708bd024e04185eb0a9e003408b8463034900a601481a4810b36b41948d768107153c19d900b0439015e214800501e100b618181fd090d00a60bf821b0352011423183a91e82117a006c00d0052056c19d400d8052056c51b81b30b760e247f1854f0b5607c405c8177140e09ac0c68625005a021411680ad019e1e8c77080830152003423c8057139e128c2c28dbc80af08dc05f848f0bb60c92016c02902b6153c51b81b3014900a60498029027e11ec0b6802d038a153c0e7803f1fe2015a0e7c029038a102209fc16d00520714204813e82db00a40e2854f014b10240f8402d805207142a7840903e202947ad4029838a153c2f785eb0bc207c41eb8029005a3d6a014c1f1007e04fc031805d22423c8c01086f51cba110c3f1816d005225bc0f480990ea107162a7864f0bd609fc0e241cb8d2e3a620d7c48d1b8105de2cc81170a9e28dc37a8374817f02fc0bb844908962e0a0bbca4516f9003605c800d01c2121c125416d9cea0d6c71e405780c6017401480570f46128c6d2862d1b39051e0df816f1df104fe0f28f5a80e306fc09a808500e2040420482fe80e304d4038813780660f5c1ba4071826a008c1ea8df9079e003c01983d71c6e3d1409b403380e200cc02b813507a60f449168200815f0d5c2ed85d91b1101d61f785db1ac901c603a80af1fe204d409386f500e209640fc8614824f04d40df84110622059c5de411984e61d32057c075026a0dd203ac02d00ea17c43808c0880eb00cc10c8001026a164406e857100ea351468186371a8101d601980010b2215c406e856d026a02bc0b382130432085c0f98075002618dc5ec407599ae325c6888c61166a36046c2870d0ba20762016c02d026a079403a8bec81ab04d40df81eb023d00b601981e50059020629b9063095900ce09a803301aa02040df811f001e046438081ea81af0b9406b411985fe06fc2398f2906e900ce0408135007600fc007803306e903560408069026a04fc00f817701aa049c2c1811908e2051c68386331a15051e1f78bdc824f049c2388bd8824f2f7c38083590529035609a8069027e007c0bb80d508e21c0403840d580422e8400f8b1b037e04d4042808101aa007400f800f028e049c5f481e717662ff453381f708421ebc03d8732828f04d40e4413f837e04d4042805e8233340c68883ef1a2503560df8135010a05bc208808d8eee21d2040c1bf026a0214040877716d1020604081bf026a0214036806917b102061e781bf026a02140368bff0c7e0f3c0df8135010a01b40118d7d1bf218ec6c1406d80463cc2028cb030e022bd2019c4790ade06fc3be402d805a0f3402c8760805b065402c8057014a0c3409a802d042e08641098ba317d60f34019897f048e) (ReplayFast.packedGroup 6 0xd8c1af896100360a8c153806502fe003c01280d900c607a417b820f058a0b8c230402582be05fc0928183098202c40f4831304860dd2001c003004a0e8402182e102b6003c00d9021200e015c1af829904cd00d626a84d108be08e2012c003001e006c0318299006a009408b8037004603441e98fa911f601fc0098323038900de01a8025022e000c007801b0532036c12f4035801e006c0318003038207d2012c003001e006c14c80db004a008c06883d300ba23ec2a9807f0076038c009862d046d0096001800f00360a6403180db0f4602440c6802511f6123c01b805d03c200ec4d7804b023645448978215006a030c049404b8c4e01ac11b80bf021e037a01bc00f0f46006c01288fb091e000c031829901b60634048801d00421a5c01a80c30126178c4d79069041e189c1128140804b000c007801b00c60a6406d818d01220624012805d23d6001c01a80510186077c7d78741135e08c401b40258036003c04f81bf00c6036c0c481e1007626bc132877d08f2171c05987831bfe16fc1414003809603540448e87000603544094003801e006c03180030716056c1e2836705360abc012806500fa006c05d800f003644bc10c89fd13022c2457c83eb15e101f678a80888097000c025800f0f46006c03e81cf05360abc012815b00ca33d47dd806313fa08641368cfc80fb012c0ad801b2025012e06a881501aa003c3d180890006006c06b80a3009609c41db80a70d721adc33486750196059403b807d01ca3dbc3f740d78112003c3d180c90cd21ae449040d58112010c15980d519c225e206ac0030722022478a8043056642e43438669018a01dc14e408980361daa001c01b165a006c05d800f011224d4499800313fa3d6c01f8701000a044416d82a481a3065404fc193028d02260688077013e003c00d806300460f4c0978088813f027c068c01b0176003c7778a56813f006c05d8ac707ea05b42f68ad08113006c7ff40878036305a028c1bf031d013600787a280970cb43fc400f809a003c47d80891eb20144246800f009602241f285ed0be2006c00c801b1ab6021c0ce82a88127091c0494051891a003c025808907ca17b400d801900a202540ed40518112084c10b848d001e012c1f285ed0be2160c115824705ae026c02882e91b0e31c490f8cb080a30f640284089801e3d6c1ba800f00460f4c2a9807f04b101ae03580d11a8a0fbc6c6404b8096003c7ad404b809a247c7ac800f1eb6013404f400f801e012c0448e9d1c6e012c0448541079e04d412c4093828a1d02044c135011202943b540898022012c0078135037e05bc7cc800306420b24029ce3713f20aea025c04b026a04da025c04b00a6003c09a80a50be204c43808335052a04cc0b381690ade189438082950de60294300818b0125012e06a81350095014e09a812701ee02948d18320809b013409a80531eb606440ca81170112045c53a8bf907ea30c2049c1d5187102262f6825e810b189c2ba86230c020bea02bc1ad0561013609a8053032203640cc811702ea013400c8095234246740378c2f142a106c82485fd00ae070466d405780ae05d4029819901b2013409a8019033a0254617919d00de28548d08191209205ac16b81170be6084c1808265126e168202bc05303320364026813500320254617919d00de28548d08191083617f42999049022e05d448d8cda80a704d40ba819100a6015c1ef83e50fc6478202bc13511f605ac3e140538322065460b804d1dd6069409a86270322065402b817502d6006462c8213042e15443098245012a182a026c135009a03cc0c8801b032a05d402c817d00a6316469187131b6d014e6aa82f5010901360c8801b032a05d40b88135009a16fc0bb82111746035c467404d80a6064400d819502ea01340b8813502fa024c169818b1dc60a7c044417d80b2006c0c8813502f9014e0168191003606540ba81ef00a601640b8813503fa07340bec7e3047a05f20e6c01b05a60cc470181cd1f2201fc7ad8d5507e218c404241fd83ce064400d81350b7e092460941fb82f2004a0fcc30d003107d6109829904c907c64a18f2481af035c68f41eb804630ea0ecc063007e0f947268c8e816b029c157838b128602d2046c411032605bc0df808c839f11fc0ad813903060c3c021848f09360cac09f88fa838b043c5ae41b9896202b60c880ad00c506c600d8bc8815b064c7ad80ac8353006c069803f13a102b6056801b182e0034305801b015a069400d8c17049a03360668c1100363c4a056c01b182e00340c88023035239cc008816f019e10a41e9852d015a0bb426d40498a5a14ac02485cc81e700fc07941a980361b42067c01b019d062e16882d3071a3b8a0bec3df034905de00d809282b3006c0d2410183220652079c01b07ca3b0c2fb407581b2066426d8075137a14bc74e40038006284a015c5d1036d000e0df8a0902de104426d820b07a6001400182da802f2c8c0aa80f303262d640ab8be1179e303c00d802b11f6018c612812303e6083c10a8bbb174e19bc00b86930d1a26e473f8a6f045644ba079cb5902b2306a04cc03f00460262068c06b1b09033e0d08c16814b029400d8c0a816745449119151058e0c02057c15b0271029601881a8813b00f47b4404b8e02027a00dc01b045a09fc02583d70e021bd47ad8f4b0066))) (q (q (ReplayFast.packedGroup 6 0x427c01684da804302b40ca401f8c4e07ea00bc0cf014900060008020801700ec3d180018002305c043800b16ba0554031801700a6083c0aa806303e6097c7a5803f23d630b45e08bd5175a30d42ae8a74802f055400080870016005c00f89fd04bd005e00b8b5c8003021c5ae8001004205540318219002d008601887a2800300e43d180870072018c10c8001042e007c60b89fd241e0274001800b00ca2f9c5fc8c0917822b645ea8bad243e040c468828b0ea9005e5f381571651002e04380350016005c010802300c627fc02e920f007a018410c806900be00aa034c023206d00ae0348c69166e326c57c8d9b1b1e00ac66e406980d22c0459f8ca71b6e2e8c675802b80563c0a034cdd9161232d463b8b4719fa06dc2b58fa680c3017c00b87870f45017e4ff801701a23eec3ca88fa8017002c029c03b042a018a005c03500c6085c0054021804607cc036806300d2017c0078033007a014c2cc88fb0042018200bc01700060a3200bc54f0006008c5ae803303323eec0f580d10f4639cc1e888fb000a005c09085290501007600c87a2800f001c00e828e80ff01fc0e1864e80ff102416f407da262405a03ac899050e23b2002c0050c9e305a038c009034901ae01987a2805b00b479380d2805b000c0168f590b4a17d2033c0eb01da1db2017c1a51cee0bac74e40219f7a07cc010802e80c304ec030820503fe310c5af8c4080c3018404581f71952112c64c406198d6318c2258b6680b3006424887a280af00cc0dc405380c60234038405180c200dc02f404b84320d32021c8c10086200c060832d0f1a003c0fc88cd0f8e1acc58f404391820cb418a878d04f222ea020c1131e4500ee0b480308073059c0184037814a00ce0b58036806300c41eb80331eb500c6018800f081200dc1108039001e03740134039806e08841c04037801e04d47ad8035022e00dc0d280dd026a1f0c47d4037826a00d408b817503223a7477d8b531eb60f3c47d8037002701fc009403788a60b52018c00f006201642cc8101026a00d47ad821c806b00dc0438034806f04b447d800f027206440ca8f5b006d0066033801900c900961c38160803300640b580250032064408b803913e223ec74e807f0f8500e60128f5b0032003c08b816b004a23ec01bc1a501ba1f0a013cf5b123d00660128031001e23ec00c8769006e00e45b083890e8209bc05e8119004d00e6012803100320afa01bc01900ce01940188025001e0e841df835f007209e415182b501fa08d43c98023006e01aa01cc06707420efc1af8031003238ac3a09171001e1da401d817304c600e48db8e3104ae041201dc0310032019c715874122e2009447d800f00621da401c821303be189c11a8585035d00e67c1873702121d4a01bc1b3049a15cc82d4027891a33c200cc037004a00c403388fb0032468404a822907120a8c5b08627004e054c4be83e5198500de012806700ca23ec0068f89006e12345354037804a00c400c8ffe806b003c2044025804a00cc1eb8135037e05bc0108411084e0c840b38f1a804b003c0384021801e0644052840902de064408382ff23c6008c188400b8046017401e803900c50026001800580361022001c003001e006c00280ff003e468c907821a800b00847ad800f003600840048005000607240af920f00ba069c005814a80430014001815f02fe008401b846b02863a0c01283e3035614c401a40378006057c007801b0436258c0f440258042000c0bf800502be11ac0a18e8307c614c40128035930a092c09f81e2804b008400181432116003c00d809f00060a441b283e31cba0024012800f00361f8c03189fd191e1e241a340218006422c004800506ea0084001908b02be05fc0b7813f0592407c26b80528043150474e852f0a56189412c4009800a000c0af8025001e1e8c00d81c10bda17c409284c102de0024845803506360a540a1813d0ade1bcc71b86250b2e180401081a303d242cc11480ef04323c8c1fb81bb238a00da010c15f024a05bc3d181ab1dde017401082191e460fdc3c48037927a1e3c0738b16806b000c7db8fb10435002600787a30036009447d848f07ca0014001815f0be204940b783cf0bda026c00481e9045203bc4b18093241e01041fb892514d5002614882c3074e189c009827704690016001815f02fe03640028a15001203840d34009800a003c00d800903d2000c08b80d902be05fc50a801112c600d403a825e80130364001815f02fe2854008801b0bda057c0bf800f00c607a42c6800112c6020423084130961001608b8003001e006c01b800509a20094001815f034e0a4416181ab06ca0d9c1d38009023a11fc001815f001e1e8c00d80631dde3d4c7d491a31f423cfc0a780f1059a07747df82030f1e1edc15b81ec8013000c0af81a7022e006c00480830be50026001815f09a203640bf800f00360022002c4d101b2000c0af817f001e006c0028009a1263c9c74280f10011001600d8003022e00ec021800f0be6121c002800980120172021c01b004a003c0018291074e08941b381ab02be069c2f68eef1ea63ea47d0810b0e823cfc031403b801e00de03989850b4a121c29685310be6165c0f489850b4e16941d481ba804b000c1d1815b078a0d7c00d82a3054e0194007802503823a0482d81e8804b000c1d1815b078a) (ReplayFast.packedGroup 6 0x222a020cbcb008e2f2201fc7a30946045c535804923d5005e33c803e8007000c00b401180220102032c0110395018e00880b480c3004404f405f80220762009c10d0025017600181b280b700447774059800609a202bc00305110156008829880a7000c0da40519efa004a027c82b002501364ae801280973c4400940498022243a022d0ef0025010e85c8012807f24e4009403b80223d4a01cc01100b900de0648012806b0284009403380f6004a018c00311d900be0018902805b0314009402b8006208a013c0031011008600187a6803f0a2c009400d8526004a002c0050251001e0098011001a001c74c401b823a000200cc011000601fa00ac0030c9d003e0a88014800f02ac003400d80320b9a005c011007e4482001c003001623ba001c005001a00b4001800f03de056c17b8307067a04a409c84dd014e11fc3d187cb044e22ea005c0050036000c02682b903260c24196800b000a0ae404c8bfa8017001400d800302de002c094401b801e1e8c00d85bf003e003c01080a7016e045412e8b2480430014001801b003e003c08f80210fb6009c1ad835f0056079c008800300360eb4007804b224200fc821802e805700440f840278022003c0f8805a8043004c001801b00420eb418f80428043000c5ed401b8006006c0168333065a2f6a00fc003001e007c3d184a31815007e001801f03ca003c00d908b0f460cb41bf847f1512206c0098003005600440078298803f23ec7ad8003033d006e46e800d800a003c001800d02b604a43d1802d03de0cf409c847f09ba0c1c00d8227119d006e0028003001a056c094816f005a07bc19e800f0f46029c15e84c7061602c47d580b7047e2c92006c2d9001a27d447d400d91de000c0f2801b062a001400180a702520bc4005c00d002200b4001800f0c162f6c897800b043200fc0d2401b91de004c18a8395107a1f6a009c0110ed5002e008801a800b00440df8005003a057c005802108fe068400980270ed2208c00f8121232a34ec34288cd0cea0c9c0b14027804206640098005003206fc0af802d05ee05340bd810f16a500860df88fb0062002c002801d02be208c0908033004202840134031806202bc002403380b20012018c00b0042001400e815f0006208c09080a10922009e0088005003206fc0af81d680430044005800500421da2005c0110ed6009c00581bf000a007447d919502421a1436981bc802706fc47d400b80160d54013400b800a002c1c48027014206fc00e88fb232a1a1c3348f7d002616f414d4013800a06fc1a987b5073e0cdc009400b804e02840df8005003a002c47d91950d0e19a47be8031051644b2018c005037e1ef435f8a5f106d002e01381bf000a0074019828b11261afc018800b10f900ce0088185004e06fc002801d006a002c0198031011e224a01ac1bf000a007435f80791c2e031c09088d8806706fc002801d10fa232403c8121018d00c68ca812103a21a12013c15f1049004e1df8004801737a4002c1bf000a00cc47d800b037e001401988fb091a308a005c0b9141d00160088005037e057c01b802d0072004c05d81c700160e9401881df0109004e00881bf11f61e8c01b80130ebe124401380a100062bec0d08ad8802700e401b87a3000a0cb401a80128073009c3d181bf11f60484002815f007500de01387a3037e23ec090800502be00e401b803b829a189c01d832d169900ee46a82f9163100e600887a3000a057c05d80bd165a00e41d58ad280730cb4009403780221e8c01b8039065a1d7a01cc0370f460cb401b80270f4606fc47d8121064e0cbc8ca88c310b21a1449386d30c3606f201bc0370f4606fc24888fa806f00443b581bf11f6009c3d180a100f9009e0088005037e23ec0af88150f461ca4248832d0026009c01a88230526450435c86b70d3619d401b80390fda45242c381d3041100e6008815f0e521e8c19691410d6e19d4832811d050900de008815f10461ca48a086b70cba186c278403580220e940df815f005a002c0ef803103960212018c011005a077c1d281bf02be419417e81c705e5009e3d1815f037e0534313880d0246288a009c01102be02ec5968ac48017004401681bf02be41a436d81c701f50016002800b037e004c013400b802206fc0af81a104b6002a002c003000900b6008800f00c500ae0508aca805300440314021800602ba00dc3f700b9005e00880750ed1004e7798011810e004405280f90042013c02a8013002e006c7ad845b213a136c01480a900e600b2014c0a5010e004c37a85311eb6004407c80170301004e0188029005606cc51b8573189e00840f980130036030410b81b1176a40c46088bfb17463f3c07a822f008900c6014802b036628dc00d8c0e805b01bc0694029805200ae00981588053021c2f580130036182c04385e500360332010c0210b32006c01480870bca03340108599010e17ac009801b0c1500a63808021814a021c07c801100ae004c00b8037043a06a401f845b06de04ac0284013814a00840158029014a3eec011814900260f4a015c02b1eb2006c011854f07a638c47664029805602947dd8f59002e021c0118339032a026402780f907a605e4214909f0022136c0028049055e281c014806f012d00ae0528fbb1eb2005c00d8087067206542a780f900ae10a42fa8011009e)) (q (ReplayFast.packedGroup 4 0x3c000806100060554007800100c201940148005066e017c78c8155005200f41098039004601c2001c17b00060572000c15500520014006829b00c6001c6f5800b067a00041b28025043a016402990ae801b000c251800f002600340aa8011002a0c1c01f805d00b21f8c1698802802b000c007800d02aa00443d48003001e206c0aa8029094600140748a8922020e1433988cf0fe619e419e818700ee3c5a009c003001e00aa006c00302aa0044007881b0052128c00282ab064e019c30485bf16862cbc01d8337168a161401086a7004d001600a800d02de0024002400d8006003c40d80130056127400680408027004c007c00f00321f6a009c0031029003e0aa818500b60614019801e8007004c0018155006a065c2518055001d004e0018155006a065c02a8ad88007000c009839906fe012a009c013003a00c2009c0030066004c00d85d9009a0114332834f002d006e001803509fa013c200834f0d9a1a24021400380061f6a007cacd022e2b2a001c047003600bc0238035006e000c016807709fa003452880511152003c42c401b802a00d427e86631bda006c0cd4047806a0abc1c5829b003a039403b802d0cc6199c6f6867500860e4c1df8307220100fe2c28c2d0b0a306408b85851819007e53a803f14d1000e001800d003e) (ReplayFast.packedGroup 0 0x12000c02b800100d5000e00e800182aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24439 : (runProg 6 (evenMask 217) (s24439,get4 s24439 0) p24439).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6523 := (m.poolC false [27, 57] [60] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6703 := (m.poolC false [57, 58] [60] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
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
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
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
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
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
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h60 h62 h63 h64 h68 h80 h88 h100 h102 h103 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4729 u62 62) u63 63) u126 126) u127 127)
  have u81 := (R (R (R (R Z4730 u62 62) u63 63) u126 126) u127 127)
  have u33 := (R (R (R (R Z4731 u62 62) u63 63) u126 126) u127 127)
  have u97 := (R (R (R (R Z4732 u62 62) u63 63) u126 126) u127 127)
  have u36 := (R (R (R (R (R Z5788 u62 62) u63 63) u100 100) u126 126) u127 127)
  have u38 := (R (R (R (R (R Z5816 u62 62) u63 63) u102 102) u126 126) u127 127)
  have u39 := (R (R (R (R (R Z5837 u62 62) u63 63) u103 103) u126 126) u127 127)
  have u37 := (R u45 (R u39 (R u38 Z1873 38) 39) 45)
  have u40 := (R u39 (R u38 (R u36 Z2031 36) 38) 39)
  have good : Claims4 f s24439 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5234 u63 63) u127 127),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1000,Z6500,Z1000,Z1000⟩,⟨(R (R u39 (R Z2001 u37 37) 39) u40 40),(R (R Z7456 u16 16) u80 80),(R (R u39 (R Z2001 u37 37) 39) u40 40),(R (R u39 (R Z2001 u37 37) 39) u40 40)⟩,(R u113 Z2934 113)⟩,⟨⟨Z275,Z5450,Z275,Z275⟩,⟨Z1212,(R Z6958 u64 64),Z1212,Z1212⟩,⟨Z2243,(R (R Z7570 u40 40) u88 88),Z2243,Z2243⟩,Z3460⟩,⟨⟨Z498,(R (R (R (R Z5868 u62 62) u63 63) u126 126) u127 127),Z498,Z498⟩,⟨Z1410,(R (R Z7151 u40 40) u64 64),Z1410,Z1410⟩,⟨(R u109 Z2412 109),(R (R Z7684 u64 64) u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3868⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6280,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1505 29),Z7355,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2626,Z7778,Z2626,Z2626⟩,(R (R Z4951 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5308 u62 62) u126 126),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u93 Z1076 93),(R Z6570 u40 40),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2151,(R (R Z7472 u16 16) u80 80),Z2151,Z2151⟩,Z3045⟩,⟨⟨(R u39 Z309 39),Z5526,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R u93 Z1287 93),(R Z7001 u40 40),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u60 Z2261 60),(R Z7607 u40 40),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3546⟩,⟨⟨Z519,Z6076,Z519,Z519⟩,⟨(R u60 Z1426 60),(R (R Z7196 u16 16) u80 80),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R Z2483 u80 80),(R Z7710 u40 40),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z4769⟩,⟨⟨Z750,(R (R Z6324 u16 16) u80 80),Z750,Z750⟩,⟨(R u93 Z1581 93),(R (R Z7402 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2713 113),(R Z7799 u40 40),(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R (R Z5052 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5339 u63 63) u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1140,(R Z6616 u40 40),Z1140,Z1140⟩,⟨Z2186,Z7492,Z2186,Z2186⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z353,(R (R Z5606 u62 62) u126 126),Z353,Z353⟩,⟨Z1341,(R (R Z7069 u16 16) u80 80),Z1341,Z1341⟩,⟨(R u109 Z2314 109),(R Z7638 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3671⟩,⟨⟨Z555,Z6134,Z555,Z555⟩,⟨Z1453,Z7272,Z1453,Z1453⟩,⟨(R u49 Z2531 49),Z7734,(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R (R Z4812 u63 63) u127 127)⟩,⟨⟨Z923,Z6368,Z923,Z923⟩,⟨(R Z1654 u88 88),(R (R (R Z7422 u16 16) u64 64) u80 80),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2787,Z7821,Z2787,Z2787⟩,(R (R Z5113 u62 62) u126 126)⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u100 100),(R (R Z5407 u63 63) u127 127),(R (R u68 Z191 68) u100 100),(R (R u68 Z191 68) u100 100)⟩,⟨(R Z1195 u88 88),(R (R Z6933 u16 16) u80 80),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2222,Z7532,Z2222,Z2222⟩,Z3339⟩,⟨⟨(R u65 Z447 65),(R (R Z5736 u62 62) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1381,(R (R Z7110 u40 40) u88 88),Z1381,Z1381⟩,⟨(R u45 (R u38 Z2331 38) 45),(R (R Z7661 u40 40) u88 88),(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,Z3759⟩,⟨⟨(R Z588 u16 16),Z6196,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1487 93),Z7309,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2578 49),Z7757,(R u49 Z2578 49),(R u49 Z2578 49)⟩,(R (R Z4887 u62 62) u126 126)⟩,⟨⟨Z968,Z6426,Z968,Z968⟩,⟨(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R Z7439 u16 16) u80 80),(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R (R Z1813 u97 97) u100 100) u103 103)⟩,⟨Z2868,(R Z7852 u64 64),Z2868,Z2868⟩,Z5196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5254,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1014 u4 4),Z6516,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u103 103),(R (R (R Z7460 u16 16) u64 64) u80 80),(R (R (R Z2079 u100 100) u102 102) u103 103),(R (R (R Z2079 u100 100) u102 102) u103 103)⟩,(R u60 Z2962 60)⟩,⟨⟨Z285,(R (R Z5462 u62 62) u126 126),Z285,Z285⟩,⟨Z1216,(R Z6973 u88 88),Z1216,Z1216⟩,⟨(R u60 Z2248 60),Z7579,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3467⟩,⟨⟨Z502,(R (R Z6042 u16 16) u80 80),Z502,Z502⟩,⟨Z1414,(R Z7162 u64 64),Z1414,Z1414⟩,⟨(R (R Z2457 u16 16) u40 40),Z7692,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z4734⟩,⟨⟨(R Z694 u16 16),(R (R Z6298 u16 16) u80 80),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1528 93),Z7364,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u36 Z2647 36),Z7782,(R u36 Z2647 36),(R u36 Z2647 36)⟩,Z4979⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5314,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1091 u81 81),Z6580,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z2164,(R (R Z7476 u16 16) u80 80),Z2164,Z2164⟩,(R Z3049 u124 124)⟩,⟨⟨Z329,(R (R Z5541 u63 63) u127 127),Z329,Z329⟩,⟨(R Z1304 u81 81),Z7006,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2275,Z7612,Z2275,Z2275⟩,Z3570⟩,⟨⟨Z539,Z6090,Z539,Z539⟩,⟨Z1430,(R (R (R Z7201 u16 16) u64 64) u80 80),Z1430,Z1430⟩,⟨(R Z2487 u80 80),Z7715,(R Z2487 u80 80),(R Z2487 u80 80)⟩,(R (R Z4783 u63 63) u127 127)⟩,⟨⟨(R Z773 u80 80),(R (R Z6334 u16 16) u80 80),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1593 93),(R (R Z7408 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2731,(R Z7803 u40 40),Z2731,Z2731⟩,(R (R Z5071 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5351 u63 63) u127 127),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1145 u88 88),Z6636,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2197,(R Z7501 u88 88),Z2197,Z2197⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R (R (R Z378 u4 4) u16 16) u40 40),(R (R Z5642 u63 63) u127 127),(R (R (R Z378 u4 4) u16 16) u40 40),(R (R (R Z378 u4 4) u16 16) u40 40)⟩,⟨Z1348,(R (R Z7073 u16 16) u80 80),Z1348,Z1348⟩,⟨(R u109 Z2318 109),(R (R Z7644 u40 40) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3680⟩,⟨⟨Z559,Z6142,Z559,Z559⟩,⟨(R Z1463 u124 124),(R (R Z7293 u16 16) u80 80),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u113 Z2551 113),(R Z7741 u40 40),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z4822⟩,⟨⟨(R Z930 u81 81),Z6384,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R (R (R Z7426 u16 16) u40 40) u80 80) u88 88),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2820,(R Z7826 u64 64),Z2820,Z2820⟩,(R (R Z5126 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R (R Z5417 u62 62) u63 63) u126 126) u127 127),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1199 u88 88),(R (R (R Z6938 u16 16) u40 40) u80 80),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2229,(R Z7538 u64 64),Z2229,Z2229⟩,Z3395⟩,⟨⟨Z472,(R (R Z5742 u63 63) u127 127),Z472,Z472⟩,⟨Z1391,Z7128,Z1391,Z1391⟩,⟨(R u45 (R u38 Z2338 38) 45),(R (R Z7665 u40 40) u88 88),(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,Z3763⟩,⟨⟨(R u68 Z599 68),(R (R Z6236 u16 16) u80 80),(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R u93 Z1491 93),Z7318,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2590 49),(R Z7762 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,(R (R Z4900 u63 63) u127 127)⟩,⟨⟨(R Z983 u81 81),(R Z6452 u88 88),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u36 Z1820 36),(R (R Z7444 u16 16) u80 80),(R u36 Z1820 36),(R u36 Z1820 36)⟩,Z2874,Z5204⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5262,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1024,Z6536,Z1024,Z1024⟩,⟨(R u109 Z2110 109),(R (R (R Z7464 u16 16) u40 40) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨(R Z295 u102 102),(R (R Z5497 u62 62) u126 126),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1220,(R Z6979 u88 88),Z1220,Z1220⟩,⟨(R u60 Z2252 60),(R Z7587 u64 64),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3498⟩,⟨⟨Z506,(R Z6056 u88 88),Z506,Z506⟩,⟨Z1418,(R (R Z7188 u16 16) u80 80),Z1418,Z1418⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z7698,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,Z4740⟩,⟨⟨(R Z720 u80 80),(R (R Z6306 u16 16) u80 80),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1534 93),Z7377,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2675 u100 100) u124 124),Z7787,(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩,(R (R Z5001 u63 63) u127 127)⟩⟩,⟨⟨⟨Z88,Z5322,Z88,Z88⟩,⟨Z1111,Z6592,Z1111,Z1111⟩,⟨Z2175,(R (R (R Z7482 u16 16) u64 64) u80 80),Z2175,Z2175⟩,(R u60 Z3056 60)⟩,⟨⟨Z340,(R (R Z5580 u63 63) u127 127),Z340,Z340⟩,⟨Z1323,(R Z7011 u40 40),Z1323,Z1323⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z7617 u64 64),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3595⟩,⟨⟨Z544,Z6106,Z544,Z544⟩,⟨Z1440,(R Z7249 u40 40),Z1440,Z1440⟩,⟨(R u113 Z2511 113),Z7720,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z4788⟩,⟨⟨Z894,(R (R (R Z6346 u16 16) u64 64) u80 80),Z894,Z894⟩,⟨(R Z1628 u64 64),(R (R Z7412 u16 16) u80 80),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2764,(R (R Z7807 u40 40) u64 64),Z2764,Z2764⟩,Z5084⟩⟩,⟨⟨⟨(R u68 Z175 68),(R (R Z5362 u63 63) u127 127),(R u68 Z175 68),(R u68 Z175 68)⟩,⟨Z1155,Z6692,Z1155,Z1155⟩,⟨Z2205,(R Z7507 u88 88),Z2205,Z2205⟩,(R (R (R Z3313 u124 124) u126 126) u127 127)⟩,⟨⟨(R u68 Z392 68),Z5659,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨Z1356,(R (R Z7077 u16 16) u80 80),Z1356,Z1356⟩,⟨(R u109 Z2322 109),(R Z7648 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3715⟩,⟨⟨Z563,Z6155,Z563,Z563⟩,⟨(R u29 Z1469 29),(R (R Z7298 u16 16) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2555 113),(R Z7745 u40 40),(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R (R Z4836 u62 62) u126 126)⟩,⟨⟨(R Z934 u81 81),(R Z6402 u88 88),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R (R Z7430 u16 16) u80 80) u88 88),(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R (R Z1760 u97 97) u100 100) u102 102)⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z7832 u64 64),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩,(R (R Z5146 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5425,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1204,(R (R Z6943 u16 16) u80 80),Z1204,Z1204⟩,⟨Z2235,(R Z7551 u64 64),Z2235,Z2235⟩,Z3432⟩,⟨⟨Z486,(R (R Z5842 u63 63) u127 127),Z486,Z486⟩,⟨Z1396,(R Z7136 u64 64),Z1396,Z1396⟩,⟨Z2382,(R Z7669 u88 88),Z2382,Z2382⟩,Z3823⟩,⟨⟨(R u68 Z606 68),Z6258,(R u68 Z606 68),(R u68 Z606 68)⟩,⟨(R u93 Z1495 93),(R (R Z7335 u40 40) u88 88),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2604 113),(R Z7770 u40 40),(R u113 Z2604 113),(R u113 Z2604 113)⟩,(R (R Z4919 u62 62) u126 126)⟩,⟨⟨(R Z988 u81 81),(R (R Z6464 u40 40) u88 88),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u109 Z1917 109),(R (R Z7448 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2883,Z5211⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z5296 u62 62) u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u68 Z1035 68),Z6546,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u109 Z2122 109),(R (R Z7468 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨(R Z299 u102 102),(R (R Z5505 u63 63) u127 127),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1254,Z6992,Z1254,Z1254⟩,⟨(R u60 (R u36 Z2256 36) 60),Z7599,(R u60 (R u36 Z2256 36) 60),(R u60 (R u36 Z2256 36) 60)⟩,Z3505⟩,⟨⟨Z510,Z6068,Z510,Z510⟩,⟨(R u60 Z1422 60),(R (R Z7192 u16 16) u80 80),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2472,(R Z7704 u64 64),Z2472,Z2472⟩,Z4755⟩,⟨⟨(R Z745 u16 16),(R (R Z6314 u16 16) u80 80),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1556 29),Z7395,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2679 u100 100) u124 124),Z7794,(R (R Z2679 u100 100) u124 124),(R (R Z2679 u100 100) u124 124)⟩,Z5037⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5328,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1121,(R Z6604 u40 40),Z1121,Z1121⟩,⟨Z2182,(R (R (R Z7487 u16 16) u64 64) u80 80),Z2182,Z2182⟩,(R u60 Z3066 60)⟩,⟨⟨(R Z349 u103 103),Z5587,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1331,(R Z7026 u64 64),Z1331,Z1331⟩,⟨(R u45 Z2298 45),(R Z7629 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3617⟩,⟨⟨Z548,(R Z6122 u88 88),Z548,Z548⟩,⟨Z1445,(R Z7265 u40 40),Z1445,Z1445⟩,⟨Z2522,Z7730,Z2522,Z2522⟩,Z4799⟩,⟨⟨(R Z908 u17 17),(R Z6354 u88 88),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z7417 u16 16) u80 80),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R Z2783 u102 102),(R (R Z7817 u40 40) u64 64),(R Z2783 u102 102),(R Z2783 u102 102)⟩,Z5091⟩⟩,⟨⟨⟨(R u68 Z184 68),(R (R Z5372 u63 63) u127 127),(R u68 Z184 68),(R u68 Z184 68)⟩,⟨Z1187,Z6898,Z1187,Z1187⟩,⟨Z2214,Z7516,Z2214,Z2214⟩,Z3323⟩,⟨⟨(R u65 Z434 65),(R (R Z5697 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1360,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1360,Z1360⟩,⟨(R u109 Z2326 109),(R Z7654 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3738⟩,⟨⟨Z569,(R Z6167 u64 64),Z569,Z569⟩,⟨(R u29 Z1483 29),(R (R Z7302 u16 16) u80 80),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2574,Z7752,Z2574,Z2574⟩,(R (R Z4848 u63 63) u127 127)⟩,⟨⟨(R Z958 u17 17),Z6412,(R Z958 u17 17),(R Z958 u17 17)⟩,⟨(R u39 (R u36 Z1770 36) 39),(R (R Z7435 u16 16) u80 80),(R u39 (R u36 Z1770 36) 39),(R u39 (R u36 Z1770 36) 39)⟩,⟨Z2844,(R Z7841 u64 64),Z2844,Z2844⟩,(R (R Z5189 u63 63) u127 127)⟩⟩,⟨⟨⟨Z261,Z5436,Z261,Z261⟩,⟨Z1208,Z6949,Z1208,Z1208⟩,⟨Z2239,(R Z7560 u64 64),Z2239,Z2239⟩,Z3452⟩,⟨⟨Z492,(R (R Z5859 u63 63) u127 127),Z492,Z492⟩,⟨Z1406,(R Z7144 u64 64),Z1406,Z1406⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z7675 u88 88),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3861⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6270,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1500,Z7347,Z1500,Z1500⟩,⟨(R u113 Z2614 113),(R Z7774 u40 40),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4937⟩,⟨⟨Z993,(R Z6476 u88 88),Z993,Z993⟩,⟨(R (R u38 (R Z1946 u37 37) 38) u40 40),(R (R (R Z7452 u16 16) u64 64) u80 80),(R (R u38 (R Z1946 u37 37) 38) u40 40),(R (R u38 (R Z1946 u37 37) 38) u40 40)⟩,(R Z2892 u88 88),Z5224⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5245 u62 62) u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1002,(R Z6504 u40 40),Z1002,Z1002⟩,⟨Z2076,(R (R Z7457 u16 16) u80 80),Z2076,Z2076⟩,(R u113 Z2939 113)⟩,⟨⟨Z276,(R (R Z5452 u62 62) u126 126),Z276,Z276⟩,⟨Z1213,Z6968,Z1213,Z1213⟩,⟨(R u36 Z2244 36),(R Z7571 u88 88),(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3462⟩,⟨⟨Z499,(R (R (R (R Z5871 u62 62) u63 63) u126 126) u127 127),Z499,Z499⟩,⟨Z1411,Z7152,Z1411,Z1411⟩,⟨(R u109 Z2421 109),Z7688,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3875⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6284,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1506 29),Z7360,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2628,Z7779,Z2628,Z2628⟩,(R (R Z4964 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5309 u63 63) u127 127),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u93 Z1077 93),(R Z6572 u40 40),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2152,(R (R (R Z7473 u16 16) u64 64) u80 80),Z2152,Z2152⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R u39 Z310 39),(R (R Z5531 u63 63) u127 127),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u93 Z1292 93),Z7002,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u60 (R u36 Z2262 36) 60),(R Z7608 u40 40),(R u60 (R u36 Z2262 36) 60),(R u60 (R u36 Z2262 36) 60)⟩,Z3547⟩,⟨⟨Z522,Z6078,Z522,Z522⟩,⟨Z1427,(R (R Z7197 u16 16) u80 80),Z1427,Z1427⟩,⟨(R Z2484 u80 80),(R (R Z7711 u40 40) u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z4770⟩,⟨⟨Z767,(R (R Z6326 u16 16) u80 80),Z767,Z767⟩,⟨(R u93 Z1582 93),(R (R (R Z7403 u16 16) u40 40) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2714 113),(R Z7800 u40 40),(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R (R (R (R Z5056 u62 62) u63 63) u126 126) u127 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5340,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1142 u88 88),(R Z6620 u40 40),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2187,Z7494,Z2187,Z2187⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z356,(R (R Z5607 u63 63) u127 127),Z356,Z356⟩,⟨Z1344,(R (R (R Z7070 u16 16) u80 80) u88 88),Z1344,Z1344⟩,⟨(R u109 Z2315 109),(R Z7641 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3672⟩,⟨⟨Z556,Z6136,Z556,Z556⟩,⟨Z1456,Z7275,Z1456,Z1456⟩,⟨(R u49 Z2532 49),Z7736,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z4814⟩,⟨⟨Z926,Z6376,Z926,Z926⟩,⟨(R Z1655 u80 80),(R (R (R Z7423 u16 16) u80 80) u88 88),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u39 Z2797 39),(R Z7822 u64 64),(R u39 Z2797 39),(R u39 Z2797 39)⟩,(R (R Z5114 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R u68 Z192 68) u100 100),(R (R Z5411 u63 63) u127 127),(R (R u68 Z192 68) u100 100),(R (R u68 Z192 68) u100 100)⟩,⟨(R Z1196 u88 88),(R (R (R Z6934 u16 16) u80 80) u88 88),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2223,Z7533,Z2223,Z2223⟩,Z3392⟩,⟨⟨Z455,(R (R Z5737 u63 63) u127 127),Z455,Z455⟩,⟨Z1383,(R Z7111 u88 88),Z1383,Z1383⟩,⟨(R u45 Z2333 45),(R (R Z7662 u40 40) u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3760⟩,⟨⟨(R (R Z590 u4 4) u16 16),Z6200,(R (R Z590 u4 4) u16 16),(R (R Z590 u4 4) u16 16)⟩,⟨(R u93 Z1488 93),Z7311,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2579 49),(R Z7758 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,(R (R Z4888 u63 63) u127 127)⟩,⟨⟨Z969,Z6428,Z969,Z969⟩,⟨(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R Z7441 u16 16) u80 80),(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R (R Z1814 u97 97) u100 100) u103 103)⟩,Z2869,Z5197⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5256 u62 62) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1017,Z6523,Z1017,Z1017⟩,⟨(R (R Z2080 u102 102) u103 103),(R (R (R Z7461 u16 16) u40 40) u80 80),(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,Z2982⟩,⟨⟨Z287,(R (R Z5463 u63 63) u127 127),Z287,Z287⟩,⟨Z1217,(R (R Z6974 u40 40) u88 88),Z1217,Z1217⟩,⟨Z2249,(R Z7580 u40 40),Z2249,Z2249⟩,Z3488⟩,⟨⟨Z503,(R (R Z6044 u16 16) u80 80),Z503,Z503⟩,⟨Z1415,(R Z7166 u64 64),Z1415,Z1415⟩,⟨(R (R Z2458 u16 16) u64 64),Z7695,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z4737⟩,⟨⟨(R Z695 u16 16),(R (R Z6300 u16 16) u80 80),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1529 93),Z7367,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u60 (R u36 Z2648 36) 60),Z7783,(R u60 (R u36 Z2648 36) 60),(R u60 (R u36 Z2648 36) 60)⟩,Z4980⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5315,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1095,Z6584,Z1095,Z1095⟩,⟨Z2166,(R (R Z7477 u16 16) u80 80),Z2166,Z2166⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z331,Z5568,Z331,Z331⟩,⟨Z1307,(R Z7008 u64 64),Z1307,Z1307⟩,⟨Z2281,Z7613,Z2281,Z2281⟩,Z3572⟩,⟨⟨Z541,Z6092,Z541,Z541⟩,⟨(R u60 Z1431 60),(R Z7227 u88 88),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u113 Z2506 113),Z7716,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z4784⟩,⟨⟨(R Z774 u80 80),(R (R Z6336 u16 16) u80 80),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1604 u127 127),(R (R Z7409 u16 16) u80 80),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2734,(R Z7804 u40 40),Z2734,Z2734⟩,(R (R Z5072 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5352,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1147 u88 88),Z6640,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2198,(R Z7503 u88 88),Z2198,Z2198⟩,Z3310⟩,⟨⟨(R (R (R Z379 u4 4) u16 16) u40 40),(R (R Z5645 u62 62) u126 126),(R (R (R Z379 u4 4) u16 16) u40 40),(R (R (R Z379 u4 4) u16 16) u40 40)⟩,⟨Z1353,(R (R (R Z7074 u16 16) u40 40) u80 80),Z1353,Z1353⟩,⟨(R u109 Z2319 109),(R Z7645 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3684⟩,⟨⟨Z560,Z6144,Z560,Z560⟩,⟨(R Z1464 u124 124),(R (R Z7294 u16 16) u80 80),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u113 Z2552 113),(R Z7742 u40 40),(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R (R Z4824 u62 62) u126 126)⟩,⟨⟨(R Z931 u81 81),Z6388,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1712,(R (R (R Z7427 u16 16) u80 80) u88 88),Z1712,Z1712⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z7829 u64 64),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩,(R (R Z5136 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5418,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1200,(R (R Z6939 u16 16) u80 80),Z1200,Z1200⟩,⟨Z2230,Z7546,Z2230,Z2230⟩,Z3399⟩,⟨⟨Z475,(R (R Z5746 u63 63) u127 127),Z475,Z475⟩,⟨Z1393,(R Z7129 u40 40),Z1393,Z1393⟩,⟨(R u109 Z2356 109),(R (R (R Z7666 u40 40) u64 64) u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3764⟩,⟨⟨(R u68 Z600 68),Z6242,(R u68 Z600 68),(R u68 Z600 68)⟩,⟨(R u93 Z1492 93),Z7321,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2591 49),(R Z7765 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R (R (R (R Z4903 u62 62) u63 63) u126 126) u127 127)⟩,⟨⟨(R Z984 u81 81),(R Z6456 u88 88),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u36 Z1821 36),(R (R (R Z7445 u16 16) u40 40) u80 80),(R u36 Z1821 36),(R u36 Z1821 36)⟩,Z2877,(R (R Z5206 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5266 u62 62) u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u68 Z1025 68),(R Z6538 u40 40),(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u109 Z2115 109),(R (R (R Z7465 u16 16) u40 40) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨(R Z296 u102 102),(R (R Z5498 u63 63) u127 127),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1221,(R (R Z6981 u64 64) u88 88),Z1221,Z1221⟩,⟨(R u36 Z2253 36),(R Z7589 u40 40),(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3500⟩,⟨⟨Z507,Z6062,Z507,Z507⟩,⟨Z1419,(R (R Z7189 u16 16) u80 80),Z1419,Z1419⟩,⟨Z2466,Z7699,Z2466,Z2466⟩,Z4744⟩,⟨⟨(R Z721 u80 80),(R (R Z6308 u16 16) u80 80),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1553,Z7380,Z1553,Z1553⟩,⟨(R Z2676 u124 124),Z7788,(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z5005⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5323,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1114,Z6594,Z1114,Z1114⟩,⟨Z2176,(R (R Z7484 u16 16) u80 80),Z2176,Z2176⟩,(R u60 Z3060 60)⟩,⟨⟨Z343,(R (R Z5582 u62 62) u126 126),Z343,Z343⟩,⟨Z1327,Z7016,Z1327,Z1327⟩,⟨(R (R Z2293 u100 100) u124 124),Z7620,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,Z3614⟩,⟨⟨Z545,(R (R Z6110 u16 16) u80 80),Z545,Z545⟩,⟨Z1441,(R Z7257 u40 40),Z1441,Z1441⟩,⟨(R u113 Z2512 113),Z7721,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z4792⟩,⟨⟨(R Z905 u17 17),(R (R (R Z6347 u16 16) u64 64) u80 80),(R Z905 u17 17),(R Z905 u17 17)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z7414 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2773,(R Z7808 u40 40),Z2773,Z2773⟩,(R (R Z5086 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u68 Z178 68),Z5367,(R u68 Z178 68),(R u68 Z178 68)⟩,⟨Z1158,Z6701,Z1158,Z1158⟩,⟨Z2209,(R Z7509 u88 88),Z2209,Z2209⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z5661 u62 62) u126 126),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1357,(R (R Z7078 u16 16) u80 80),Z1357,Z1357⟩,⟨(R u109 Z2323 109),(R (R Z7651 u64 64) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3719⟩,⟨⟨Z564,Z6156,Z564,Z564⟩,⟨(R u29 Z1470 29),(R (R (R Z7299 u16 16) u40 40) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2556 113),(R Z7746 u40 40),(R u113 Z2556 113),(R u113 Z2556 113)⟩,(R (R Z4837 u63 63) u127 127)⟩,⟨⟨Z936,(R Z6404 u88 88),Z936,Z936⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z7432 u16 16) u80 80) u88 88),(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7836 u64 64),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩,(R (R Z5176 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5427,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1205,(R (R Z6944 u16 16) u80 80),Z1205,Z1205⟩,⟨Z2236,Z7552,Z2236,Z2236⟩,Z3433⟩,⟨⟨Z488,(R (R Z5845 u62 62) u126 126),Z488,Z488⟩,⟨Z1400,(R Z7137 u40 40),Z1400,Z1400⟩,⟨(R u45 Z2383 45),(R Z7671 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3830⟩,⟨⟨Z607,Z6260,Z607,Z607⟩,⟨(R u93 Z1496 93),(R Z7336 u88 88),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2605 113),(R Z7771 u40 40),(R u113 Z2605 113),(R u113 Z2605 113)⟩,(R (R Z4920 u63 63) u127 127)⟩,⟨⟨Z989,(R Z6468 u88 88),Z989,Z989⟩,⟨(R (R (R Z1920 u97 97) u102 102) u103 103),(R (R Z7449 u16 16) u80 80),(R (R (R Z1920 u97 97) u102 102) u103 103),(R (R (R Z1920 u97 97) u102 102) u103 103)⟩,(R Z2888 u88 88),(R (R Z5220 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z5297 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1037 u88 88),Z6556,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z2133 u97 97),(R (R Z7469 u16 16) u80 80),(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z2999⟩,⟨⟨Z300,(R (R (R (R Z5508 u62 62) u63 63) u126 126) u127 127),Z300,Z300⟩,⟨(R u29 Z1255 29),(R Z6993 u40 40),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u36 Z2257 36),(R Z7604 u64 64),(R u36 Z2257 36),(R u36 Z2257 36)⟩,Z3512⟩,⟨⟨Z511,(R Z6070 u40 40),Z511,Z511⟩,⟨(R u60 Z1423 60),(R (R Z7193 u16 16) u80 80),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2473,(R Z7706 u40 40),Z2473,Z2473⟩,Z4761⟩,⟨⟨(R Z746 u16 16),(R (R Z6316 u16 16) u80 80),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1565 29),(R (R Z7398 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2680 u100 100) u124 124),(R Z7795 u64 64),(R (R Z2680 u100 100) u124 124),(R (R Z2680 u100 100) u124 124)⟩,(R (R Z5041 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5329,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1128,(R Z6608 u40 40),Z1128,Z1128⟩,⟨Z2183,(R (R (R Z7488 u16 16) u64 64) u80 80),Z2183,Z2183⟩,(R u60 Z3067 60)⟩,⟨⟨(R Z350 u103 103),(R (R Z5596 u62 62) u126 126),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1333,(R (R Z7038 u16 16) u80 80),Z1333,Z1333⟩,⟨(R u45 Z2302 45),(R (R Z7635 u40 40) u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3618⟩,⟨⟨Z550,(R Z6124 u88 88),Z550,Z550⟩,⟨Z1447,(R Z7266 u40 40),Z1447,Z1447⟩,⟨(R u49 Z2525 49),(R Z7731 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z4802⟩,⟨⟨Z920,(R Z6356 u88 88),Z920,Z920⟩,⟨Z1639,(R (R Z7418 u16 16) u80 80),Z1639,Z1639⟩,⟨(R (R Z2784 u102 102) u126 126),Z7818,(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩,(R (R Z5100 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u68 Z188 68),Z5399,(R u68 Z188 68),(R u68 Z188 68)⟩,⟨Z1190,(R Z6900 u64 64),Z1190,Z1190⟩,⟨Z2217,Z7517,Z2217,Z2217⟩,Z3325⟩,⟨⟨(R u65 Z440 65),(R (R Z5704 u63 63) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1368,(R Z7099 u40 40),Z1368,Z1368⟩,⟨(R u109 Z2328 109),(R Z7655 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3739⟩,⟨⟨Z575,(R (R Z6176 u16 16) u80 80),Z575,Z575⟩,⟨(R u93 Z1484 93),(R (R Z7305 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2575,(R Z7753 u64 64),Z2575,Z2575⟩,Z4855⟩,⟨⟨(R Z959 u17 17),Z6416,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u39 (R u36 Z1771 36) 39),(R (R (R Z7436 u16 16) u40 40) u80 80),(R u39 (R u36 Z1771 36) 39),(R u39 (R u36 Z1771 36) 39)⟩,⟨Z2847,(R Z7842 u64 64),Z2847,Z2847⟩,(R (R (R (R Z5192 u62 62) u63 63) u126 126) u127 127)⟩⟩,⟨⟨⟨(R u38 Z262 38),(R (R Z5441 u62 62) u126 126),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1209,Z6950,Z1209,Z1209⟩,⟨Z2240,(R Z7563 u64 64),Z2240,Z2240⟩,Z3454⟩,⟨⟨Z495,(R (R (R (R Z5862 u62 62) u63 63) u126 126) u127 127),Z495,Z495⟩,⟨Z1407,(R Z7145 u40 40),Z1407,Z1407⟩,⟨(R u45 Z2395 45),(R Z7676 u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3863⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6272,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1501 29),Z7351,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2615 113),(R (R Z7775 u40 40) u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z4939⟩,⟨⟨Z994,(R Z6478 u88 88),Z994,Z994⟩,⟨(R (R u38 (R Z1948 u37 37) 38) u40 40),(R (R (R Z7453 u16 16) u40 40) u80 80),(R (R u38 (R Z1948 u37 37) 38) u40 40),(R (R u38 (R Z1948 u37 37) 38) u40 40)⟩,(R u113 Z2921 113),Z5228⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5246 u63 63) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1004,Z6508,Z1004,Z1004⟩,⟨(R (R (R Z2077 u100 100) u102 102) u103 103),(R (R Z7458 u16 16) u80 80),(R (R (R Z2077 u100 100) u102 102) u103 103),(R (R (R Z2077 u100 100) u102 102) u103 103)⟩,Z2942⟩,⟨⟨Z281,(R (R Z5453 u63 63) u127 127),Z281,Z281⟩,⟨Z1214,(R Z6970 u64 64),Z1214,Z1214⟩,⟨(R u60 Z2245 60),(R Z7572 u88 88),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3463⟩,⟨⟨Z500,Z6034,Z500,Z500⟩,⟨Z1412,Z7153,Z1412,Z1412⟩,⟨Z2435,(R Z7689 u40 40),Z2435,Z2435⟩,Z3881⟩,⟨⟨Z671,(R (R Z6294 u16 16) u80 80),Z671,Z671⟩,⟨(R u29 Z1508 29),(R Z7362 u40 40),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u60 (R u36 Z2645 36) 60),Z7780,(R u60 (R u36 Z2645 36) 60),(R u60 (R u36 Z2645 36) 60)⟩,(R (R Z4977 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R (R Z5312 u62 62) u63 63) u126 126) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1082 93),Z6574,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2156,(R (R Z7474 u16 16) u80 80),Z2156,Z2156⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R u39 Z320 39),Z5535,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u93 Z1293 93),Z7003,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2269,(R Z7609 u40 40),Z2269,Z2269⟩,Z3564⟩,⟨⟨Z531,Z6082,Z531,Z531⟩,⟨(R u60 Z1428 60),(R (R Z7199 u16 16) u80 80),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R Z2485 u80 80),Z7712,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z4773⟩,⟨⟨(R Z771 u80 80),(R (R Z6328 u16 16) u80 80),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1590 93),(R (R Z7405 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2719 113),(R Z7801 u40 40),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z5058⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5341,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1143 u88 88),(R Z6624 u40 40),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2188,Z7495,Z2188,Z2188⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R (R (R Z375 u4 4) u16 16) u40 40),(R (R Z5636 u62 62) u126 126),(R (R (R Z375 u4 4) u16 16) u40 40),(R (R (R Z375 u4 4) u16 16) u40 40)⟩,⟨Z1345,(R (R Z7071 u16 16) u80 80),Z1345,Z1345⟩,⟨(R u109 Z2316 109),(R (R Z7642 u64 64) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3675⟩,⟨⟨Z557,(R Z6138 u40 40),Z557,Z557⟩,⟨Z1460,Z7280,Z1460,Z1460⟩,⟨(R u113 Z2549 113),Z7739,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z4815⟩,⟨⟨Z927,Z6378,Z927,Z927⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R (R Z7424 u16 16) u80 80) u88 88),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R Z2809 u63 63),Z7823,(R Z2809 u63 63),(R Z2809 u63 63)⟩,Z5116⟩⟩,⟨⟨⟨(R (R u68 Z193 68) u100 100),(R (R Z5413 u62 62) u126 126),(R (R u68 Z193 68) u100 100),(R (R u68 Z193 68) u100 100)⟩,⟨(R Z1197 u88 88),(R (R Z6936 u16 16) u80 80),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2224,Z7534,Z2224,Z2224⟩,Z3393⟩,⟨⟨Z459,Z5739,Z459,Z459⟩,⟨Z1388,(R (R Z7117 u64 64) u88 88),Z1388,Z1388⟩,⟨(R u45 (R u38 Z2334 38) 45),(R (R Z7663 u40 40) u88 88),(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,Z3761⟩,⟨⟨(R (R Z591 u4 4) u16 16),(R Z6204 u40 40),(R (R Z591 u4 4) u16 16),(R (R Z591 u4 4) u16 16)⟩,⟨(R u93 Z1489 93),Z7313,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2586 49),Z7759,(R u49 Z2586 49),(R u49 Z2586 49)⟩,(R (R Z4893 u63 63) u127 127)⟩,⟨⟨Z979,Z6434,Z979,Z979⟩,⟨(R (R Z1815 u97 97) u100 100),(R (R Z7442 u16 16) u80 80),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,Z2871,Z5201⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5257 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1018 68),Z6524,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R (R Z2081 u100 100) u103 103),(R (R (R Z7462 u16 16) u40 40) u80 80),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,Z2992⟩,⟨⟨Z290,(R (R Z5492 u62 62) u126 126),Z290,Z290⟩,⟨Z1218,(R Z6975 u88 88),Z1218,Z1218⟩,⟨(R u60 (R u36 Z2250 36) 60),Z7581,(R u60 (R u36 Z2250 36) 60),(R u60 (R u36 Z2250 36) 60)⟩,Z3489⟩,⟨⟨Z504,Z6046,Z504,Z504⟩,⟨Z1416,(R Z7169 u64 64),Z1416,Z1416⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z7696 u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z4738⟩,⟨⟨(R Z718 u80 80),(R (R (R Z6302 u16 16) u80 80) u88 88),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1531 93),(R Z7371 u40 40),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2661,Z7785,Z2661,Z2661⟩,(R (R Z4989 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5316,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1107,Z6586,Z1107,Z1107⟩,⟨Z2170,(R (R (R Z7478 u16 16) u64 64) u80 80),Z2170,Z2170⟩,(R u60 Z3054 60)⟩,⟨⟨Z332,(R (R Z5570 u62 62) u126 126),Z332,Z332⟩,⟨Z1321,(R Z7009 u40 40),Z1321,Z1321⟩,⟨(R (R Z2289 u100 100) u124 124),Z7614,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3579⟩,⟨⟨Z542,(R Z6098 u64 64),Z542,Z542⟩,⟨(R u60 Z1432 60),(R Z7240 u40 40),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u113 Z2507 113),(R Z7717 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z4785⟩,⟨⟨Z776,(R (R Z6340 u16 16) u80 80),Z776,Z776⟩,⟨Z1606,(R (R (R Z7410 u16 16) u64 64) u80 80),Z1606,Z1606⟩,⟨(R u38 Z2750 38),(R Z7805 u40 40),(R u38 Z2750 38),(R u38 Z2750 38)⟩,Z5073⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5359,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1148,Z6648,Z1148,Z1148⟩,⟨Z2199,(R Z7505 u88 88),Z2199,Z2199⟩,(R (R (R Z3311 u124 124) u126 126) u127 127)⟩,⟨⟨(R u68 Z380 68),(R (R Z5649 u63 63) u127 127),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1354,(R (R Z7075 u16 16) u80 80),Z1354,Z1354⟩,⟨(R u109 Z2320 109),(R Z7646 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3688⟩,⟨⟨Z561,Z6148,Z561,Z561⟩,⟨(R Z1465 u124 124),(R (R Z7296 u16 16) u80 80),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u113 Z2553 113),(R Z7743 u40 40),(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R (R Z4825 u63 63) u127 127)⟩,⟨⟨(R Z932 u81 81),Z6392,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u38 (R u36 Z1723 36) 38),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u38 (R u36 Z1723 36) 38),(R u38 (R u36 Z1723 36) 38)⟩,⟨(R Z2835 u127 127),Z7830,(R Z2835 u127 127),(R Z2835 u127 127)⟩,(R (R Z5137 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5420,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1202,(R (R Z6940 u16 16) u80 80),Z1202,Z1202⟩,⟨Z2231,Z7547,Z2231,Z2231⟩,Z3417⟩,⟨⟨Z478,(R (R Z5749 u63 63) u127 127),Z478,Z478⟩,⟨Z1394,Z7130,Z1394,Z1394⟩,⟨(R u109 Z2359 109),(R Z7667 u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3811⟩,⟨⟨Z601,(R Z6246 u88 88),Z601,Z601⟩,⟨(R u93 Z1493 93),Z7325,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2602 113),(R Z7767 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z4904⟩,⟨⟨(R Z985 u81 81),(R Z6458 u88 88),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u36 Z1826 36),(R (R Z7446 u16 16) u80 80),(R u36 Z1826 36),(R u36 Z1826 36)⟩,Z2878,(R (R Z5207 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z5267 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u68 Z1029 68),(R Z6540 u40 40),(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u109 Z2116 109),(R (R (R Z7466 u16 16) u40 40) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z2996 u124 124)⟩,⟨⟨(R Z297 u102 102),(R (R Z5501 u62 62) u126 126),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1223,(R Z6984 u40 40),Z1223,Z1223⟩,⟨(R u60 Z2254 60),(R Z7597 u40 40),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3501⟩,⟨⟨Z508,Z6064,Z508,Z508⟩,⟨(R u60 Z1420 60),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2467,Z7700,Z2467,Z2467⟩,(R (R Z4750 u63 63) u127 127)⟩,⟨⟨Z722,(R (R Z6310 u16 16) u80 80),Z722,Z722⟩,⟨(R u29 Z1554 29),Z7381,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2677 u100 100),(R Z7790 u64 64),(R Z2677 u100 100),(R Z2677 u100 100)⟩,(R (R Z5011 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5325 u62 62) u126 126),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1118,Z6596,Z1118,Z1118⟩,⟨Z2177,(R (R (R Z7485 u16 16) u64 64) u80 80),Z2177,Z2177⟩,(R u60 Z3061 60)⟩,⟨⟨Z347,(R (R Z5583 u63 63) u127 127),Z347,Z347⟩,⟨Z1328,Z7017,Z1328,Z1328⟩,⟨(R (R Z2294 u100 100) u124 124),(R Z7622 u64 64),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3615⟩,⟨⟨Z546,(R (R Z6112 u16 16) u80 80),Z546,Z546⟩,⟨Z1442,Z7258,Z1442,Z1442⟩,⟨(R u113 Z2515 113),(R Z7722 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R (R Z4797 u62 62) u126 126)⟩,⟨⟨(R Z906 u17 17),(R (R (R Z6348 u16 16) u64 64) u80 80),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R (R Z7415 u16 16) u40 40) u80 80),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R (R Z2781 u102 102) u126 126),(R Z7809 u40 40),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩,(R (R Z5087 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u68 Z179 68),Z5369,(R u68 Z179 68),(R u68 Z179 68)⟩,⟨Z1167,Z6703,Z1167,Z1167⟩,⟨Z2212,Z7513,Z2212,Z2212⟩,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨Z406,(R (R Z5662 u63 63) u127 127),Z406,Z406⟩,⟨Z1358,(R (R Z7079 u16 16) u80 80),Z1358,Z1358⟩,⟨(R u109 Z2324 109),(R (R Z7652 u40 40) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3733⟩,⟨⟨Z565,Z6162,Z565,Z565⟩,⟨(R u29 Z1473 29),(R (R Z7300 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2557 113),(R (R Z7747 u40 40) u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z4838⟩,⟨⟨Z941,Z6408,Z941,Z941⟩,⟨(R (R Z1762 u97 97) u100 100),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨Z2840,(R Z7839 u64 64),Z2840,Z2840⟩,(R (R Z5177 u63 63) u127 127)⟩⟩,⟨⟨⟨Z244,(R (R Z5429 u62 62) u126 126),Z244,Z244⟩,⟨Z1206,(R (R (R Z6945 u16 16) u64 64) u80 80),Z1206,Z1206⟩,⟨Z2237,Z7554,Z2237,Z2237⟩,Z3434⟩,⟨⟨Z489,(R (R Z5848 u62 62) u126 126),Z489,Z489⟩,⟨Z1402,Z7138,Z1402,Z1402⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z7672 u64 64) u88 88),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3854⟩,⟨⟨(R u68 Z611 68),(R Z6264 u40 40),(R u68 Z611 68),(R u68 Z611 68)⟩,⟨(R u93 Z1497 93),Z7344,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2612 113),(R Z7772 u40 40),(R u113 Z2612 113),(R u113 Z2612 113)⟩,(R (R Z4935 u62 62) u126 126)⟩,⟨⟨Z990,(R Z6470 u88 88),Z990,Z990⟩,⟨(R u38 Z1943 38),(R (R Z7450 u16 16) u80 80),(R u38 Z1943 38),(R u38 Z1943 38)⟩,(R Z2889 u88 88),(R (R Z5221 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z5299,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u29 Z1044 29),Z6560,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2136,(R (R Z7470 u16 16) u80 80),Z2136,Z2136⟩,(R u60 Z3009 60)⟩,⟨⟨Z303,Z5514,Z303,Z303⟩,⟨(R u93 Z1281 93),Z6994,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u60 Z2258 60),(R Z7605 u40 40),(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3531⟩,⟨⟨Z512,(R Z6072 u40 40),Z512,Z512⟩,⟨Z1424,(R (R (R Z7194 u16 16) u40 40) u80 80),Z1424,Z1424⟩,⟨Z2475,(R Z7707 u40 40),Z2475,Z2475⟩,(R (R Z4767 u63 63) u127 127)⟩,⟨⟨(R Z747 u16 16),(R (R (R Z6318 u16 16) u40 40) u80 80),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1567 29),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2682 49),(R Z7797 u40 40),(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R (R Z5046 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5334,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1131,(R Z6612 u40 40),Z1131,Z1131⟩,⟨Z2184,(R Z7489 u88 88),Z2184,Z2184⟩,(R u60 Z3068 60)⟩,⟨⟨(R Z351 u103 103),(R (R Z5597 u63 63) u127 127),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1335,(R (R Z7053 u16 16) u80 80),Z1335,Z1335⟩,⟨(R u45 (R Z2312 u37 37) 45),(R Z7636 u88 88),(R u45 (R Z2312 u37 37) 45),(R u45 (R Z2312 u37 37) 45)⟩,Z3619⟩,⟨⟨Z551,Z6130,Z551,Z551⟩,⟨Z1450,(R Z7269 u40 40),Z1450,Z1450⟩,⟨(R u49 Z2526 49),(R Z7732 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z4809⟩,⟨⟨Z921,Z6360,Z921,Z921⟩,⟨Z1645,(R (R Z7419 u16 16) u80 80),Z1645,Z1645⟩,⟨(R (R Z2785 u102 102) u126 126),Z7819,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩,(R (R Z5101 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u100 100),(R (R Z5401 u62 62) u126 126),(R (R u68 Z189 68) u100 100),(R (R u68 Z189 68) u100 100)⟩,⟨Z1192,(R (R Z6917 u16 16) u80 80),Z1192,Z1192⟩,⟨Z2219,(R Z7521 u64 64),Z2219,Z2219⟩,Z3333⟩,⟨⟨(R u65 Z441 65),(R (R (R (R Z5707 u62 62) u63 63) u126 126) u127 127),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1369,Z7100,Z1369,Z1369⟩,⟨Z2329,(R (R Z7659 u64 64) u88 88),Z2329,Z2329⟩,Z3756⟩,⟨⟨Z581,Z6180,Z581,Z581⟩,⟨(R u93 Z1485 93),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2576 49),Z7754,(R u49 Z2576 49),(R u49 Z2576 49)⟩,(R (R Z4857 u62 62) u126 126)⟩,⟨⟨(R Z960 u17 17),(R Z6420 u40 40),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u36 Z1774 36),(R (R Z7437 u16 16) u80 80),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨Z2853,(R Z7845 u64 64),Z2853,Z2853⟩,Z5193⟩⟩,⟨⟨⟨(R u38 Z263 38),(R (R Z5442 u63 63) u127 127),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1210,Z6952,Z1210,Z1210⟩,⟨Z2241,(R Z7565 u64 64),Z2241,Z2241⟩,Z3455⟩,⟨⟨Z496,(R (R Z5864 u62 62) u126 126),Z496,Z496⟩,⟨Z1408,(R Z7146 u40 40),Z1408,Z1408⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z7677 u64 64) u88 88),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3864⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6276,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1502 29),Z7353,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2616 113),Z7776,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4940⟩,⟨⟨Z996,(R Z6484 u88 88),Z996,Z996⟩,⟨(R u39 Z1996 39),(R (R Z7454 u16 16) u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u113 Z2927 113),Z5231⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5247,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1007,Z6512,Z1007,Z1007⟩,⟨(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R Z7459 u16 16) u80 80),(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R (R Z2078 u100 100) u102 102) u103 103)⟩,Z2946⟩,⟨⟨Z284,Z5457,Z284,Z284⟩,⟨Z1215,(R Z6971 u88 88),Z1215,Z1215⟩,⟨Z2246,(R (R Z7577 u64 64) u88 88),Z2246,Z2246⟩,Z3464⟩,⟨⟨Z501,Z6036,Z501,Z501⟩,⟨Z1413,Z7154,Z1413,Z1413⟩,⟨(R (R Z2456 u40 40) u64 64),Z7690,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z4733⟩,⟨⟨(R Z693 u16 16),(R (R Z6296 u16 16) u80 80),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1527 93),Z7363,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u60 Z2646 60),(R Z7781 u64 64),(R u60 Z2646 60),(R u60 Z2646 60)⟩,(R (R Z4978 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5313,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1083 93),Z6576,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2159,(R (R Z7475 u16 16) u80 80),Z2159,Z2159⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z328,Z5538,Z328,Z328⟩,⟨(R u93 Z1299 93),Z7004,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2272,(R (R Z7611 u40 40) u64 64),Z2272,Z2272⟩,Z3566⟩,⟨⟨Z536,Z6084,Z536,Z536⟩,⟨(R u60 Z1429 60),(R (R Z7200 u16 16) u80 80),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R Z2486 u80 80),Z7713,(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z4777⟩,⟨⟨(R Z772 u80 80),(R (R Z6330 u16 16) u80 80),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1591 93),(R (R Z7406 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2726 113),(R (R Z7802 u40 40) u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z5069⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5350 u62 62) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1144 u88 88),Z6632,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2189,Z7498,Z2189,Z2189⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R (R Z5637 u63 63) u127 127),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1347,(R (R Z7072 u16 16) u80 80),Z1347,Z1347⟩,⟨(R u109 Z2317 109),(R Z7643 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3679⟩,⟨⟨Z558,(R Z6140 u40 40),Z558,Z558⟩,⟨(R Z1462 u124 124),(R Z7282 u64 64),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u113 Z2550 113),(R Z7740 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z4819⟩,⟨⟨Z929,Z6382,Z929,Z929⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R (R Z7425 u16 16) u80 80) u88 88),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2817,Z7824,Z2817,Z2817⟩,(R (R Z5125 u62 62) u126 126)⟩⟩,⟨⟨⟨Z194,(R (R Z5414 u63 63) u127 127),Z194,Z194⟩,⟨(R Z1198 u88 88),(R (R Z6937 u16 16) u80 80),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2225,Z7537,Z2225,Z2225⟩,Z3394⟩,⟨⟨Z471,(R (R Z5741 u62 62) u126 126),Z471,Z471⟩,⟨Z1390,(R Z7127 u64 64),Z1390,Z1390⟩,⟨(R u45 Z2336 45),(R (R Z7664 u40 40) u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3762⟩,⟨⟨(R u68 Z593 68),Z6224,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u93 Z1490 93),Z7314,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2588 49),Z7760,(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R (R Z4897 u63 63) u127 127)⟩,⟨⟨Z980,Z6440,Z980,Z980⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R (R Z7443 u16 16) u64 64) u80 80),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,Z2872,Z5202⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5261,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u68 Z1023 68),Z6528,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨(R u45 Z2084 45),(R (R (R Z7463 u16 16) u40 40) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨Z294,(R (R Z5493 u63 63) u127 127),Z294,Z294⟩,⟨Z1219,(R Z6976 u88 88),Z1219,Z1219⟩,⟨(R u36 Z2251 36),Z7582,(R u36 Z2251 36),(R u36 Z2251 36)⟩,Z3491⟩,⟨⟨Z505,Z6048,Z505,Z505⟩,⟨(R u60 Z1417 60),(R (R Z7173 u16 16) u80 80),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z7697 u40 40),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z4739⟩,⟨⟨(R Z719 u80 80),(R (R (R Z6304 u16 16) u80 80) u88 88),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1532 93),(R (R Z7376 u40 40) u64 64),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2667,(R Z7786 u64 64),Z2667,Z2667⟩,Z4991⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5321,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1108,Z6588,Z1108,Z1108⟩,⟨Z2172,(R (R Z7481 u16 16) u80 80),Z2172,Z2172⟩,(R u60 Z3055 60)⟩,⟨⟨Z334,(R (R Z5576 u63 63) u127 127),Z334,Z334⟩,⟨Z1322,(R Z7010 u40 40),Z1322,Z1322⟩,⟨(R Z2291 u124 124),Z7616,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3589⟩,⟨⟨Z543,(R Z6100 u64 64),Z543,Z543⟩,⟨(R u60 Z1433 60),Z7245,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u113 Z2508 113),Z7718,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z4787⟩,⟨⟨Z883,(R (R Z6344 u16 16) u80 80),Z883,Z883⟩,⟨(R Z1627 u16 16),(R (R (R Z7411 u16 16) u80 80) u88 88),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R Z2756 u62 62),(R Z7806 u40 40),(R Z2756 u62 62),(R Z2756 u62 62)⟩,Z5081⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5361 u62 62) u126 126),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1154,Z6676,Z1154,Z1154⟩,⟨Z2204,(R Z7506 u88 88),Z2204,Z2204⟩,(R (R (R Z3312 u124 124) u126 126) u127 127)⟩,⟨⟨(R u68 Z386 68),(R (R (R (R Z5652 u62 62) u63 63) u126 126) u127 127),(R u68 Z386 68),(R u68 Z386 68)⟩,⟨Z1355,(R (R Z7076 u16 16) u80 80),Z1355,Z1355⟩,⟨(R u109 Z2321 109),(R Z7647 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3708⟩,⟨⟨Z562,Z6154,Z562,Z562⟩,⟨(R u29 Z1468 29),(R (R Z7297 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2554 113),(R Z7744 u40 40),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z4831⟩,⟨⟨(R Z933 u81 81),Z6396,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R (R Z7429 u16 16) u80 80) u88 88),(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R (R Z1759 u97 97) u100 100) u102 102)⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z7831 u64 64),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩,Z5141⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5424,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1203,(R (R Z6941 u16 16) u80 80),Z1203,Z1203⟩,⟨Z2232,Z7550,Z2232,Z2232⟩,Z3427⟩,⟨⟨Z483,(R (R (R (R Z5752 u62 62) u63 63) u126 126) u127 127),Z483,Z483⟩,⟨Z1395,Z7131,Z1395,Z1395⟩,⟨(R u109 Z2362 109),(R Z7668 u88 88),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3821⟩,⟨⟨(R u68 Z605 68),Z6256,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u93 Z1494 93),Z7326,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2603 113),(R Z7769 u40 40),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z4910⟩,⟨⟨(R Z986 u81 81),(R Z6460 u88 88),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u36 Z1832 36),(R (R Z7447 u16 16) u80 80),(R u36 Z1832 36),(R u36 Z1832 36)⟩,Z2880,Z5208⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5294,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u68 Z1031 68),Z6544,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u109 Z2121 109),(R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z2997 u126 126)⟩,⟨⟨(R Z298 u102 102),(R (R Z5504 u62 62) u126 126),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1224,Z6987,Z1224,Z1224⟩,⟨Z2255,Z7598,Z2255,Z2255⟩,Z3503⟩,⟨⟨Z509,Z6066,Z509,Z509⟩,⟨Z1421,(R (R Z7191 u16 16) u80 80),Z1421,Z1421⟩,⟨Z2469,Z7703,Z2469,Z2469⟩,Z4751⟩,⟨⟨Z724,(R (R Z6312 u16 16) u80 80),Z724,Z724⟩,⟨(R u29 Z1555 29),Z7386,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2678 u100 100) u124 124),(R Z7793 u64 64),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩,Z5036⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5326 u63 63) u127 127),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1119,(R Z6600 u64 64),Z1119,Z1119⟩,⟨Z2178,(R (R Z7486 u16 16) u80 80),Z2178,Z2178⟩,(R u60 Z3062 60)⟩,⟨⟨(R Z348 u103 103),(R (R (R (R Z5586 u62 62) u63 63) u126 126) u127 127),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1330,(R Z7021 u64 64),Z1330,Z1330⟩,⟨(R u45 Z2297 45),(R Z7626 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3616⟩,⟨⟨Z547,Z6118,Z547,Z547⟩,⟨Z1444,(R Z7264 u64 64),Z1444,Z1444⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z7726 u64 64),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,(R (R Z4798 u63 63) u127 127)⟩,⟨⟨(R Z907 u17 17),Z6350,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z7416 u16 16) u80 80),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R Z2782 u126 126),(R (R Z7816 u40 40) u64 64),(R Z2782 u126 126),(R Z2782 u126 126)⟩,Z5088⟩⟩,⟨⟨⟨(R u68 Z181 68),(R (R Z5371 u62 62) u126 126),(R u68 Z181 68),(R u68 Z181 68)⟩,⟨Z1186,(R (R Z6886 u16 16) u80 80),Z1186,Z1186⟩,⟨Z2213,Z7515,Z2213,Z2213⟩,Z3317⟩,⟨⟨(R u1 Z408 1),(R (R Z5696 u62 62) u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1359,(R (R Z7080 u16 16) u80 80),Z1359,Z1359⟩,⟨(R u109 Z2325 109),(R Z7653 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3735⟩,⟨⟨Z568,Z6164,Z568,Z568⟩,⟨(R u29 Z1476 29),(R (R Z7301 u16 16) u80 80),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2558 113),Z7749,(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R (R Z4847 u62 62) u126 126)⟩,⟨⟨(R Z957 u17 17),Z6410,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1765,(R (R Z7434 u16 16) u80 80),Z1765,Z1765⟩,⟨Z2841,Z7840,Z2841,Z2841⟩,(R (R Z5182 u63 63) u127 127)⟩⟩,⟨⟨⟨Z247,(R (R Z5430 u63 63) u127 127),Z247,Z247⟩,⟨Z1207,Z6948,Z1207,Z1207⟩,⟨Z2238,(R Z7556 u64 64),Z2238,Z2238⟩,Z3451⟩,⟨⟨Z491,(R (R (R (R Z5852 u62 62) u63 63) u126 126) u127 127),Z491,Z491⟩,⟨Z1405,Z7139,Z1405,Z1405⟩,⟨(R u45 Z2386 45),(R Z7673 u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3860⟩,⟨⟨(R Z614 u80 80),Z6268,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1499 93),Z7346,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2613 113),(R Z7773 u40 40),(R u113 Z2613 113),(R u113 Z2613 113)⟩,(R (R Z4936 u63 63) u127 127)⟩,⟨⟨Z991,(R Z6472 u88 88),Z991,Z991⟩,⟨(R (R u38 (R Z1945 u37 37) 38) u40 40),(R (R Z7451 u16 16) u80 80),(R (R u38 (R Z1945 u37 37) 38) u40 40),(R (R u38 (R Z1945 u37 37) 38) u40 40)⟩,(R Z2891 u88 88),Z5223⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5302 u63 63) u127 127),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u93 Z1070 93),Z6564,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2150,(R (R Z7471 u16 16) u80 80),Z2150,Z2150⟩,Z3041⟩,⟨⟨Z308,(R (R Z5520 u63 63) u127 127),Z308,Z308⟩,⟨(R u93 Z1286 93),Z6995,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u60 (R u36 Z2259 36) 60),(R Z7606 u40 40),(R u60 (R u36 Z2259 36) 60),(R u60 (R u36 Z2259 36) 60)⟩,Z3545⟩,⟨⟨Z518,Z6074,Z518,Z518⟩,⟨Z1425,(R (R Z7195 u16 16) u80 80),Z1425,Z1425⟩,⟨Z2478,(R Z7709 u40 40),Z2478,Z2478⟩,Z4768⟩,⟨⟨(R Z748 u16 16),(R (R (R Z6320 u16 16) u40 40) u80 80),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1580 93),(R (R Z7400 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2708 113),(R Z7798 u40 40),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R (R Z5050 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5336,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1139,(R Z6614 u40 40),Z1139,Z1139⟩,⟨Z2185,Z7490,Z2185,Z2185⟩,(R u60 Z3072 60)⟩,⟨⟨(R Z352 u103 103),Z5601,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1336,(R (R Z7068 u16 16) u80 80),Z1336,Z1336⟩,⟨(R u109 Z2313 109),(R Z7637 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3620⟩,⟨⟨Z554,Z6132,Z554,Z554⟩,⟨Z1451,(R (R Z7271 u40 40) u64 64),Z1451,Z1451⟩,⟨(R u49 Z2529 49),(R Z7733 u40 40),(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R (R Z4811 u62 62) u126 126)⟩,⟨⟨Z922,Z6362,Z922,Z922⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z7421 u16 16) u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R (R Z2786 u102 102) u126 126),Z7820,(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩,Z5104⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),Z5404,(R (R u68 Z190 68) u100 100),(R (R u68 Z190 68) u100 100)⟩,⟨Z1193,(R (R Z6932 u16 16) u80 80),Z1193,Z1193⟩,⟨Z2220,Z7525,Z2220,Z2220⟩,Z3335⟩,⟨⟨(R u65 Z446 65),Z5732,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1380,(R Z7106 u64 64),Z1380,Z1380⟩,⟨(R u45 Z2330 45),(R (R Z7660 u40 40) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3758⟩,⟨⟨(R (R Z586 u4 4) u16 16),Z6192,(R (R Z586 u4 4) u16 16),(R (R Z586 u4 4) u16 16)⟩,⟨(R u93 Z1486 93),Z7307,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2577 49),Z7755,(R u49 Z2577 49),(R u49 Z2577 49)⟩,(R (R Z4858 u63 63) u127 127)⟩,⟨⟨Z967,Z6424,Z967,Z967⟩,⟨(R (R (R Z1812 u97 97) u100 100) u103 103),(R (R Z7438 u16 16) u80 80),(R (R (R Z1812 u97 97) u100 100) u103 103),(R (R (R Z1812 u97 97) u100 100) u103 103)⟩,⟨Z2867,(R Z7847 u64 64),Z2867,Z2867⟩,Z5194⟩⟩,⟨⟨⟨(R u38 Z267 38),Z5447,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1211,Z6956,Z1211,Z1211⟩,⟨Z2242,(R Z7567 u88 88),Z2242,Z2242⟩,Z3458⟩,⟨⟨Z497,(R (R Z5865 u63 63) u127 127),Z497,Z497⟩,⟨Z1409,(R Z7148 u40 40),Z1409,Z1409⟩,⟨(R u109 Z2409 109),(R (R Z7681 u64 64) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3866⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6278,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1503 29),(R Z7354 u40 40),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2617 113),Z7777,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4941⟩,⟨⟨Z998,Z6496,Z998,Z998⟩,⟨(R (R u39 (R Z1999 u37 37) 39) u40 40),(R (R Z7455 u16 16) u80 80),(R (R u39 (R Z1999 u37 37) 39) u40 40),(R (R u39 (R Z1999 u37 37) 39) u40 40)⟩,(R u113 Z2933 113),(R (R Z5233 u62 62) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24439 ok24439)
