import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s18780 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918828887084204062) (lf 57349) (lf 57349)) (node (lf 1466419) (lf 131954818023496) (lf 1466419) (lf 1466419)) (lf 15906676901) (lf 3359035)) (node (node (lf 900812293645844612) (lf 1135039055815114782) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1663171) (lf 91268592222216) (lf 1663171) (lf 1663171)) (lf 130307900154029) (lf 3408255)) (node (node (lf 14295670933) (lf 9150395803058917769260) (lf 14295670933) (lf 14295670933)) (node (lf 114912724033677) (lf 114362363281476) (lf 114912724033677) (lf 114912724033677)) (lf 139104933028021) (lf 963877534721294388)) (node (node (lf 8486322024707295297670) (lf 112161863598126) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1827037) (lf 210015244697694) (lf 963865983540641808))) (node (node (node (lf 7158066364012550996100) (lf 1080959575597105182) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7852171285) (lf 963882476886474828) (lf 7852171285) (lf 7852171285)) (lf 16577781959) (lf 3342667)) (node (node (lf 5167751181) (lf 7895990182247599030312) (lf 5167751181) (lf 5167751181)) (node (lf 127008023060679) (lf 114358605185036) (lf 127008023060679) (lf 127008023060679)) (lf 69826572574767) (lf 13087014928)) (node (node (lf 1237129) (lf 900814489917128748) (lf 1237129) (lf 1237129)) (node (lf 53331750363153) (lf 1949806) (lf 53331750363153) (lf 53331750363153)) (lf 69827109511255) (lf 16913031292)) (node (node (lf 128104447385737) (lf 8855392014166615818286) (lf 128104447385737) (lf 128104447385737)) (lf 761933) (lf 3449251) (lf 954863182198259728))) (node (node (node (lf 13221666949) (lf 954873077803057182) (lf 13221666949) (lf 13221666949)) (node (lf 65424633258023) (lf 17046683744) (lf 65424633258023) (lf 65424633258023)) (lf 136904835899561) (lf 3514795)) (node (node (lf 25840603750407) (lf 8855337967672552390696) (lf 25840603750407) (lf 25840603750407)) (node (lf 12101532530700077006856) (lf 108861181181966) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 13577312605488510992464) (lf 139646432731166)) (node (node (lf 1351843) (lf 139649520484396) (lf 1351843) (lf 1351843)) (lf 12544308438262509879364) (lf 140204310421687) (lf 131948911771664)) (node (node (lf 11068316684945203691532) (lf 9372080992216517935150) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 1585320401457348688) (lf 3375389) (lf 14227767312))) (node (node (node (lf 11208351879) (lf 16912449566) (lf 11208351879) (lf 11208351879)) (node (lf 417835) (lf 1144046255204073568) (lf 417835) (lf 417835)) (lf 1071986469458493610) (lf 3482023)) (node (node (lf 12013707411) (lf 6715398563727063498796) (lf 12013707411) (lf 12013707411)) (node (lf 5167996939) (lf 129753378816036) (lf 5167996939) (lf 5167996939)) (lf 66528306159701) (lf 107213927219244)) (node (node (lf 8412526037914533249156) (lf 810743596881182766) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 12618104422856248672326) (lf 136905708437736) (lf 783720896249823248)) (node (node (lf 1360147563759878158) (lf 9298239976024551850036) (lf 1360147563759878158) (lf 1360147563759878158)) (lf 1990851) (lf 3244331) (lf 1135043453861691408)))) (node (node (node (node (lf 1106053) (lf 94564442800158) (lf 1106053) (lf 1106053)) (node (lf 12148170899) (lf 8855392028460266979400) (lf 12148170899) (lf 12148170899)) (lf 7449944167) (lf 3522875)) (node (node (lf 9597722763) (lf 6715389554328785485864) (lf 9597722763) (lf 9597722763)) (node (lf 55531042086981) (lf 114358336749576) (lf 55531042086981) (lf 55531042086981)) (lf 139104396091565) (lf 94560953065488)) (node (node (lf 47830836371475) (lf 7527091331768779194412) (lf 47830836371475) (lf 47830836371475)) (node (lf 8707854109071898132676) (lf 114362497499206) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 139104664461525) (lf 13691805772)) (node (node (lf 2751782921) (lf 8855355985369596788782) (lf 2751782921) (lf 2751782921)) (lf 1827019) (lf 17114775774) (lf 1144009971319816208))) (node (node (node (lf 4630585349) (lf 900818886352863262) (lf 4630585349) (lf 4630585349)) (node (lf 134702322573477) (lf 9372026965513663807564) (lf 134702322573477) (lf 134702322573477)) (lf 66528037642343) (lf 3391829)) (node (node (lf 94567463469188) (lf 9297942731852075089960) (lf 94567463469188) (lf 94567463469188)) (node (lf 1035937878814244998) (lf 81373390077966) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 140203907735727) (lf 138546786885648)) (node (node (lf 156136825323532) (lf 7896125292435443646508) (lf 156136825323532) (lf 156136825323532)) (lf 14027423944) (lf 69826975162455) (lf 131954482479200)) (node (node (lf 3154485291) (lf 8855401021365870575662) (lf 3154485291) (lf 3154485291)) (lf 16980353229) (lf 3211529) (lf 1144014369366392848))) (node (node (node (lf 1543577607) (lf 1144024264971190302) (lf 1543577607) (lf 1543577607)) (node (lf 100617260679318) (lf 1080980466318442580) (lf 100617260679318) (lf 100617260679318)) (lf 9150666052579048063144) (lf 3260771)) (node (node (lf 95667109314694) (lf 11275075624) (lf 95667109314694) (lf 95667109314694)) (node (lf 114912455614601) (lf 1163278) (lf 114912455614601) (lf 114912455614601)) (lf 132507192107241) (lf 918841537642201128)) (node (node (lf 1351717) (lf 8855401020266358947884) (lf 1351717) (lf 1351717)) (lf 117112149942421) (lf 140204310192311) (lf 774711497837576208)) (node (node (lf 11611234469) (lf 918833286473154612) (lf 11611234469) (lf 11611234469)) (lf 827427) (lf 3490077) (lf 16643981328))) (node (node (node (lf 7305658333200028598407) (lf 1080980466318344222) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4094074925) (lf 9372081028500401651824) (lf 4094074925) (lf 4094074925)) (lf 68727060930661) (lf 3252619)) (node (node (lf 1220629) (lf 7822203208151649861676) (lf 1220629) (lf 1220629)) (node (lf 1679437) (lf 107763280150566) (lf 1679437) (lf 1679437)) (lf 68727597867061) (lf 1144021519279570988)) (node (node (lf 30239724199943) (lf 7822239238048180518958) (lf 30239724199943) (lf 30239724199943)) (lf 1108007568553951430) (lf 2072701) (lf 918828887084204048)) (node (node (lf 16040452267) (lf 12214599734) (lf 16040452267) (lf 16040452267)) (lf 7047258181) (lf 3391789) (lf 783718697226534942)))) (node (node (node (node (lf 1138823) (lf 1144008871808172062) (lf 1138823) (lf 1138823)) (node (lf 8929043885775664726162) (lf 9372081006510169096264) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 6912794663) (lf 3293509)) (node (node (lf 1140957195) (lf 7895981175048344272936) (lf 1140957195) (lf 1140957195)) (node (lf 97926681115943859833552900) (lf 6051171644292049518604) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 139104127393965) (lf 100059182293008)) (node (node (lf 10256777044238822162438) (lf 819749696624312364) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8707854107422429315212) (lf 134154378182736) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 9298276040563618513108) (lf 1080976073842098252)) (node (node (lf 7046766629) (lf 116559910174766) (lf 7046766629) (lf 7046766629)) (lf 6510321749) (lf 3195139) (lf 12080021520))) (node (node (node (lf 9463472261) (lf 1116991671687872542) (lf 9463472261) (lf 9463472261)) (node (lf 134152566751396) (lf 138552693194836) (lf 134152566751396) (lf 134152566751396)) (lf 62129453998121) (lf 3424599)) (node (node (lf 112161729912964) (lf 8855247895680004816936) (lf 112161729912964) (lf 112161729912964)) (node (lf 44535120453701) (lf 8560027918612425900046) (lf 44535120453701) (lf 44535120453701)) (lf 1080995317913796782) (lf 107213658325022)) (node (node (lf 157232243326990) (lf 9298077842039919706156) (lf 157232243326990) (lf 157232243326990)) (lf 5839167571) (lf 136905775538359) (lf 94560953024528)) (node (node (lf 15772000427) (lf 1080959575597514798) (lf 15772000427) (lf 15772000427)) (lf 6510338079) (lf 3244303) (lf 1135017065582231568))) (node (node (node (lf 4764852231) (lf 112156629106718) (lf 4764852231) (lf 4764852231)) (node (lf 3691421737) (lf 1117010363385905238) (lf 3691421737) (lf 3691421737)) (lf 7449976939) (lf 3211625)) (node (node (lf 44531361898505) (lf 963862685677174824) (lf 44531361898505) (lf 44531361898505)) (node (lf 128106595131529) (lf 1212436) (lf 128106595131529) (lf 128106595131529)) (lf 16175177961) (lf 819749693805658147)) (node (node (lf 99517413531813) (lf 1116987273641721900) (lf 99517413531813) (lf 99517413531813)) (lf 1098999269653364932) (lf 9150697582724241866934) (lf 900812289282998288)) (node (node (lf 15906218149) (lf 131953475846196) (lf 15906218149) (lf 15906218149)) (lf 1925349) (lf 3440927) (lf 1117009263874179088))) (node (node (node (lf 22541129293829) (lf 1080981565829988382) (lf 22541129293829) (lf 22541129293829)) (node (lf 8389107757) (lf 76974940848136) (lf 8389107757) (lf 8389107757)) (lf 62129722466349) (lf 3375485)) (node (node (lf 5704425477) (lf 9150368781461153497132) (lf 5704425477) (lf 5704425477)) (node (lf 59928820162573) (lf 114360350015526) (lf 59928820162573) (lf 59928820162573)) (lf 112434528969722038816768052) (lf 963865983540641827)) (node (node (lf 100616656707719) (lf 9150404811357684154414) (lf 100616656707719) (lf 100616656707719)) (lf 1108007568553853078) (lf 139104664527069) (lf 1116987273641295888)) (node (node (lf 1071952929991475342) (lf 1080963973644025910) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 7852564517) (lf 3408175) (lf 1080956277062172702)))) (node (node (node (node (lf 1204363) (lf 11677319198) (lf 1204363) (lf 1204363)) (node (lf 7852171315) (lf 131955086458956) (lf 7852171315) (lf 7852171315)) (lf 15638257831) (lf 3227975)) (node (node (lf 5167521805) (lf 9371720700947792756776) (lf 5167521805) (lf 5167521805)) (node (lf 8412634141899923931268) (lf 8707601870102859120652) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 69826572574827) (lf 286736)) (node (node (lf 14429642887) (lf 9371765739143089799212) (lf 14429642887) (lf 14429642887)) (node (lf 62128917192781) (lf 130855843250256) (lf 62128917192781) (lf 62128917192781)) (lf 9298262528114529304756) (lf 786499)) (node (node (lf 15637749927) (lf 136351119769646) (lf 15637749927) (lf 15637749927)) (lf 6241820749) (lf 3293443) (lf 1144013269854748688))) (node (node (node (lf 10000375941) (lf 100062001020958) (lf 10000375941) (lf 10000375941)) (node (lf 1499191) (lf 139652339056726) (lf 1499191) (lf 1499191)) (lf 136904835915977) (lf 3375457)) (node (node (lf 17043571204103) (lf 9150404808059149271080) (lf 17043571204103) (lf 17043571204103)) (node (lf 44535120453641) (lf 8707610878401625505806) (lf 44535120453641) (lf 44535120453641)) (lf 1974385) (lf 116561319460894)) (node (node (lf 303139) (lf 11543511084) (lf 303139) (lf 303139)) (lf 16309215443) (lf 136905775440087) (lf 109955994861584)) (node (node (lf 8633859947400709554314) (lf 9150666020136072118318) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 17114587351) (lf 3522833) (lf 1080976068271767568))) (node (node (node (lf 10134560903) (lf 14362001438) (lf 10134560903) (lf 10134560903)) (node (lf 171531867439156) (lf 9372026971011221946454) (lf 171531867439156) (lf 171531867439156)) (lf 16040960235) (lf 3285391)) (node (node (lf 1225023080250851336) (lf 1134999473396383784) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1044945627757707400) (lf 91270471270436) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16577896691) (lf 954870334929666092)) (node (node (lf 125905692565637) (lf 9298276000423524368428) (lf 125905692565637) (lf 125905692565637)) (lf 9003002017000365523092) (lf 8121147497) (lf 1080956277062172688)) (node (node (lf 1433647) (lf 1080962874132398132) (lf 1433647) (lf 1433647)) (lf 1990887) (lf 3195173) (lf 138546787385360))) (node (node (node (lf 9740205152083120300036) (lf 136347495694366) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 614467) (lf 7674485120582419595272) (lf 614467) (lf 614467)) (lf 139104396091627) (lf 3506557)) (node (node (lf 14295408787) (lf 7527082324569524437036) (lf 14295408787) (lf 14295408787)) (node (lf 100344827939109294114947084) (lf 135251071254566) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 139104664576213) (lf 1080971124630487086)) (node (node (lf 6715398561535624495238) (lf 109962840309806) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 778323) (lf 16980476124) (lf 900815587817930768)) (node (node (lf 1417385) (lf 112163608428616) (lf 1417385) (lf 1417385)) (lf 15638241477) (lf 3424565) (lf 783720896249823262))))) (node (node (node (node (node (lf 286727) (lf 11543085086) (lf 286727) (lf 286727)) (node (lf 3691421747) (lf 136352864600136) (lf 3691421747) (lf 3691421747)) (lf 16443547845) (lf 3391803)) (node (node (lf 1006739467) (lf 1144046255204073502) (lf 1006739467) (lf 1006739467)) (node (lf 1728707) (lf 107761266884616) (lf 1728707) (lf 1728707)) (lf 139104396091621) (lf 3506559)) (node (node (lf 954862087049461892) (lf 9297969755648862617644) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 130306155323533) (lf 127556503011396) (lf 130306155323533) (lf 130306155323533)) (lf 136905641205973) (lf 107214464090164)) (node (node (lf 1384489) (lf 7822338317239982850094) (lf 1384489) (lf 1384489)) (lf 1810643) (lf 210015244632158) (lf 1080959575597105168))) (node (node (node (lf 1089541) (lf 1116988373152940062) (lf 1089541) (lf 1089541)) (node (lf 64324987297813) (lf 8855401037858544992332) (lf 64324987297813) (lf 64324987297813)) (lf 16577781927) (lf 3391821)) (node (node (lf 81000834017446539126980612) (lf 783718700582027304) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 127008023044231) (lf 114358605185036) (lf 127008023044231) (lf 127008023044231)) (lf 69826438324271) (lf 131954482479120)) (node (node (lf 1220745) (lf 9298059827641410191404) (lf 1220745) (lf 1220745)) (node (lf 62127843385361) (lf 1998964) (lf 62127843385361) (lf 62127843385361)) (lf 69827109511223) (lf 963886881576763476)) (node (node (lf 15637749897) (lf 9150539919346505515054) (lf 15637749897) (lf 15637749897)) (lf 1024093) (lf 3482023) (lf 1080963973643681808))) (node (node (node (lf 13221798021) (lf 963880277192015902) (lf 13221798021) (lf 13221798021)) (node (lf 11437512780695877238806) (lf 136355548954736) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 136905372803273) (lf 3539297)) (node (node (lf 9961448974183116652550) (lf 918826689403387944) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 114912455614661) (lf 114358739402766) (lf 114912455614661) (lf 114912455614661)) (lf 1657386792662171728) (lf 139651063988254)) (node (node (lf 1368227) (lf 954857685445673004) (lf 1368227) (lf 1368227)) (lf 12544200348022960848916) (lf 135805995245751) (lf 136347495153680)) (node (node (lf 11068532857727317475340) (lf 819754094670823476) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 193520556818512) (lf 3391773) (lf 14362001424))) (node (node (node (lf 11208417415) (lf 17046683678) (lf 11208417415) (lf 11208417415)) (node (lf 172627352502314) (lf 1135043453861691488) (lf 172627352502314) (lf 172627352502314)) (lf 1941613) (lf 3506545)) (node (node (lf 12013723795) (lf 7379481350381815316524) (lf 12013723795) (lf 12013723795)) (node (lf 12175328511995280900106) (lf 1343524) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 68727329415253) (lf 1080971124496269356)) (node (node (lf 8412526040113556504708) (lf 7379517380278345973806) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 12618104422856248672278) (lf 16712122612) (lf 810742494416699408)) (node (node (lf 1360147563759845390) (lf 9372080995515052818484) (lf 1360147563759845390) (lf 1360147563759845390)) (lf 1597603) (lf 3309867) (lf 1144050653250650128)))) (node (node (node (node (lf 1138821) (lf 1080958476085461022) (lf 1138821) (lf 1138821)) (node (lf 16308936883) (lf 9298122893429356281928) (lf 16308936883) (lf 16308936883)) (lf 7047274535) (lf 3350935)) (node (node (lf 11476770955) (lf 7379472340983537303592) (lf 11476770955) (lf 11476770955)) (node (lf 46734412128261) (lf 127552476479496) (lf 46734412128261) (lf 46734412128261)) (lf 139104127590605) (lf 107213926793232)) (node (node (lf 30238650327047) (lf 100067101294636) (lf 30238650327047) (lf 30238650327047)) (node (lf 8117504253868195217548) (lf 127556637229126) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 139104664461493) (lf 954875284275494988)) (node (node (lf 7046766631) (lf 9150503890549486485550) (lf 7046766631) (lf 7046766631)) (lf 1728715) (lf 17114710238) (lf 819754091852234768))) (node (node (node (lf 1409392645) (lf 12080021534) (lf 1409392645) (lf 1409392645)) (node (lf 134702322573461) (lf 14227865684) (lf 134702322573461) (lf 134702322573461)) (lf 66528037642341) (lf 3424597)) (node (node (lf 112159649513604) (lf 9371729708147047514152) (lf 112159649513604) (lf 112159649513604)) (node (lf 8486466154191170060422) (lf 6124994650483552600078) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 140203773485231) (lf 138551552344080)) (node (node (lf 156136825651220) (lf 918828888426643500) (lf 156136825651220) (lf 156136825651220)) (lf 16107839692) (lf 69826975031351) (lf 136352529055840)) (node (node (lf 7181033515) (lf 9150548926545760272430) (lf 7181033515) (lf 7181033515)) (lf 1826911) (lf 3326217) (lf 918844280247222288))) (node (node (node (lf 2617319431) (lf 13690830878) (lf 2617319431) (lf 2617319431)) (node (lf 135252212596902) (lf 1144030862041153620) (lf 135252212596902) (lf 135252212596902)) (lf 8855486620552901755048) (lf 3309923)) (node (node (lf 11678113930) (lf 131952670539816) (lf 11678113930) (lf 11678113930)) (node (lf 128106595147913) (lf 127552879132686) (lf 128106595147913) (lf 128106595147913)) (lf 16175194349) (lf 13087604776)) (node (node (lf 29140078370853) (lf 9150548925446248644652) (lf 29140078370853) (lf 29140078370853)) (lf 134705007206597) (lf 135805189939383) (lf 783718697226534928)) (node (node (lf 11611234445) (lf 8855355988668131672116) (lf 11611234445) (lf 11611234445)) (lf 942183) (lf 3522845) (lf 16912449552))) (node (node (node (lf 1122313) (lf 1135023662652096542) (lf 1122313) (lf 1122313)) (node (lf 499765) (lf 5239505895649074839560) (lf 499765) (lf 499765)) (lf 62129722662989) (lf 3449251)) (node (node (lf 3556941843) (lf 7895990184446622285868) (lf 3556941843) (lf 3556941843)) (node (lf 42336231399437) (lf 108862791794726) (lf 42336231399437) (lf 42336231399437)) (lf 66528305913909) (lf 819750793317302307)) (node (node (lf 56628540203047) (lf 7896026214343152943150) (lf 56628540203047) (lf 56628540203047)) (lf 999917328870719638) (lf 1711436585662906428) (lf 11543085072)) (node (node (lf 11745419407) (lf 131953610063926) (lf 11745419407) (lf 11745419407)) (lf 7047258149) (lf 3457325) (lf 11274616862)))) (node (node (node (node (lf 1204359) (lf 819750793317302302) (lf 1204359) (lf 1204359)) (node (lf 1482805) (lf 116561923440716) (lf 1482805) (lf 1482805)) (lf 16040927463) (lf 3342661)) (node (node (lf 3020005387) (lf 774711501327269928) (lf 3020005387) (lf 3020005387)) (node (lf 117111747322053) (lf 6124958620587021942796) (lf 117111747322053) (lf 117111747322053)) (lf 9298240007368016167084) (lf 109955994902544)) (node (node (lf 12282159251) (lf 8855256905078282829868) (lf 12282159251) (lf 12282159251)) (node (lf 8707854109071898083468) (lf 1704016) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 9298276040563618513076) (lf 1117004870861127756)) (node (node (lf 7046766601) (lf 117659421818926) (lf 7046766601) (lf 7046766601)) (lf 6510321741) (lf 3219847) (lf 1080962874132037648))) (node (node (node (lf 10000343173) (lf 1135006070465789982) (lf 10000343173) (lf 10000343173)) (node (lf 134152566751380) (lf 14362083414) (lf 134152566751380) (lf 134152566751380)) (lf 108807751456828358694338600) (lf 3359067)) (node (node (lf 1171471) (lf 100066832859176) (lf 1171471) (lf 1171471)) (node (lf 57729259987013) (lf 7674593210272011567118) (lf 57729259987013) (lf 57729259987013)) (lf 1144046262788374702) (lf 107213926793246)) (node (node (lf 1288081172555022350) (lf 9371864818334892130348) (lf 1288081172555022350) (lf 1288081172555022350)) (lf 14430150867) (lf 140204444672231) (lf 95660598870032)) (node (node (lf 11745452171) (lf 1116988373153349678) (lf 11745452171) (lf 11745452171)) (lf 8523604055) (lf 3375377) (lf 1144024264971190288))) (node (node (node (lf 2617434119) (lf 1080976068271767582) (lf 2617434119) (lf 2617434119)) (node (lf 8120623157) (lf 1144031961552781398) (lf 8120623157) (lf 8120623157)) (lf 7315742795) (lf 3342697)) (node (node (lf 44531361882121) (lf 8855401018067335692328) (lf 44531361882121) (lf 44531361882121)) (node (lf 128107132035209) (lf 108861718052886) (lf 128107132035209) (lf 128107132035209)) (lf 16175177937) (lf 900827139401121836)) (node (node (lf 99517145063557) (lf 1135001672419639340) (lf 99517145063557) (lf 99517145063557)) (lf 990909030104334484) (lf 9372058511608756486326) (lf 918826688060915728)) (node (node (lf 15906218125) (lf 136351522422836) (lf 15906218125) (lf 15906218125)) (lf 1990885) (lf 3473695) (lf 1135023662652096528))) (node (node (node (lf 40134926016521) (lf 1135024762163740702) (lf 40134926016521) (lf 40134926016521)) (node (lf 1024061) (lf 6051171642093026263048) (lf 1024061) (lf 1024061)) (lf 68726792429613) (lf 3391869)) (node (node (lf 5704687637) (lf 9297942734051098345516) (lf 5704687637) (lf 5704687637)) (node (lf 59928551661581) (lf 127554489745446) (lf 59928551661581) (lf 59928551661581)) (lf 139104933028083) (lf 95663954444323)) (node (node (lf 100617059360903) (lf 9297978763947629002798) (lf 100617059360903) (lf 100617059360903)) (lf 778333) (lf 139104597410012) (lf 1135001672419213328)) (node (node (lf 1433773) (lf 1135007169977778230) (lf 1433773) (lf 1433773)) (lf 6778560549) (lf 3457327) (lf 1116985074618007582)))) (node (node (node (node (lf 1335435) (lf 954858784151683102) (lf 1335435) (lf 1335435)) (node (lf 29140480991253) (lf 138552156323916) (lf 29140480991253) (lf 29140480991253)) (lf 16577847527) (lf 3457353)) (node (node (lf 42334217707533) (lf 6715398561528040243240) (lf 42334217707533) (lf 42334217707533)) (node (lf 8412670170696942895236) (lf 90169349013516) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 62129856929839) (lf 1597456)) (node (node (lf 14429905047) (lf 7527172396562072010796) (lf 14429905047) (lf 14429905047)) (node (lf 53331750395921) (lf 134154378182736) (lf 53331750395921) (lf 53331750395921)) (lf 9298276040562678857908) (lf 1597536)) (node (node (lf 128104447402121) (lf 138550143057966) (lf 128104447402121) (lf 128104447402121)) (lf 8389369941) (lf 3326211) (lf 900819985864507408))) (node (node (node (lf 11074117765) (lf 1080963973643681822) (lf 11074117765) (lf 11074117765)) (node (lf 3691307031) (lf 16107044960) (lf 3691307031) (lf 3691307031)) (lf 136904835915945) (lf 3408225)) (node (node (lf 25839664226311) (lf 9297978760649094119464) (lf 25839664226311) (lf 25839664226311)) (node (lf 57729259986953) (lf 9076545759876487626766) (lf 57729259986953) (lf 57729259986953)) (lf 62129856946281) (lf 117660831105054)) (node (node (lf 319523) (lf 131952938975276) (lf 319523) (lf 319523)) (lf 14430134419) (lf 136905775440055) (lf 112155286552592)) (node (node (lf 1417261) (lf 9298239972726016966702) (lf 1417261) (lf 1417261)) (lf 1585320401457348688) (lf 3178773) (lf 1117004865827602448))) (node (node (node (lf 11208302727) (lf 786462) (lf 11208302727) (lf 11208302727)) (node (lf 1405189058061565992) (lf 9372081014206750490710) (lf 1405189058061565992) (lf 1405189058061565992)) (lf 15906726059) (lf 3375473)) (node (node (lf 1225023080250834952) (lf 1144006672785342504) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1044949476249747592) (lf 91270471270436) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 16443662515) (lf 94564442800163)) (node (node (lf 6641602578041397330052) (lf 9372080991117006307372) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1098999269653250196) (lf 8121131113) (lf 1116985074618007568)) (node (node (lf 61026049810447) (lf 1116991671688233012) (lf 61026049810447) (lf 61026049810447)) (lf 1892547) (lf 3309861) (lf 1117024657037197328))) (node (node (node (lf 13490004103) (lf 138546787385374) (lf 13490004103) (lf 13490004103)) (node (lf 680003) (lf 8559928836122088685576) (lf 680003) (lf 680003)) (lf 132507057873101) (lf 3539325)) (node (node (lf 117110136283283) (lf 98967589650476) (lf 117110136283283) (lf 117110136283283)) (node (lf 100344827939109294114897932) (lf 1359910) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 139104664576181) (lf 1135014320159031342)) (node (node (lf 8486322024707362447522) (lf 7896107279136445759534) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 778315) (lf 139104597410012) (lf 918829986595848208)) (node (node (lf 1974445) (lf 8855355999663247949896) (lf 1974445) (lf 1974445)) (lf 15638241445) (lf 3424567) (lf 810742494416699422))))) (node (node (node (node (node (lf 548871) (lf 954857684640038942) (lf 548871) (lf 548871)) (node (lf 92487031301390908245950482) (lf 138551887888456) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 16443547813) (lf 3473723)) (node (node (lf 2885804043) (lf 1144050653250650142) (lf 2885804043) (lf 2885804043)) (node (lf 1613893) (lf 108860778528776) (lf 1613893) (lf 1613893)) (lf 132507057823949) (lf 13086474256)) (node (node (lf 1237015) (lf 9371756731943835041836) (lf 1237015) (lf 1237015)) (node (lf 130306960629957) (lf 1605700) (lf 130306960629957) (lf 130306960629957)) (lf 136905641205941) (lf 918844288233209928)) (node (node (lf 2751782949) (lf 7896125293534955274286) (lf 2751782949) (lf 2751782949)) (lf 1810635) (lf 140204310388959) (lf 1116988373152940048))) (node (node (node (lf 872488965) (lf 1135002771930857502) (lf 872488965) (lf 872488965)) (node (lf 93091568025196665124454420) (lf 1080976068271931468) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 15503777959) (lf 3440973)) (node (node (lf 112711552835723) (lf 8855220874082240544808) (lf 112711552835723) (lf 112711552835723)) (node (lf 1035945575462789314) (lf 1146892) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 140203907735787) (lf 136347495194640)) (node (node (lf 10067542152) (lf 112161729380396) (lf 10067542152) (lf 10067542152)) (node (lf 62128917192721) (lf 134156257230956) (lf 62128917192721) (lf 62128917192721)) (lf 66528440148023) (lf 116561319559252)) (node (node (lf 1044928033423917192) (lf 9371900848231422787630) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 14832804045) (lf 3514795) (lf 1116992771199516688))) (node (node (node (lf 1105927) (lf 1117002666804314142) (lf 1105927) (lf 1105927)) (node (lf 135801968418983) (lf 138554572243056) (lf 135801968418983) (lf 135801968418983)) (lf 136905372803241) (lf 3195235)) (node (node (lf 95667109314694) (lf 8855355982071061905448) (lf 95667109314694) (lf 95667109314694)) (node (lf 128106595147973) (lf 8560226076996030562318) (lf 128106595147973) (lf 128106595147973)) (lf 1657386792662138960) (lf 878296496611885096)) (node (node (lf 1400995) (lf 8855392013067104190508) (lf 1400995) (lf 1400995)) (lf 12544308438262509879316) (lf 140204310323415) (lf 138546786844688)) (node (node (lf 11068532865973856059404) (lf 109963242962996) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 193520556802128) (lf 3440925) (lf 786448))) (node (node (node (lf 13355901063) (lf 963886874261880862) (lf 13355901063) (lf 13355901063)) (node (lf 1466539) (lf 1144050653250650208) (lf 1466539) (lf 1466539)) (lf 68727060930667) (lf 3539313)) (node (node (lf 14161436819) (lf 7527055302971760164908) (lf 14161436819) (lf 14161436819)) (node (lf 15772262603) (lf 127554355527716) (lf 15772262603) (lf 15772262603)) (lf 68727329415221) (lf 1116987273641295907)) (node (node (lf 1368103) (lf 7527091332868290822190) (lf 1368103) (lf 1368103)) (lf 135804653068487) (lf 16712122600) (lf 819749693805658128)) (node (node (lf 11745452199) (lf 9298059833138968330294) (lf 11745452199) (lf 11745452199)) (lf 8929278100447367282850) (lf 3326251) (lf 1144052852273938448)))) (node (node (node (node (lf 1204357) (lf 1116987273641295902) (lf 1204357) (lf 1204357)) (node (lf 12282388627) (lf 1135017065582428232) (lf 12282388627) (lf 12282388627)) (lf 7986864231) (lf 3547567)) (node (node (lf 909820592747806859) (lf 94569274638376) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 55530505150469) (lf 1114120) (lf 55530505150469) (lf 55530505150469)) (lf 139104127590573) (lf 95660598910992)) (node (node (lf 47830836371463) (lf 7822239236948668891180) (lf 47830836371463) (lf 47830836371463)) (node (lf 8707800064226900869260) (lf 1622086) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 139104664330421) (lf 112161125564492)) (node (node (lf 57727112241161) (lf 9298077843139431333934) (lf 57727112241161) (lf 57727112241161)) (lf 122060556353738) (lf 140204243271902) (lf 900818886352863248))) (node (node (node (lf 2483200005) (lf 98962489376798) (lf 2483200005) (lf 2483200005)) (node (lf 134702322458773) (lf 131955623329876) (lf 134702322458773) (lf 134702322458773)) (lf 66528037642313) (lf 3539285)) (node (node (lf 112161729912970) (lf 98967321215016) (lf 112161729912970) (lf 112161729912970)) (node (lf 1035945575395639430) (lf 6125057700878335901710) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 140203773452463) (lf 139646432731152)) (node (node (lf 156136825651212) (lf 8855355984270085161004) (lf 156136825651212) (lf 156136825651212)) (lf 16107839688) (lf 140204444672243) (lf 1144052856904466556)) (node (node (lf 90068884478223274941366282) (lf 9298122879135705120814) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 6510338135) (lf 3178765) (lf 13422362640))) (node (node (node (lf 4764803079) (lf 954875276826345502) (lf 4764803079) (lf 4764803079)) (node (lf 135252212596886) (lf 9298239993616737894484) (lf 135252212596886) (lf 135252212596886)) (lf 9150666052579047833768) (lf 3342691)) (node (node (lf 11678113926) (lf 138549740404776) (lf 11678113926) (lf 11678113926)) (node (lf 128107132035269) (lf 90169885884436) (lf 128107132035269) (lf 128107132035269)) (lf 16175194345) (lf 783720896249823267)) (node (node (lf 88255274378863047984037892) (lf 9371909854331165917228) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 121510330671253) (lf 9372063017957968363734) (lf 810740295393411088)) (node (node (lf 15906218155) (lf 116560312827956) (lf 15906218155) (lf 15906218155)) (lf 106994141370981130044981282) (lf 3359007) (lf 17046683664))) (node (node (node (lf 22541129293831) (lf 1144030862041055262) (lf 22541129293831) (lf 22541129293831)) (node (lf 8389107765) (lf 76974940848136) (lf 8389107765) (lf 8389107765)) (lf 68727060930637) (lf 3187075)) (node (node (lf 5704425491) (lf 783720899605282860) (lf 5704425491) (lf 5704425491)) (node (lf 59928820162629) (lf 108862791794726) (lf 59928820162629) (lf 59928820162629)) (lf 68727329300533) (lf 13087653934)) (node (node (lf 88859811120682653817520134) (lf 819750796135940142) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1108007568553951382) (lf 1711436585126035516) (lf 954857684640038928)) (node (node (lf 16040452263) (lf 954863183003811894) (lf 16040452263) (lf 16040452263)) (lf 7852630117) (lf 3506477) (lf 963862685005709342)))) (node (node (node (node (lf 1335431) (lf 900815587817930782) (lf 1335431) (lf 1335431)) (node (lf 3557187621) (lf 117661435084876) (lf 3557187621) (lf 3557187621)) (lf 16577798375) (lf 3162439)) (node (node (lf 1140957189) (lf 9150359772062875484200) (lf 1140957189) (lf 1140957189)) (node (lf 112713432342661) (lf 78074720927756) (lf 112713432342661) (lf 112713432342661)) (lf 8855504637150434525356) (lf 112155286593552)) (node (node (lf 14429642899) (lf 9150404810258172526636) (lf 14429642899) (lf 14429642899)) (node (lf 1712209) (lf 127557308317776) (lf 1712209) (lf 1712209)) (lf 9298276040563618382004) (lf 14228676692)) (node (node (lf 11342766245) (lf 11677728814) (lf 11342766245) (lf 11342766245)) (lf 8389402717) (lf 3227907) (lf 1116991671687872528))) (node (node (node (lf 11074084997) (lf 1144013269854748702) (lf 11074084997) (lf 11074084997)) (node (lf 1098977826827436180) (lf 131955757547606) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 136905372803303) (lf 3391835)) (node (node (lf 17043571204107) (lf 819747497601056808) (lf 17043571204107) (lf 17043571204107)) (node (lf 40136939708425) (lf 91268994875406) (lf 40136939708425) (lf 40136939708425)) (lf 1144046262788341934) (lf 548894)) (node (node (lf 157236471259158) (lf 116559775957036) (lf 157236471259158) (lf 157236471259158)) (lf 16309199059) (lf 140204444672215) (lf 98959536406544)) (node (node (lf 15772016811) (lf 1135002771931267118) (lf 15772016811) (lf 15772016811)) (lf 6376054815) (lf 3408145) (lf 13690830864))) (node (node (node (lf 4765048839) (lf 1144026463994478622) (lf 4765048839) (lf 4765048839)) (node (lf 8120623145) (lf 9150666042126304673878) (lf 8120623145) (lf 8120623145)) (lf 7315742763) (lf 3359083)) (node (node (lf 1224988445433233416) (lf 1080956277062631464) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1044949476249747652) (lf 114359276273686) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 16175145169) (lf 918841537910636588)) (node (node (lf 99517413499013) (lf 1144008871808598060) (lf 99517413499013) (lf 99517413499013)) (lf 1098999269653364884) (lf 2039929) (lf 11274616848)) (node (node (lf 130303739076749) (lf 8855392017465150701620) (lf 130303739076749) (lf 130303739076749)) (lf 1876163) (lf 3490079) (lf 1144030862041055248))) (node (node (node (lf 9740205152082650513412) (lf 1144031961552699422) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 565315) (lf 6124958618387998687240) (lf 565315) (lf 565315)) (lf 68726792233005) (lf 3416479)) (node (node (lf 10182981059645083369476) (lf 9371729710346070769708) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 100344237589254090412032012) (lf 129753513033766) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 136905641320661) (lf 95663954616366)) (node (node (lf 127005875364007) (lf 9371765740242601426990) (lf 127005875364007) (lf 127005875364007)) (lf 761939) (lf 16980541676) (lf 1144008871808172048)) (node (node (lf 1433769) (lf 1144014369366736950) (lf 1433769) (lf 1433769)) (lf 15906709733) (lf 3506479) (lf 1134999473395925022)))) (node (node (node (node (lf 1597579) (lf 963865983540641822) (lf 1597579) (lf 1597579)) (node (lf 3557072917) (lf 954875277631717452) (lf 3557072917) (lf 3557072917)) (lf 16040911047) (lf 3244363)) (node (node (lf 3020005381) (lf 7527055300772736909352) (lf 3020005381) (lf 3020005381)) (node (lf 8412670172895966150788) (lf 91268860657676) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 69826572574823) (lf 116561319460880)) (node (node (lf 963870385950048390) (lf 109962706092076) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 62127843418129) (lf 1900648) (lf 62127843418129) (lf 62127843418129)) (lf 2023543) (lf 16107724912)) (node (node (lf 11342749833) (lf 139649654702126) (lf 11342749833) (lf 11342749833)) (lf 761941) (lf 3350935) (lf 918834384642424848))) (node (node (node (lf 13221601413) (lf 918844280247222302) (lf 13221601413) (lf 13221601413)) (node (lf 7986405399) (lf 16643981408) (lf 7986405399) (lf 7986405399)) (lf 136905372803301) (lf 3473761)) (node (node (lf 25840603766799) (lf 7527172394363048755240) (lf 25840603766799) (lf 25840603766799)) (node (lf 44535120437257) (lf 91268994875406) (lf 44535120437257) (lf 44535120437257)) (lf 62129856946257) (lf 13087014942)) (node (node (lf 352291) (lf 136350985551916) (lf 352291) (lf 352291)) (lf 1744981) (lf 136905775308983) (lf 245776)) (node (node (lf 59926403964941) (lf 9372026949020989390894) (lf 59926403964941) (lf 59926403964941)) (lf 1585320401457348688) (lf 3277077) (lf 1135019264605519888))) (node (node (node (lf 13355786375) (lf 16107044894) (lf 13355786375) (lf 13355786375)) (node (lf 171531867422760) (lf 1117024657037197408) (lf 171531867422760) (lf 171531867422760)) (lf 16040943819) (lf 3408241)) (node (node (lf 1543675923) (lf 9150666016837537234984) (lf 1543675923) (lf 1543675923)) (node (lf 1044949476249731208) (lf 108862657576996) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 1108019665060905138) (lf 94568939520044)) (node (node (lf 8412526040113757855906) (lf 98967723868206) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1761367) (lf 136905775554793) (lf 1134999473395925008)) (node (node (lf 1360112928808026126) (lf 1135006070466150452) (lf 1360112928808026126) (lf 1360112928808026126)) (lf 1990891) (lf 3326245) (lf 1135039055815114768))) (node (node (node (lf 13490004101) (lf 139646433230878) (lf 13490004101) (lf 13490004101)) (node (lf 1614019) (lf 78074452492296) (lf 1614019) (lf 1614019)) (lf 139104127639757) (lf 3359103)) (node (node (lf 12147925125) (lf 810742497369554988) (lf 12147925125) (lf 12147925125)) (node (lf 130305886871749) (lf 127554489745446) (lf 130305886871749) (lf 130305886871749)) (lf 139104933028069) (lf 1144021519413788718)) (node (node (lf 8486285992611741450374) (lf 9150485876150976970798) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 680011) (lf 1720444884563640414) (lf 11677319184)) (node (node (lf 1974441) (lf 116561655005256) (lf 1974441) (lf 1974441)) (lf 16443613413) (lf 3178809) (lf 819749693805658142))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 963864884028997662) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12282405043) (lf 139651399532616) (lf 12282405043) (lf 12282405043)) (lf 15369543845) (lf 3506491)) (node (node (lf 5033287691) (lf 1144052852273938462) (lf 5033287691) (lf 5033287691)) (node (lf 46734412161093) (lf 114358336749576) (lf 46734412161093) (lf 46734412161093)) (lf 139104396091597) (lf 107213658325008)) (node (node (lf 30238650327059) (lf 7379517379178834346028) (lf 30238650327059) (lf 30238650327059)) (node (lf 130305886822541) (lf 129755526299716) (lf 130305886822541) (lf 130305886822541)) (lf 136905641074869) (lf 13423370312)) (node (node (lf 22542605918217) (lf 918829987938271278) (lf 22542605918217) (lf 22542605918217)) (lf 1827027) (lf 17114775790) (lf 1135002771930857488))) (node (node (node (lf 2483101701) (lf 1144009971319816222) (lf 2483101701) (lf 2483101701)) (node (lf 99517816152213) (lf 1144026463994642508) (lf 99517816152213) (lf 99517816152213)) (lf 1908841) (lf 3457357)) (node (node (lf 112711552835717) (lf 9150368779262130241576) (lf 112711552835717) (lf 112711552835717)) (node (lf 963880284776317062) (lf 127552744914956) (lf 963880284776317062) (lf 963880284776317062)) (lf 140203907735783) (lf 136352529055760)) (node (node (lf 156134677839884) (lf 7822338316140471222316) (lf 156134677839884) (lf 156134677839884)) (lf 132505178579145) (lf 69826975260759) (lf 131952334995552)) (node (node (lf 1400875) (lf 963865984212058158) (lf 1400875) (lf 1400875)) (lf 16980353237) (lf 3383707) (lf 1135007169977434128))) (node (node (node (lf 1006706695) (lf 1135017065582231582) (lf 1006706695) (lf 1006706695)) (node (lf 135801968320663) (lf 138555109113976) (lf 135801968320663) (lf 135801968320663)) (lf 136904835670185) (lf 3228003)) (node (node (lf 9597698182) (lf 116559507521576) (lf 9597698182) (lf 9597698182)) (node (lf 128107132035271) (lf 114358739402766) (lf 128107132035271) (lf 128107132035271)) (lf 1657386792527921232) (lf 878297596123529256)) (node (node (lf 1466531) (lf 963864884700430380) (lf 1466531) (lf 1466531)) (lf 134704470319301) (lf 140204310323383) (lf 139646432690192)) (node (node (lf 11068532865973856010252) (lf 8855337974269622157364) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 843877) (lf 3473693) (lf 16107044880))) (node (node (node (lf 13356032135) (lf 116554675683358) (lf 13356032135) (lf 13356032135)) (node (lf 1458346) (lf 1144052852273938528) (lf 1458346) (lf 1458346)) (lf 62129722712141) (lf 3195253)) (node (node (lf 945853788350218387) (lf 95669054717996) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 13758980235) (lf 129753378816036) (lf 13758980235) (lf 13758980235)) (lf 68727597867093) (lf 1135014320024813612)) (node (node (lf 30239724216359) (lf 100067235512366) (lf 30239724216359) (lf 30239724216359)) (lf 135804116066455) (lf 16712106216) (lf 900814488306286608)) (node (node (lf 11745452175) (lf 918834385984782390) (lf 11745452175) (lf 11745452175)) (lf 1876069) (lf 3375405) (lf 774711497837576222)))) (node (node (node (node (lf 1597573) (lf 1135001672419213342) (lf 1597573) (lf 1597573)) (node (lf 16308953267) (lf 9298239987019668127816) (lf 16308953267) (lf 16308953267)) (lf 7449927751) (lf 3195205)) (node (node (lf 1155085) (lf 7822194198753371848744) (lf 1155085) (lf 1155085)) (node (lf 97926681079912863791333380) (lf 127552476479496) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 130307497500845) (lf 107214061027344)) (node (node (lf 47832447049751) (lf 7896026213243641315372) (lf 47832447049751) (lf 47832447049751)) (node (lf 8707854109071898132620) (lf 127557308317776) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 134705544077493) (lf 112163273048140)) (node (node (lf 2751766537) (lf 9371864819434403758126) (lf 2751766537) (lf 2751766537)) (lf 1810525) (lf 3162371) (lf 918833285130780688))) (node (node (node (lf 4630814725) (lf 1080962874132037662) (lf 4630814725) (lf 4630814725)) (node (lf 99517749035156) (lf 136353669906516) (lf 99517749035156) (lf 99517749035156)) (lf 66528037642281) (lf 3359063)) (node (node (lf 918828891447050372) (lf 810740298346299432) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1646665) (lf 90169483231246) (lf 1646665) (lf 1646665)) (lf 1144046262788374758) (lf 139651063988240)) (node (node (lf 1279072875734794252) (lf 9150503889449974857772) (lf 1279072875734794252) (lf 1279072875734794252)) (lf 131955422757064) (lf 136905775538391) (lf 92361661333520)) (node (node (lf 11611234443) (lf 9371909855430677545006) (lf 11611234443) (lf 11611234443)) (lf 8523620447) (lf 3211535) (lf 1080973869248479248))) (node (node (node (lf 1543626759) (lf 963882476215304222) (lf 1543626759) (lf 1543626759)) (node (lf 135252212498582) (lf 1080981565830070358) (lf 135252212498582) (lf 135252212498582)) (lf 9150666052578913616040) (lf 3178857)) (node (node (lf 9346855575561) (lf 954855486422417448) (lf 9346855575561) (lf 9346855575561)) (node (lf 114912455598217) (lf 108861583835156) (lf 114912455598217) (lf 114912455598217)) (lf 16175194321) (lf 878297596391964716)) (node (node (lf 88255274414891845003001860) (lf 1080958476085887020) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 134704470204565) (lf 9372063017957968363702) (lf 819747494782369808)) (node (node (lf 11611185293) (lf 12080382004) (lf 11611185293) (lf 11611185293)) (lf 1892581) (lf 3408159) (lf 1080980466318344208))) (node (node (node (lf 40133315338247) (lf 117654187327518) (lf 40133315338247) (lf 40133315338247)) (node (lf 499757) (lf 8707493781512778776584) (lf 499757) (lf 499757)) (lf 68727060930605) (lf 3219847)) (node (node (lf 3556941829) (lf 8855220876281263800364) (lf 3556941829) (lf 3556941829)) (node (lf 44535388872717) (lf 114360350015526) (lf 44535388872717) (lf 44535388872717)) (lf 68727329169461) (lf 954870335063883822)) (node (node (lf 100617059377319) (lf 8855256906177794457646) (lf 100617059377319) (lf 100617059377319)) (lf 1108003719927611542) (lf 14020088509751603462204) (lf 1080958476085461008)) (node (node (lf 16040452239) (lf 963870382258569270) (lf 16040452239) (lf 16040452239)) (lf 7315693605) (lf 3359023) (lf 92365419511838)))) (node (node (node (node (lf 1597575) (lf 918829986595848222) (lf 1597575) (lf 1597575)) (node (lf 3557187605) (lf 13690994764) (lf 3557187605) (lf 3557187605)) (lf 15638257863) (lf 3211591)) (node (node (lf 3020038157) (lf 9297933724652820332584) (lf 3020038157) (lf 3020038157)) (node (lf 125908377247941) (lf 78074720927756) (lf 125908377247941) (lf 125908377247941)) (lf 1957999) (lf 112163272884240)) (node (node (lf 12282159239) (lf 9297978762848117375020) (lf 12282159239) (lf 12282159239)) (node (lf 53331750395977) (lf 129756331606096) (lf 53331750395977) (lf 53331750395977)) (lf 9150688575524852891828) (lf 14362894422)) (node (node (lf 11342766217) (lf 131953073193006) (lf 11342766217) (lf 11342766217)) (lf 794717) (lf 3260675) (lf 1135006070465789968))) (node (node (node (lf 13221568645) (lf 12214255646) (lf 13221568645) (lf 13221568645)) (node (lf 134152566636692) (lf 138552827412566) (lf 134152566636692) (lf 134152566636692)) (lf 132506789404873) (lf 3318163)) (node (node (lf 25839664226315) (lf 8855256902879259574312) (lf 25839664226315) (lf 25839664226315)) (node (lf 57729796874311) (lf 8560036925811680657422) (lf 57729796874311) (lf 57729796874311)) (lf 1144045712696983726) (lf 1597470)) (node (node (lf 157236471259150) (lf 117659287601196) (lf 157236471259150) (lf 157236471259150)) (lf 14295916691) (lf 140204444672183) (lf 100059182252048)) (node (node (lf 15771984011) (lf 1144009971320225838) (lf 15771984011) (lf 15771984011)) (lf 8523603999) (lf 3457297) (lf 954875276826345488))) (node (node (node (lf 9597689991) (lf 14227767326) (lf 9597689991) (lf 9597689991)) (node (lf 8120606761) (lf 9298239994716249522262) (lf 8120606761) (lf 8120606761)) (lf 13355938164705535279146) (lf 3244397)) (node (node (lf 1225023080250851340) (lf 1116985074618466344) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 936859236700815496) (lf 1228822) (lf 936859236700815496) (lf 936859236700815496)) (lf 1085498367919587536) (lf 13087637548)) (node (node (lf 125906229502117) (lf 9150666019036560490540) (lf 125906229502117) (lf 125906229502117)) (lf 1098995421161226388) (lf 8121147509) (lf 954855485616750608)) (node (node (lf 1062944631225090188) (lf 963869282746941492) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1925351) (lf 3178789) (lf 131948912312336))) (node (node (node (lf 9740205152083120300038) (lf 131948912312350) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 581699) (lf 7231763262812585050120) (lf 581699) (lf 581699)) (lf 110016382146554406048989228) (lf 3441021)) (node (node (lf 12147925139) (lf 6715425585324827770924) (lf 12147925139) (lf 12147925139)) (node (lf 100344827885064449117683724) (lf 130853024677926) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 136905641320629) (lf 107214061436974)) (node (node (lf 127005338427527) (lf 7527172397661583638574) (lf 127005338427527) (lf 127005338427527)) (lf 761931) (lf 16980541660) (lf 819750793317302288)) (node (node (lf 1974447) (lf 9298239977124063477814) (lf 1974447) (lf 1974447)) (lf 16443580645) (lf 3277107) (lf 1144006672784883742)))) (node (node (node (node (lf 1597587) (lf 95663954444318) (lf 1597587) (lf 1597587)) (node (lf 7852171301) (lf 8855392030659290234956) (lf 7852171301) (lf 7852171301)) (lf 16040911015) (lf 3293515)) (node (node (lf 5167489029) (lf 95668786282536) (lf 5167489029) (lf 5167489029)) (node (lf 12027736542807803314182) (lf 9002893890470824935436) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 62129856897071) (lf 117660831105040)) (node (node (lf 1237141) (lf 7896107278036934131756) (lf 1237141) (lf 1237141)) (node (lf 62128917192777) (lf 1933420) (lf 62128917192777) (lf 62128917192777)) (lf 66528440377431) (lf 16644595832)) (node (node (lf 15637749925) (lf 954858784957300782) (lf 15637749925) (lf 15637749925)) (lf 8389369933) (lf 3416479) (lf 12214255632))) (node (node (node (lf 11074183301) (lf 13422362654) (lf 11074183301) (lf 11074183301)) (node (lf 30239992635415) (lf 16912449632) (lf 30239992635415) (lf 30239992635415)) (lf 136904835899593) (lf 3490145)) (node (node (lf 25840603750411) (lf 109962437656616) (lf 25840603750411) (lf 25840603750411)) (node (lf 57729259970569) (lf 107761669537806) (lf 57729259970569) (lf 57729259970569)) (lf 62129856913489) (lf 138551552344094)) (node (node (lf 417827) (lf 138550008840236) (lf 417827) (lf 417827)) (lf 64327135043605) (lf 140204310421719) (lf 116553869934608)) (node (node (lf 59926403915789) (lf 9372062977818008420398) (lf 59926403915789) (lf 59926403915789)) (lf 193520556818524) (lf 3277079) (lf 1144026463994478608))) (node (node (node (lf 10134610055) (lf 16643981342) (lf 10134610055) (lf 10134610055)) (node (lf 499755) (lf 1135039055815114848) (lf 499755) (lf 499755)) (lf 16040943787) (lf 3457393)) (node (node (lf 3422724115) (lf 9372026945722454507560) (lf 3422724115) (lf 3422724115)) (node (lf 7181279307) (lf 114360215797796) (lf 7181279307) (lf 7181279307)) (lf 2007157) (lf 94564442988588)) (node (node (lf 8412490009117514285188) (lf 7896017207143898185774) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 65426781003799) (lf 136905708437736) (lf 1144006672784883728)) (node (node (lf 1360147563759878182) (lf 1144013269855109172) (lf 1360147563759878182) (lf 1360147563759878182)) (lf 1925315) (lf 3162407) (lf 1144046255204073488))) (node (node (node (lf 13490266249) (lf 1117024657037197342) (lf 13490266249) (lf 13490266249)) (node (lf 1630403) (lf 90169080578056) (lf 1630403) (lf 1630403)) (lf 139104127639725) (lf 3383707)) (node (node (lf 14295408773) (lf 8855247897879028072492) (lf 14295408773) (lf 14295408773)) (node (lf 130306155323589) (lf 108864805060676) (lf 130306155323589) (lf 130306155323589)) (lf 139104933028053) (lf 13087703092)) (node (node (lf 8486322021408760414342) (lf 9298059828740921819182) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1558297154291384394) (lf 210015244697710) (lf 954858784151683088)) (node (node (lf 131953073684648) (lf 13422559304) (lf 131953073684648) (lf 131953073684648)) (lf 15906676933) (lf 3211577) (lf 900814488306286622))))))
set_option maxRecDepth 524288 in
private def p18780 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf32302c6490799180e32383cc86ff18cc1bf45f78c6a0dfa171c62105c5179630e82e28bc7187c17142638c0e098a2f0c60504c5166e3018262840b17dc10241ad8bc606b22ccc5e10359165e2f281ac800f165c00345958b2a001a2c7c58f000d0fae2cc8006871b166c003429f82820e3202ac055053d0c160c883ea837309f41824145828a06e20bec14302f905ee0a1817a82c705040b14161828205820aec14102b9057e0a0815e82f3050c0bc429d84fa0a72108c1470421056e0a0815a967b09cc59e429984fa0a62123c063048d019621080648303019c0c04aa984fa2aa25a8c3a916a10c06180829896ff00841ed817c8c570ccc1b4416d881604ec315816c96fb08ac1334b6b80ba0aa22e4c5c904c61904303436783160d9a337c41b08b20f92315c62b0865091e0a1824716d50d061a0863b0c5319d4314434d805201d21a4c34d0691194e09d816c86cf04ec205866e8557194c2d5406584fe01941b382aa96f70e941aa4133875e04ca300c67f0c02098a5bcc1e904cd186626c854c881f18642074b7787ea1164264849495df050c577435b8a7a093a1abc35707060d6a5bac53d06dd0a6e13e829a8c33030c2d8861887930e2c1c48368878f0f241e3866f847605b223bc45108ed103e20782768a5b14b41f246458332134422441cd848a099a0bfc66f0c8a0f32045c1cd092901e60a1817e80ef00e404581cb0151000603b800100f12dce22c84b096e3132420984b096db2d2c2e74b61836a099a2a7c1cb04cd0dc62a784ab07c90dbe1b7838706e12d760338b6c961f0ccc1b64af989b2100c1f245df84fa177a1f5c13907d51456288820b0a2916c633485b0854b09fc15245bf8cb216fa57bc58115e72cc409a4aef80ce2d72576c3810b11146e29b85868a2b146c1e985148bd719842f5438d880e058a1a4c3490719022604480a895d3136428948b991722c3a56cc325063a285a329c60b0ca522e62ad8b109167136428b45a184c61684338460984c6183430445fb8cd617ea339c33509b9199e33786668ca305140d78020882300541f2429f882209de13b829e8c9f081c133462b896a193a30ac3250ea91776335862a8b53104c22445a18cfe18022cfc6730b3e18ec1df428f84ea0a3a2c9c66d0c2907360e6826687d708741f5802d029d02c62868576815b02b400580b08b230c6c06b4559874a0a4c1854409877215242c443778a1213e41f242fb84e211d42b642f785ee0ddc17d436387220eea1a5c3630b4217421a3c3a90af10b0e2bb857909b20ff41f242ad8b520a9e00385930b2104ce1e0804d8b06012659786388007000c0248ad6800b1354163844c8007000c025804d000a2bb2022c34706960e32002c0030ca2011400240cd828610640cc817c800b07ac0664003800a034c025800315dd011e1d2830e800700140258047156a001413f85dd00da012c02280cb0812000c0fa8133055a1084579855915f104ce08d88b280df169c0994003808a031c00d80190016032c0f78409000a09fc2ee806d00de012c5b088b9055a0a9c08e83cf08420b0c125820702c22bdc5798ae900062b6245cc04508120d9c08d856511712d860fa80ca955f081c1254005800a10945574abf8bb217fa002c00501a6011c0228abf03012abe13f804502360ab2002c425000a2d845574005884a09fc02282ad16c21094036806f008e046c0a1804502fe047c0024b6183d6032a560c33307190b16162814c860b0ffc182829c957f07ac5614aaf808e011415482c3157d2aa620380430531177611c8b610bba032c32845d98cde1762328c04d008e2b022eec0450302012c02380cb1569167626c855088130b1c0a6c4170551000e20483e90006000432884330136194c0a6859d0bb918460f28266800b02640ca8aa9000a2aba2e6c6110b990aa613f82a896db09fc5b64b6180da034c04b8b60800b08740024b61808e01245b04b6f876224e207fc0ff0b992d860f98b6103ea224c09883970762169e2d385cc96db10941544b6b884605fa07fc67f0c7103e607c80ff00412da61ee851296cf0e941a94b6584fe0ab25b1c63107812d860f981f50fcd06060a184250301194620486508b7b19642de46578cd2195a5afc4d90a21183e337860e96bb10940bf462f8cfe18ba5adcb4b0c7517a633a85e88b4f169c31c83c08c632cdc31d46118cfe19c22d0c5a10c610016002800300020fcc147814f0bb7184431b85da96b30ea41884b5788c6131a2e1c63b0b3e170c0954651800a00041f4828f0866183c33786508cb713a4136856a889f196c261444d889a0f3c227467d879e0f44257465f8b4a19e232dc67d0cfe196a2d1c5a30cbd2d061378b4096ab2cbc3384b4f84d62d3a5a9c145028e099a5a8c4910af52d3e1d184e90ad52d362d185b701ad2d2e33a85c296930a04141838c968f0cc41b14b4581d2137c1aa4b4388de07125a0c3a308de15b259fc3a302552cf61d1856a8bbf100c14d45d78bae12d633685de896712cc1eb84b48197032c00880cc8be719842f945ef8cfe17ba59dc33306a92ce6261856d0cba2cde33a8672966b19fc2e64b33826e2cc634185d58c821752597c67f0cf92cb61d8885e8b4b16942e44b2b812e04b4594c0d7164f170c33a85b4878b0f1449780990ee10f1604b80a10f750f0e1e283730785) (ReplayFast.packedGroup 6 0x3172637c267034e0712636c1b303e10d3e2a3854116a60d3c1334c6b8416099a634c0bd026d28766128a1c987f26cc05e887887a70f4c1e78550846b30fc11a4c6598ca2652633cc251185319605e885a86070c0c1954c6380b605e2630c2930611317e25683e498bb15041f2440f88ea103a62dc1b11719316659e80e909be0d5a62bc08f173531561da813698a712ac5c64c5183621182627c10f076a04d2626c38b06112f562368bd498970a4c624c10106ad311e4aa8c4587462fca621c29306ad31065a083a30cbe2fca61fc26503ad30f622d8266984f14c429d83e4881f026c0e2405180a2103a5a3c3ad168d300e1d48c0296670edc5994b9187f22e42102c13f040906b609e81ac8b3304f42cc45e584f21792171c27905c5178e13c85e2984709bc6064581876e16025cdc273184d0a3e017828e889f0e6c227429188320a42115c22b18450a76201829c8cff010c33f41a183422e6a14fc043053d19be2c5866f0b110db659a8b2f076e160409a851d020a0db261dc39306320f02606c3a118192ed613983a316962cdc0958bb5167930e6080850d046530de0b7824897530ecc5d44c35873a2fca619c3b7166a2cbc09a823d0b0130961d08c2498630eb4311434b869604d2120cb2f0afe09043004c2f826e2e7406c43ff810600ac1ff4c2d877e30ae0248580985314042ba4c27874604b25d6c3a10132035c2d985b5166a18745d68136892312441a34c25813204b2254c4a90b0d14b6299852c8c8f016c3234bd7806a06745eb4c2381c22e4a14ec0410539308622c841d095d05b611d816c983f13fc2bb4411802e104260ecb630ad9075601d81d49833132c60c4c1b83a60c0c0564c19883e07b45b941d5880207540af4c17883612c25ebc1d117ad30561fd84d5033e112a609c031010107be0f780ca98230edc09b4425874609cc2b6406780ce10925f6c0a10ea516f62e5867b0ad90ffe2de80f485ff14d41b442cf87fe00dc16782fe96e311645b84b6996d2124a2d5c03f17d900062d580250001303e22c858a85ff0bfc14c4bf587622fd2058c3a701613036050812c88f711ec24283e498170a0c13f836a97db08b45f64c09890611e41f24c0789f6142c1f24c05875e2e9c02483be9807121c1884c01872e2fca5ffc39717e62ff65ad83be97f70e5c5fccbf317ef2d6c1e04bf5826e071e07f83be8387071c12f81c297e709bc04b812c97e30cb418645158a2a08ba5f7c3fd09260f7428c4bed880a058a5f5c53517d30ee42c44be78952162a5f2c51d04952f6e2a48bda97c72cdc5d54be1884605ea073c33b01cd2f7e0308178978f2f1c33b4bdd8942160a5edc11b0499160e1db858297b30ee42c54bd78802057a5dac0e917692f561cf856c97a32f440f0415d880205725e9c5370b112f462ea85f4979f12842bf4bcd82ba1014200857a974f0ebc5d34bcb8352071217dc39f05f52f262808576978f17741a2417382e609225e2c3eb0c0d2ef61d98bbc8cbb137c59e444f84da13bc2b542f9889e130c1bd82f90cb92f0e250858297830d541c5830e977f107c0bd462d8b9618b25dec5210b012eee20081609773168c2624bb786660daa5dac4df04652ece30583ba889f113c2c142f98c3a0be22f0c20302ce17842f981de96672ccc2c04bb188420a922cbc59707992ebe1cd84e70ad52eb61bd82f89757139c59e4ba98a5616025d3c5230b012e96202815c9747041428e824c953302844054a6f814211d4537818f15312e861fd815c973f05740ad83cf001205f22c8c09b017a04dc2c88b9d8b6e174a5cdc3fb173300d40af4abf87e6087c55f4001800201d25cbc5f30bc12e562f881e08bbf00ec0af4407880e177a5c9c4db0421000e01f8405045a0582000c0030001177e021829a807b0fe4166803c860301042ef403d807a0c02162c06705890fce10f8b92851f0fcc1474b9387e204e25c8c4d5059a112a5c7c10104652e3617284609717081c1264abf957e096a212c42502f916b60e482668147163c2d680a28ca7014c11d8652971310140b04b8782022cea5c2c11501cd2e0e1fd815e970308741828b43957e0972595c40702c12be626a844a8cff101c0af467d806a056a189c05d02990b4601b82d101010c361868385062519d627983e48ce717ac2f045f7877e17dc31d466d840e08ba335c42302f919a605e89928cc3083c339434f836a0f9214ec34f0539196633e85a88993104c1fa84c9089119561928a348b3b10542ce464d899a16a2325c3f7082a1574224436780a60d9a07dc0fb01cd16c62d880c28c93081c1184647832e0202322c19b00b60202320c4150aba18622d8c5b10b2918fe1a9838b0615177e1a785de8c6f0b9c04646358ace13642b24633966e2d02313c1ed083e05f22dec5bd000d022e1fe808a8c470e5c1df437188360dc2310c26f165518361388b42860309f418043c780a60f1a148c3f50c89053e13e8af8827304e40a7427584ea0a422e5c60d0b9516e630685b88c17190431f45978c16165a1c6c60b071916ae30585aa8bc718dc2f143eb8c6e0faa30fc6610c4d186e330861a8b6f19842db45f98cd617e22fbc6750bed166e33a859a8c3b19d431144578cfe115a1bfc67f06fd081632c82048bcb19a42f245998cd216622c7c66d0b1d115e32a8456879b19341e646078c96)) (q (ReplayFast.packedGroup 6 0x339c12681650286019c21184d902fa005c06c829d060229d42fa8a7b0a22309c2ae8c3d09ad0a7616d83f70886144206cc31509aa036416c83270539279e46c889311b61fbc490cbcf188908f62828ca681a70224066850501a6338463280cb132a27a411e89e681a7032c06945f5892e132c0f1830d124217d454a85d5194924864048a6f10a1036606b892101b12a565138a6f12a929ee1fe83f709ad29d65068cc1012e254a4d9c09712a905ee04b880881a70224066850518ca034c64c89e7047a05ec20c8c6319e908f60b389b3155a2a4c53a82550322048455b8aab09a208f455c8abb037e15744a849e791b2224c3f782710352342462240898a0a03340448207045e03f40548011023e339c335824c8113023c0668c6501123384065899513d2279c464817913662fac64f8cf310f5279e2e785d3169616dc06a89b3173623620bcc8c904aa28f2044c0cd18ca141404780d3193225b406a80890016002406281788113023c28280d3193225b406a8089015200440bcc179119226ce0b3818f155925b62d98b3512da336c533496d8b6a2d2c2d98b35193a329462340d3936a26dc40f8c9b16da3042066c505080a08b40af800b001200d401d800f045219fc0a080c501a625b40ff8c65019a26cc0be841f0a8e161a4d9c24b0a82317428884a50b160e1c1c0835292db034c202850502be002c00480c5006a00ec1148149194e29e406689b312da05f24d9c50519ce092c08d84d90a9a25b61eb859d828a099a066c59d02fa033429d85648b3b092c2ae8a95156a167404b88928b3b062c0c48a7a81a71014282815f001600240628035007605240bc81ff13ce034c632896d0b3a27a468388c88b3b13342c58587077216724b6c8a312da09544d940d383fe23246538a791932059c06984d51a0d279e282840502be00d401d800b00120314116800d0cfe052428389e717d632e24f3c17903fe279c23184d11a2229e46858c989a2326d44768c9b012e343e2e385eb0385279e0bc8ca714f232644f38d0a993327cc64c89f5179e20e2686cb351949342e68388d911261fbc4678273186a06a4684c23f0b81341e0b38ab7032629d253cc0bd10f63274404827314ef171c04b81a90bd607024f3c17903fe13541868c6501a623240c4816714d629e453b82ef13cd034e5498ab301a629d2653c9b5136e207c6538c9a876b1494198834b876a0d2a17cc31d09420be20b9c11702e512be1ed83df095d3416532825513e9340e285848d0ae9340620c844895ef0edc103824b19ce14740828af6975b0c745d64cff813204a267ec273184933ee33d856a99f333e42e5867b0cb933e60748cf784e62cfa653c5c1166a329a27bc3390a5e13dc26e45958b321652678c12106dd2bce1db8af30b0514160f9850499cf081c1244cab811e339a63ec273074632aa5efcc8f17352cce33d856e8b5b2cbc5d44557817a329459985cf0aae2cdc59e450583f207ec678814317be081c46485ad049a108c0be801700c2016c2824a7394e6064453d4505840e31f4282844902ae0fdc1184505840e32a42824c7d840e32a42828cf504ce31f461f81c9085e2a3c0c78ae48a0b081c28245ad97be081c2d64bdf83f233c40fd817b177e2f846318bdf083233dc6328cf499ef161c6754cf594fa064c5654cf199e2081c12485ad823e16b411745a9889216a420a858699db33b44b64cf199e2265457d816713d133ce5cd8b2701a933c60fc88c899df0ed45d4810f15e533b64f88839166227d2675c8a311aa1fbc59888da844f089c1334ce99502063c56d4ce78b4a2e6a282c505184d339610385370495338e24b858a96af109c5ab4ca3817a32942508ca30ba533865df8be10b0d337e02d8078966312846528b310b050e7e1d98bc285e30e7c178856c99bb2f840c0817900c60dba66dcca510f533661d28b3a997732ec4f94bd189422f4266bc809186a219a490c073012e24825e7cb6d1949148e2918bce99ab141c669c101046d33462e08c34999f106c2a94ccd96ee159a665c53715da15da607c2370802303c24a4cc98b0e0ee42a84cc7863a2882662c0bd047d2d265a482c2928703a4080812b024e0e7404b89429987244461a89ec9493253c61a8a4894570e745154cc180e6035265fc0fd045d121e2438346997b1c6c6034cbb91b2059c4da4cb9823a049265bccb3101132d66208a609967310443b4ba38b022e8c09a4cb187060e2c1884caf8382052411b4cad828e31ca655c56d0cbe2e6a63dcc7b136132a60d882668a0b055c2828230847f2cd42f7823f0c01329e6328c10994b0edc63442418482077a651c5f303c531f663e89b09943048c11b4b4d969a174a64fcc55146532766228808993731144764c99988a244264bc065024932563f78c5511a1324e100860099230e8c1398c8f0255090e0ee826104852b56578823b15a9315605e8c54991f197c59e4c8d8bd6171a645c06302f932262888232990f0e946304c8585260c32641c237190319fc1ab4c7f820a049263ec0bd10ed31ee62088ec98f3081c5da4a5d94ba31044a844dd8416137263bc231046600fc0af47298dba1b841f247278e4e1ca41f24c7583a208da639c209004131361d28293189a0d4211fc1dd047e04c22dec271074616f46224c7184e20e7c23a856d0cf216946064c5d8a8e) (ReplayFast.packedGroup 6 0x3c55b4147978a01dc0588c9b0a0a08bc0a3820b052a09342bb8b2707020ea42c58c0f06562ddc07e81b90ace0b744ff88b9147909360448bc503ea14041268089178a0a54280850b055a0dc42568cbc86e327a42828bd7178a02c45e885cf169628ac5f942ad87be0f5c2558cc90cdd0a560448bc5185215d42bc850b0702162c2c4871b06e108be0448bc500ee070c2bb8505178a022403b81f5060e140427d8b5304ce18440f481e70b16161c1dc8551045e003400480fd1971093641c87ef04aa21e2117c421060e2adc08f80f700d231b20e1c38116f2162a03bc08903ea01da0a9c01d001e02a204dc153197d01de5e2850500ee081c61c822f12aa26cc525826f186a171c2f5809b08c631ba04dc50511b6326c5e2834712aa292c61a85c70bd626cc530809b144e11c40c781c2845f14140448bc500ee081c64d822f02f213ec28582ad08fa093404b8294849b02242828207049a0c1c538861115ee2a740c487ee89930edc09a42ad96c21252117c505178a08bc1a3892a845f2f141a3822e852b2024394817515ed093610385df01fa047c0548249049a06cc0e6422f8a0a2f1403b82ad193602240568207060e15d427d861119ce092c08f811b045e1534320867f08420b6419589ff1541075628683a70af501de52082ad0a0a2f5c04b8505178a0ab464d8077052a0d1c5eb80b103aa13240c98189154e0a4454e44c9916a1fbc4678c3319a107561568bc5193601dc14a8347091601ac0ea88c9032606240c78ce91a022b9217ec18919d10a5614a8d0511b50a56282892b015a2f140588647052a02cc56c80d6852b0cac55180d1152d01de52082ad0a0a2f5c04b8505178a0ab42dd8347075215dc04480b1193632bc05980770b72051c13282090c8e036c18a89ff0cca07c42578c2109920b5417e8295011a008403d82da8ccb11f42458aef1a020b5413e82fd052a301c0468aba8c8f16cc2da8b4b19ae30cc66145b994e20c1e0918c9880ef141464d8bc501620ab465780b30b760d1c231848b0112306c183807704ca191c0f884971842132416a89ff01b616d42dc8b4b0cca130c524464795de340416a803113fe2a22018c0310c8d32be06a85b30b6a2cd45a58c1119ad01de2ef807704cd16ee2828c9b055a24ac5eb8bc5016216ec2e385b701b62b6651e8ad913d2095446a4bd79222224c12a8950855b326c6578bc50a0a14042bb83a912560ab41c78c2908c62fcc2e385eb0386063c4644b2782462f5c11b409b92aa29845258a27186a2c9c04d4caf8a0a2f142808577075224ac05882ad0b76171c2db80db193b2b6451d4c9b83ee02221acc3a506220e2c1ac49ff94760c8c4ff4c99956e00d41174bd18b160ee45e84c8f9882235263dc06303e131b61ed841b18da008263bc18b1501311e2e08c4481370c7404d80da987b16a45f2c3fb07ee08da5e2ca3f0a0a02240fb8bc497a3313c5194bc5955a24e25d1ccb512a92e761ee83d70aa12dbe1998b3385262d9a560c58b0b0e0ee42118550957705dc0104ab98772163255bc22f05f2057a55ac333074a0a4c1a84aad988228ea555cb2f0b0500ee01c803b046d2a56449830111b129ee1d28ac09257025c04c892a94eb118c2ba4a6f96962fca386c70d0e1e00822efc2f90bbe08ba4fac3b7166a2cbc5d142f9845e10141194241817a2f4465241798462100463b4149973a0352044c50502f226540a48089016215d42bb846307020e3c1d48241129e24ac18e809905f2255460780e919fe171c2db80d7017a202217cc09905f109061378097035216ec0e2cc8d038905ae2f7824082d305ac0b48bc493cf025c476c1a90381167628e857e8a4714dc12641498a0a05e4291808901a60ab413781a9029223b41038cc50b3a27ca4b6c0bd03c116762ce8cb28a4731ec4da4179811207f42918995055a06a40a4820702f227a2291c0890a0a148c1008995127209bc0d4860111d9250e221856691db025c13785050b82179c4a18cae8293025c1378505046208cc0a4829d1285148e118823301fa159c2228b8286130e94184408981120ab44ca852310b606a428680bd03c2179c2e0826f012e16ec0e2860d88c60d1a0f0cb350bde04dc0f083ab19c5148e156899503521434280850511da148c103860d10fa335c43b85c109422cbc2f781df0afe05945f2460d817a06a413780970c1a2984525839d186a18842e085c70bde17ac0f084bd0389183665285cf16962cc452445238c1a21e443e8cd710ee20e42e08b2f0a4518360d4826f0c1a170461a8a491662292a476c1fd090e06a413780970b7617042e38b350bde16dc2f581c111da1fbc63281dd030e0352476c0bd194a077406a818711b5183659a8cc5194a27d22ddc26f186a2872156c505127108f62d2868281eb16ec07a408989be1414044823d055a28fc2fac4df0601167613880bd0352025c62285c10b8e08fc2f5860d13e10ab628289530a0a202405e84df0b3901d615680748b3b2cf43388b3516de04da044c1fd01110c066478c44853b32340e040898a0a02240ff423d936a23b44d88c9b074609cc23780d98b962cca069ccb710f5033604b8cf28113022406680d3040e08bc0808505023e339c12685470a8214dc0be851100220f442ce40898a0a0224069823d13ce25b463280cd040e08bc0808123023e))) (q (q (ReplayFast.packedGroup 6 0x1dc0ae81ff012e083a0aecba502ba15d2107ca9b16a602b40a9820f02ca04840ba82fd14fd093e26f8a74841f083c0b28175049d15360c181308a2f14bc19c83688a0b13cc2bb44e588c6136e26f849f96f60e2c24e422384462cfa24ec3a506221274187401b814a075a00ac01b002a0312214c49f0852131225ec47f091a317224ec293065904c646481f9026108ae139822a873f136c10d424184d6090216ec4ff16a105ee59f8b3d01d205ea126cb4b04a5092e129865f089d09061298a1c842f0e9c60f421584fa0a040a98c0284070ea41014127812e049a107c53b02c904c609881f5119104c609889388407122c27e857282cb0ea41a3857708fa122c33a412781de049a098c13102ca121c4ca826f00ee06a41078203105a27244ef8bcf1819083e63281fd18ce0b743f742038352083c2e78203194a07f446d420383fa1fba0b2c09704de04c403b8165105a27644b080bd035209044ef81e1042a179c5e54165932a059463281a9041e085c2e7849710b6162c1d5813682cb29040d4820f0be2173c340826f194a21dc25081df02ca080c5f983731785080e2e086010402080c41c859d0495085e0d48b95041f025c1074127812e09bc09381c1843a085c33981c081df09a4077422f97963234606421b874e145a10ac46308e20d1c4e4420f84de2d2c2f4859b024e086c0e04131826228fa0bdc4df167504c649c88c903fa2ab206cc27301b103be2e085c70c0217ac1308215038103ae0cf856681cb03ac077838c81a70ff45b440cd80322322042c3fb02c1006651f817b010a006403b81f3019a034c282814b0499034e36e86e1026214dc28d81e904ce083c0a3856307ee1592066c01901a6076411780cd031e0e7c4aa80e5166a3042117c3a3045e31142e085cb165e19ec2828ba30602160432d84df0a3a158c52e422f816a02e41398077129e23f436f86db12aa0394117849d13ea126459f820101d603bc2ca8600849b09342378a3a873f311412685c108de2cd46088a60819b033459a80e4845f03945558ba282f707dc042413191fa095c4a840e584e601dc2e08671188a2cfc59e822111f903360728c11019a2552072c17b19e5021651f8019037202144ca8409074609b442d8c9f0b9e2d2c59b8b3f044215aa042c01901ca06e40ff81bb010a08bc136839f097a2cfc12982210262173459e44558a7a046c1ad806706dd021613686f30dea207c4d889b7010a0edc04a809108aa12761d1826d0b82172c59789f50cf6160c100856d0ad6127424c860108d213942cb450580ee23f462089d889db095c51e44bd8b82172c59a867b089e04c443e84ed10ed04c605e8130873f09cc43e8877094213b459f82530442219c59e8671165e2f0c1cf857f075621bc28e84bc89db12842e085cb165e19ec5e1839f0afe113c1d5886f0a3a219c25ec11b161d04c662a8ca5026e04c452983ab020a292c29e8b0e88ab2cfc075821704422cf43388b35165e180409b8583017212642ca4085936e0edc37a86f304e60e8c5cd8bdf0b82172c27284ed04322cd4597867b0c0204dc2c085830ada11540428599081a180a168c4bd0ad9039603b81fb01ca27744da895304d6052c16885e70bda2cd42d28bf306e621ec53c813681cb07ec07241c3864e3212072c0e504ae28f400c81c30a6e146c266856486e3063c55841c381ca09cc65389390386311214acb3307161562072c07712c223f4072882d052a311216ec1e10b810b460a589e6845f01dc11789dd04ae298a117c27305a2095c61f887914ca08bc60842d180ee25844ef89db0aae20b2167c32d15bd088e1118b3c852b06a44b685c084a709ac1ce80f3025508ae67e865f17a9038e27483008033038c46c801903ee07cc64788928033038c451822b11b20e8c03b88af04da22d400c825311ae07ec6758beb192a173c5a58b3718ce2cfc5cd80e9044203cc047856f119e118c62183590ac6159c14b85330895093604b8d0f1889010e0218b2a845f173c06ccb4b166e2cfc1108b3c8033137c00c8a95045e006426f824d122227cc04b80d908de07dc4f8424d803208bc26f81f704a201dc4ee89d911fa025c23780d8845f0064071822b80ee22bc44988a311b222d410181a904e2172462241c3829629da0dcc077139d039603b89dd12c220b447e892113bd038e03b89e904a2273a00cc1f3003223240d381fb09be038c670899513d2032c128816700ee20b405e8abc81c701dc0e18ced01c6059c072882d10fa21dc13684a10bc1039605e82dd03ba09b41018b9681c7258413682030b422cf200cc1fb049a0a540eb88c907fa01dc1178ce116a6099c26d822b1726039407185190032007c0068013018a19bc6328125070202041a981b916660b3c64e8ac503162aca117c07719da0b44117825105bb01dc4ef8b3113b10b461288960852b137c03b808f052a22bc1b888d8852b09344ca8a3f052a338404784df00ee0b4416e89c306e309b41d18b9b0b9633ea16ec16719d10b46047806b18ca33ca156c50307c90a5604784df17be070a126c077171200345c98266845f0944416420b811e03661d1827301b22e6a0e1c9b51976299c43d8ca314bd06e609182d106a5051e2558c5e81132b0c55080cf150d01de0448bc50a0a01dc0fa8147040e070c2bb850b0c22339c125811f069e) (ReplayFast.packedGroup 6 0xc8406242358882157421f83fb087a0fd40178033046a15d43ec831f059e063c5468ca11646087c3cb44418aba10fc21e83f5005e00cc11a832304870cb458940c5865a031211ac5750f6214745068847064a0e5c0248a110a6e14d44f28a0b021e313c2e785d30ba22d2c2f985fb1802248c0f9897f017a059c121404987620f040248580818b2b7c0c78a86806708d422085c907f22c14143855d07f610f401780c500b632844e58ae3030a052c0198afa8b93157421f83fb087a00bc062844100b6172465084ef138d17262ae843f087a03142e28235065e171c5884441805e0fec02d80c5087a11042e245bb87160e141a84441818a00bc220843d07f610fc2ae8ca10b9216ec4ea81f30f9e25142d0814b012e2a6a2e4c43f00d610f42dd8a0913421f3c4348321017a0ec461745c78b8e1ebc18b87b88b8f0c8418d89fa8b8b00643eb45bb87f2157409183568b4300446094337875e0cda2cec3a506a109d618f83250f55016e02d8ae2818b031411ac02f07f62b8c0c78185151a2bec1fc83f5087a10fc0188bf0818b00bc1fd80c508da11bc571818515f600cc02dc18f151900ce22083f9087e157420a805b0c8a01e433580330a7a07cc5f283571252249c47c83a3066203cc2ca40c5805e11041fa83fb082a2b8411a8185151a2bd402d8079018a19aa11ac18f15c100be2ae843f07f610f41fa83f9088208d42ce83e70aaa0ba45828b2304ea2c142778ae3005e2d0c09c427595c62c8c01783f30bb609d22cec5bb1182168446a83170b3916ee2d0846d0aaa2c945738b07043e00bc2dccb4307e5168646288bd11860c7c2cec32f162508d6220855d07ea15d4466415182a208d22ccc207171d165e23e8b8c8b2b113c2778bc68b0b09ac09543a1874233fa2bfc1b518a515be0138ade8aaf0e5460e404d875e01341df455184e215aa2a7c26f0259153608d8b748a2304042838c8119a913f61d783b10fed050e0a18b7e845f03dc11744ed875e0ec41d6887489b302f45fa44bd875e0ec43a3422d845a1cca1c7c63b078100460088009015103fe07f83c0848f091c1b442bb85762a0c1c78a8a880309bc09543f797661a0a19bcc2b078103ee19b80fa876f101c0e7830c85770aec58182b516150e3e1598a8485770aec15f8afe845f0cec117437187260e443db431d8236339a17ec3f707f608c2156c6310ad50986603857a84bf0ebc616424f820a071a124c73118461cea037c3b100dd03ee10480fa848310045cc422f84122e12116c777189e1e02112c39507261ef210dc67f06a608b41a842199696308a107c10f038d03fe07f8134838f0ec40e3813483c7025c0efc0a10e7507061d683be83732d4c639826680bf0f641e7851080af017c02b8124834f0f0407f813682fb0c8418d8976826308cc26c82f9191104be30583c281df0f841ed85508027004c004810281c313d415640d1814211c411740c5848a184200ac015018a0f92066c43b0ac9031e5c48161080215d2005c00b0012031a030c3fb0b51006607780e1003201840e88131030601dc06685790aea0e041d3840511661622030c1310306038400c81f3019a124403085890b0e0e042bc8c6503de0cac64e8c1901a1018600c80e10262060c066849103e60184670812e80e3061456f4061803203bc098818301c2033403b854102fa01841e884590af2086c2ba4061803203840f981310306033424885470a822d4c030857508c6123425e87270d7a1bdc38780bd1759018600c813103060384066854701de07cc248807100c2032c0be858503820e9c1c780770ae206e40988077034e01ac090824904ca075c04780d50b6616d45a5812d0482097c41681e112c107065a98b4882fb00642c583810af22d4c38d84bc818b104400e80c480c304c40c1807702fa016c03081a7037330fc12b882d017a25820d3ca7303260dc2077c0e10262060c03b80cd01de049c0d381d1039205842ba800d09e6084413341a7803203840988183019a03bc0f98ce1092204be0658c65065632740684127891a13f42ba40ef892200640f985370a362bb42bc8c6501960cac64e8c1903a2034656f8185156501c62d483f707ea15d2036c3a706a100e607781c1025d00665208077139e03840f980e101a2124400c803900da265418e813109422cc443c826b184a10bc5dc85c680db049c428403981c2034400c854d007204c41288cec8073124410b806d0262063c0c48193007201c2093cb31130d03462a680cc8033038400c8491144a09ac61285c1166a07cc06889b08033153400c40d1994a21da00cc01911a901c610b806d00d609ac12081270b82171c2e28b350bde168c2fc80d1103e0edc63f813480db09040d385c10b8e2cd42db80db063a261c65288508073115410b8491037601dc0748123007204c410b81b9032606240c7806d00e209ac12085c10b8e17142d28b350bde168c2fc85dd01a21bcc37a8987133e207c4d383a106620edc09a8c1102120dfc05a83eb05be06b413182190689034625081df03c609840688225049e13020dcca6d034f090404c85c1130e34344284127848203cc2e0899f1a1a219a01cc54f0072083408140e183720384276813081c324e42a6813100ee052c066821702ba083c12889ed012e049c0798a9b034e2b34133803901c2040a107c1310296)) (q (ReplayFast.packedGroup 6 0x1b211cc0ab0e5901b638d84af00660a0c13f827d00d9050e1ef83d5050209f40a9830b061a0ea42494103872e04ca036c2d707b60f5413f827d06a20b52019c4370e3a1a6c1678397064a00cc31e83bc806711c403683250b4600cc28082cf072e1c5437f805597ee094a019c5670aea15dc21384630702338c260401f859e01b41cb8555077e18ec31e8b4b0b46007c391869f04a60c94380850118522d5c2b3401f872e0f5400f800f0a460cc42fb805500660964109810302c22b4410e8ae280670f6c00f8017047201e408e803280ab09fc5868081003e005c007801d0bfe17f4307859305d607cc0a1805515f50bae13e8b0501020f54007815302be2a9457182eb051d148e31d8b4b0c722cd435c869d1802315436c81f30ddd14661958b1289ff02ac37d42758b8e0c6413a44f18c3e18f226ac6ab18021b9a25ac2190c7512262488214886f10dc34d81fd0d6e0cfc1ea800f03f6057c36581f703f6101e37686d7017a06a42c88407185e1c242e980730be61c1c0ee8327030e2b7a23ac5cf16963002077c3b901dd10de21b848708e302ac390444181561afa21bc70908670c6c34d440b817a1ada203c137017a1bb21fcc4890ae90fd6129862d06890fc609a8b6d04a50f2e2448578878f057c11b43b387522f221b3c2070a450bce58082f315450d961038232869b0bbc61143058e0a028436942ff8c762cdc22742cf87560ebc1d883ad05fd0ace18d83c08563141c624428381021c1a105c5190acd065e36180bd0df9020604082b10346065c58e82b30415065e13f82b101020a0c0cb8aea850709fc1418add01020ac40d18b0b0242048c5698acf06ce175c1824283810206741584081801e005c1578081056101b627f827d050601b2158c27d04fe009207fc3b101fd02ae16780ab04fe09f415842ed827a04fc2cd42cf81560abc19683150e360f0c31d8b4b0d3631140fd86d681571c6c05583a3069a0d94176820b04fa18ec5a58b37059e33dc5cd8b3d084a03a404784df08c60d6438a436584160d9431d8b4b166e2e6c179842486cb02ac1d1834d87820cfe1d886b685ff09fc14186bb05fe1b0a176c0ab0786082c13e863b059e0bb2187c27f04fa111c03f82d885df2d2c31d83c285db0bbc385412f825e19e2105c27d160902ae383831504fa09fc16a834d08860c3c2b483d5003e005c00783e1003a1cac1b2872504161c3417686a1067e02ac04c807709d2144c54f436584960cfa1a8c07f08910d3618a830f069a0cfc125820b0e490d36384869b04561c7219fc6a100ee1c0a187c31504fa09fc16a833f069218ec5a58b3705de0c3c5cd8b3d084a023c231830d0e16139c38984430d2e0c94388433f862a09f413f82d707560cfc1d6871686930e8c1df433f8242302a187c27316962cdc1788b9a86131c2418c871c85df2d2c59b8c5919ed0bb617782ed18f90b3e5a58b3719ee0cfc59e42c5811e31f2105c28104fa0a0c1d2835106120c2c26f846304150af616984d508990ad61e783d709290a962868598853709c423783950ad90a6629c836884b72ed431d423b943227e4384843707c908d650384a11401088615f834c843f0c642368556833306643ee84750f710666238846f0f7905062058432818b12840994065864a02f401e404184e211bc2ab403d87620e540d340378762155a018c44d005e105422540298c16188a011c0230062066457d4025846a2c32011c5550aba00c4011802503060abc20a8b0516462c4c0d18235151a2c34014806515ae08ec55f8c1515c5009618a81a30569008e018802500462bec0cd82c50571008e01280230572068c01840238aba2c8c01182af00ca2b5c0188183005e10542aa8ae30282101c554833d007a088456882a504fa14bc1b2803707c900f611d825b0bfa00f425a83c680470abc0328ad7047600c40c1802f0aaa087c1f8802305360cf412d803d8bfe17f433384b5018900de17283488047008c55f40258062068c546803d154a15542ae803103062c8c20a8025055e3054571821f0b7100c60188299008200dc20a8b91055e325c15cca8d161a0ae458942a999d206240c28a7e853300c40048415055e0a6415482b185622c3214cc02f082a0abc57c4031805e1054157844b00620a6426a82b5951a2c1415e8b128533155420a855d005e00c415a82af08960a6c14c83a5151a2c8c58682c500ca2bec56b8189047613441d98315061e0b3c5718027157d0ece017829b05320e9420a844b0aba15545c884d116122c6c1878065058a0b3c56a8af10ade2b7c0c48abe856b08d454682b9079508d654682b5160900c6017841500620ecc11a82b1960a0ac458943b3961a10541578b6a80630abc1d9802f0536157459182cf15c6087c0188afb030a335445643cb97222c4a1d9c2af005e0a6414d84150896157411a83a509a2048c5e0430f805e10541878bb1029a0b942978410859f073c33f423585a6068c57c40c589e20f2c329403395ae08ec57d402f806610f42ae83f50aea10fc11a8a0f07f60fe401787dd018a14f429b8a5714d20ecc1678a4d06ae335407489e10b8a09ac190839717ee04aa167c235006615741fa8575087a10fc1fd802f018a14dc534853d14ae0ecc50787dd14be0e7419083bd0c762d2c129864913c1031650787dd13ee09444f08ca10b8a) (q (ReplayFast.packedGroup 6 0x9e435a45b18a020d9213cc719072e09e221ac43504fd15ce1d382390ae5167e27b8c290a0209fc29c8562883730a4280848308f206321f4c5390a5e08521f0c3a70aed0ce619c84dc869312941f4427b894e0f8213cc27b04f20ec42fb43438c760d2217ac3950836196a11ac3a70469012617a80490685165e172821489d714345a842ab89d60aaa2aecb4b18ad15261038bda858b0a4c2ae84df189a16ec23182c50ab10a56074808f052914962a4836e81f30b9c07c434b8a4a043c1a545958a02332a2c9c997017a21722c8c0770fb1163e547818915f9163600e856f96b610da2abc2730aad15761d28c91167a03a433c8cab0c7d15161d783b110d900761c9801c810b0ea411a403f807e021229ac32517f508d65a9823489132d4c244449396a6124a0b6cb5302d906d65a981b487c72d4c1f1422196a608821a7cb53069d0c3e5a9830e801f2d4c00740e196a603820b2cb5302c9051e5a9814685ab2d4c16a428196a60a0207ccb5301f109fe5a9827e84fb2d4c13e425996a609620a7cb53029d08e65a98238842b2d4c10a402196a60082296c2bd07162cca291c39301fd14160c28afc82071284192810289ff0e5400a44d5864a0102261c39516c6113a260cb35068d0d5e33f803f06ad091e577824680e710c403982c085af055416b44af81ba013c2c7420d809e020c2d840e7841a039a011c5630046159a1ffc043061905b628d8537094a129c070856280a7014c0b642bd874a0ffa0d1c1a3057905a62408c5a807309bc01c413b827605a2111c26b044505b60c5816c876f07441db440f84e2103a0dac3b90b1a06d41a7449387720d3c2c44489877208d611a858a88f70c944654471813210ca230c0db0b6e18f41e14459875e2fea220cb4b0c7630ea21bc26b184910ce1a380bd1699106e31881c0876b043c1da440b8b82308a0b5c1a9094205aa203c27108de0c7c2ab43ff864e31821fac33105550d6e08d835a87d311e42c583810af10f961c2846087c70b542c343e18a8a2ae21efc50d170d0f6e3d683d586420c7c3e3439d82de2aba1cdc325127506660cc87690ede11b43b942cd86560cb4166831086fb0c9442e437785ea0df41a141b5836a165a1a8c321078508d611a8588869f151429f8214868f0ec463441c5812e0714600417b96962cdc0bd42c396962cdc67b8b450ad50aae1ce80f307e9088603e807b004106362bb83810b1205065a982c280970fa4025818d04420aac0a0433f846e19fc1ac430f8a0a049c2bc847f042908d620d857908b208d2185c30d053e2b7a184c5370ac90bce1c883be85d71a043418b4b0baa04dc130ccf707fe2e6a007c00f04c10b5e0078cac8373003c0dc40e1801e03820b2c00f02c9051e007814685ab003c62e42cf801e0d3a161c00f0a590a060078c2681f3003c07c427f801e302213ec00f08f509660078c068477003c3284239801e0dda11ac00f0585085600783e48043003c01041a1872a0ebc19f419b873616520cbc8471052058e125884082bf10640cd8cde82a728e44c984a1146902be11a897880a3020c02840ab8c1630c2040cb5b186101b610389f480931774312401f8a3a2d1a007c00f0d35005e1d78bc2802b0c94062400f801e07cc1ef83db07aa0f8400a801708162b2200bc0af001e1c6c27f86f9064a12441958016803b0ebc159400f8e360e5c0078153003a020418a871b050209f400f868b0d0a1a9c34380ab07621aac02486a3085e0f0431d863d1696168c61184c70d2e118c5ac40498d16085412c8696803f007c35b403394de18ea00fc01f01020c5438d83b1078218ec5a5843717e61b8a00fc01d01020c5438d80330d62012400f4033801e12e4019842f0e3d01261d88bf68067003c1ed83d5003a11240a98aa7012e1b5a00fcbf30d89003e007871d0e36020418a869b072e00cc00f86e90d860ec45fc401f8e36020418a806d0d360e5c00e83af078218ec5a5801f17e61aca00fc71b072e0c541d783c10c722cd413f8049026a1474082836f003d05160c9819114fd003e38d806d003a020418a848903ee0b3c00786c50d0e1ac436485910d8d003e1ea800f02be1a6c20386b680db020418a871b006601b2064c4430ac901b638d8239075e068200ec08103fa0b540fe81f501020c5438d8197047607f400e83df03ea051404083150e3601b41ea800f0b16161c064838107560cb438e81cd0c9e15e403f816308c6069421384c70cc6182c0a1423b81020c5411d871a85ab0c3c1964197872e065c34786af018a1a8a141cb630cb508ee22083b103430e5c0558bf709a9065e0d086e9032e18820d0c3af078218e431d8b2f169630043718bc30d9d050e1cb83c081df0ec45ff40c980da162c0778586810302040a180af886e1c6a040c71b01920a0c0648081001e007405782ea819309f413f82d50476032413e827f05ae068456f83df07aa1254007827d003a2c5c05782f306162a8a182c3af17fd03260fb823b002f007400b80c9060a2b1a11dc2af0e3609fc13e82d5061212e41f183df07aa0f84219823a867f167c2b6430b837e1b52182c6b70dda02f434d406d80da1c6a175c30515410a0e38483170e0d01b621b806c84b32fdc611406d81561c8438d839704b201b418a8497068e118c19f83c10c7a168c261871c81a309bc06842598656) (ReplayFast.packedGroup 6 0xa6200dc01b03f62fac25981f90cce00740b4846d00e20cb421c848c80e32fac0fd81f90cce12cc00e816908da006c2f7856309ea038421f84170c1e33c4057401d872e0072037c5050625006e1cb81fb17d612cc0fc8667003a05a4236842700e20c5419682c7087e145c297838107120eac1b783c1020a18f403785a3098e118c16681cf014e006a038c1fb17d612cc0b4846d03f2115466e8071087e14bc27b82cb055207440e783fe80e3183c1db807115e111b60fc83e988aa15942b38cdd07d210141f2401d97d607ec0fc8667019612cc19586050ca22c6456383c10b26199431e865508aa168c66e801d15e2109c0c484c7151211b40908ad512c9141629c802f08950f961f2818b03222b6a00ecaf1003a062c58a42298452099a246cab502d203821f2c50515c90ae609385650c6a14e41f4848d061e06c41f240af857202ba337c42511010b2e1658cf080df164c037885c8ca30ebc1d8888310aa08ac443401d8ca20072333c47b0ccd188e59a86390c4519a60c78ade8ccf0e5c33185a7113d0c4e189836e803b0e5c33185a7115222ac00e889c8ccb266c2d38860841718d410546638fee1fa406287f08cab02f432a4657872a0e4c4c646558942218a329c32506362622328c325063623122afc0bd10bd01561cb805485470c64062414d8a022f243228383070214e414c855f05420a8c0a6402980521a0a1efc3a707bd19261dc8be68c8f04045b74645891a30a2320c4b302d118fe1ed824285b7108420a82da890312043e6459d8a1e1672318c37905e5003e1d4800e8c5b03a45b74625828e06d2310c12f1755187e55a8cf916dd17be29c85ee8c1f0f541928a008bc70c6c2d345e18bc21f522e3c31b107908ee12587e08037045408c85c70476006a2f0c79904961f922a6c7930f9e092c3ee454b8a960294010448f8f8e0c643da432f87621cf213ac32f04ea2c4a0d3c3b1034d12063e384a10ef90d6e2a68b5d06b5085624784810429053e0a782d88a97178c010431197760c42208c54b0a8610422c7c5e10b1d1816192831b143102be25980af163110fe21c843f0429180e297848c8bdf0ccc07083e90b3b0a5c2ce45e3847618da2ebc321063627e22e3c1190b8d174618d8a1a8b9b0e441c9884c8b932efc5f08ab889df13bc27388308b8f0454010419b86f2066a296c1fb03e61f0c260849109e20cac29644a985aa12a22dfc141094e161a0a4c347017a0522296c7c30bbe032c56344f18c06174452742bd8502158a0e1c393050e0ef407cc4f105ed00460e182bd0a5a004407c45158282161a088c1110b7e001a246c48d08fe085227fc32509b70e5c2d3442b885611ac263447587da11d226ac26b02590ace1a38b350c720ec41c982b28983019451b44af88061452018c5630062159a23bc463196111d6257847680cb01940fb87c303e6175a238c5e30bf1103e1f585f885a72cf404780e909b508fe30283c0803b181400e406580ca08fc1698a510f8601dc4eb84e903f60c044a342d38f8607ec207881d01de23aa11fc7c305a601dc4d389d704da21bc05e81fb128e06a462285c1166a08fc6348ca513de0eac5e98a5285a70b4c3e1440f90b224dc23a834685a707ec23782d311d60c045fd84df0642250c4bd42d3872a103c19082d288df0ec442c440f84e60e5420783470b9e2d2c59b8c010ad6247c26f8942881f210c40385f512850b4e1e08bfb0c721304403415386422fea032c40f02a628cc51a87c310b20b4c1928395076201941e0863b166e31e42e342d384e60c941ca83b10b9a01942e283c10de225ac31d80ff16962cdc01e810b020e2d3c13041538f860b4c2e484ff08de0e540a98655026511be4d38b31149d0c46021831085a71f0c00c846f03f2032c32a85df0bd2023c2388ac7065a0b4c670830917a6146c21c8b9107020e245b9831088e317bc46942d3957a11c40c482d314f911be23784d5076226a44a4860788ea31a22f0c19318ed11c655e818b1595103e20784708bbf19a442c440f8f8607ec2f089a71442251c2ef8c8d081d17862f588590cd217842f446058c762d2c67e45eb8132025c49445a78762169c1a344718f8617ac52789a914460c6c23888708bd71f0c2f5822b144117be46888a100ca1fb227fc4ff10dd172652985c910e917ae2f780650bd5180e1928cc68bfb11142b044af8cae17ea13cc279095d083613c820c85d709e4175426184f2098203ac27900e9039613c80e4827709e409d400784f2001a1c6c279071917ee13c86028bf309e4303417f84f205fa1e6c279079917ce13c860487d709e41f542a784f20a9a2f7c9a9045626122f5c8710456213a207c1a9081d17a65948b9a8bc30c6c50a45df988a33f449445db811e12722ebca35188224da2e9c31505891746192831b1445087e136821e89ff21cc40e887109fe21d22e4c5c914b513561d8806509aa23aa2e6ca5500ca26aa2e4c9af00ca2962237c871064a0e542e48807075609c4237858b092e2ce22e3c5c71355172640384d510e1171e32d895e8b8b2ebc31882f2849b093431d415782ae08c21d1c0bf01472d2c59b80a286af137c5bd40a384f209cc1d18cf7025a2f5406e802b0145056e0ad8ba506ad12d625a8c3a8b77173c3408581099216e628e810517150bc62e086390ce22e6c17883c084f3))))) (q (q (q (ReplayFast.packedGroup 6 0xbc43c443718cae0eb432983c10c7218ec5978b4b06260dc45d4896519fa25ca1b8c9c10456263a1b5cbff12050d261cb83bd0c762d2c1a4862105f50b9e1ca83250aae0f04231863b0aba32c2054cb9b084a023c23b400d94f614fc1a782e7001a143c01d80a886d30a8422f864e86932ffc49a4329872e097c02685270a52128c19441d18a1a07540e88cd2867f2cdc5a58273173633dc2b6808f01d2118c19f41d3990e074c2ac433b86362fea194c3af072e0efc31d8b4b17fe33f41944339864e0b12194c3af072e0efc31d8b37009a09cc0d0856b05da11d2177cb4b05f631e44854267864a0bbc60040df835209bc1cb8c31009a097c0d086390c76190c251852b08e618045a582ed04ce037c09541cd8a420732191c4b1083a0da2189c9bd175225ba0d7c1af0c6d0c461928996861f3004478430d8a42097a17ec3af12810bee600893e81030204600407b835201ea178cbff11e9011e64989f4801b0c3402382970b2d0026006800902390b261648808858f2024164882c827f0d24163813e85bf081c17e84491a02105455741b5836a0f8423e848b09f2051c1f142c982961fba0dac57f07c215cc28484ad07c5003e007847d091618941a784fb0671003e1d4857b0afe003c28584ad0369044607681108407080c0b283d7095a145213dc47d09160b5211cc48b001d04fe1a485730472120c09f827e80cf09ec033405986920b24576854700b10af628082bc81ef03dc07e8020829b13dc0a6420585be126c23381ab08ad04fe16a8660827b04f409f8600800f081400342c384e60b0a168c14b15350a76050829d1845098606e82608597194c3bd42c986920184163c3cf058d01662a082d504fe0162163c4a707c50b06192873a857f0ebc2e08b4b0b962cbc31d867b0b060b441e0426784be1824293852904cd0a8e3ce809712110a064988bf30f7905a628d8ce502d20d9a0bcc5011852081c241847902f20a042fe42a1982e12c420f8aae831b1404614812708fe063214cc3f907960d2412c8381094e162a145c1b30c9d0a26132823284cf08142f94245984623aa117c7b917e624b2019c033078508a66388744806b00d43e5421590c231c4401421184e60e4c17841cf863221720e6c3af07ee15f20e5c31906361e0a0e4c31706361eb20e2c31706361d9a097c325025e0a6a0dcc2710b8906c629e80c883471f7417d876e82f70ebc4314169883e322a0b0c32915450566611876e82af0c6c009412198461daa08ac09901421dd200ec01d0f9901ce191807281cf183c1ed40af8c0a123a053c3d70b7d01962b48064811b000c296407d84e605ea03dc26f038901be0c88b8080cf0d240308259070615d4241827f069e1372030c2590aed01761458289081d0166285857480971ee43df84a10ef500d6638876a80370afc025400383e607ec001400584e61712001c1f9000a006c01a80a700b201ec00180e700ce046c5db836f0712108c2a181cd042a072c24e4003800a01745b78ab50246000c154405d889a0f6c1968b1503162bc202cc035003607e4002807d00ba17bc2b1856509ea140c21f80af024201ba01ac01b03f200145f583b90532162c06582a107a206c422e85a90eaa01841f28059006a073c0b0808d0371006e002839703f2045414c814f097a006c3be4115800a0e5c0ab877d097a045400dc07b09220efc31c863b165e2cdc3e3801b17862cf43f184e70fa9045600281570efa07e405384bd00fa01741f484910c7e10fc27b811482af07e41dc858b05420f440d88beb0b52117406580050eaa01841f281cf006a18fc0468161045e08820a7c45519b904562f0854d00522f0a073c1f919b902be1ed832d0896105c05740db87260a8a053c7590e961d7c1cb86150189022e250804c80f7123c03d407d8c820176038848f00b901ee02e83930f6901c61b88217044901763be87cd018a1f1a00dc7dd0e8a2f743f240138fbe0c643df400583e601c40fd81f90596124400d8005019601f403d82290a9608bc08a805d02460cec03580e70786318c31e85b701b6023c58982c903460dac1f2838107120c42002c07103f607e416584910036032c114808b00ba07ec03084b302d200140338cdd0236053c092836f156a19ac122801302ae1042002c58f055200140e881c9039e0fec224826707b2029c20a811b023204541e482c70421018620485c90b1e0184154405d872e199c02e83b90b12162c60b83d10c9a05643238ae9156905665af8b230ab62c72045c1fb01160562114c3250b262b22045c08901162a220acc47b162501c60fd860f065a006c0fc844d162a032c563859300e210bc218855f12f9055630d82c0818f07e40e881c9018e15e42ba826702b205541cf40c783a2072411480c685af05145474229845215d2166c0b9016a0faa165c1fb0656181458942c7811a0b5c0eb42b9980a22da150c4b3182e2fa20a7c36f0846192c0a7429980ce337408d8524826304c45c540a7854210541b7408b839e19a2038c39700ba10b445f405d914e169c3f9405980b201745db401b83e6006a00ec863017a267200dcbeb03f6006c25982b9003a10e418780710aea180c2b14071870a13cc2b88c51087d00760fd8beb09660ae4248812703f21414225856307ae105c280836f003a15e422a81151726022a00ec3830702) (ReplayFast.packedGroup 6 0x6645a58b37184610943b9411387be000c0dc815902261f3a0dccc3b0c762d2c0904169801a000c042c2e9015a073c1958aa301322a64398832f096901161d887bf0c0e24ca006c045004205a400680850f6a06861d8810b8c4631a2042c487072e0ec426c8bf5077e1f2c00e86390c7631e4619879e801b2fac1dc858b00ce032c25284a7099e132c2c4800d0f6a02f4564400d8772000c006839709b22fd4085822d0f8101160b48021008a0e5c00187b5076231a405085cf169608ba022c169004201141cb81a0808b00841dc808517d606e419983a502020d540e58b6705ca01120dcc397037208b451680a10f8108b613983b10c4617141a387c88373042c0dc41cb86660ee42ce834f06462ae20dcc39717e9068626c8bf5003a1204026416982d200820c5c3210e7905a60b4884b072e0ecc0018beb02f6218440181a904e20efc31c8c9304b5050e0a1886282d3212c0b4818b03420e5c0dc41c386022ffc1d7854509ce22120dcc00302f6217c40183bf04e218ec2e28b3710ae1544199810106ad062e20481fd19c22f64266818a836f1d0c398873f065e06e20c5cb1d15f6062c3f541a1890e21820b4c1690006055e1cb815682d3212c001816911061d1c1338810831b0b0c31d412f825e0c0443f84e710d105f6440874504ce203a0b4c3b9010a000c430885d0e7a04bc4014157875e022c3a08bff101505564408745002a221a0a6cc4110c1050e250885c82530a6c3fa412790fe1714434407584e60ec45fa8075038d044e5ad82f2821702f43e540ff878230ec16040c7901e025c3a240a3872a0e4443540a1864a169a01ec3970762071c5fa83bf009e02fc31d8b371682028a015c09f01e204a2014c37d0e7900864ae8005800a008401581fb01fe031c050802b00060234014803d18f216ea01ec2730ad233bc1d783950eee0dc44b78969064a0afc158850718960f042ab8133007a2e6c14289630c7a12ec0678154805309cc1d78395066230c40148bf5009a097c0d085f70c7218ec1cf840d0a4e114c0438b3516960bb4116831319fa11a423840ff818e028401583af072a02341c283c10c7218ec5978ba918f2204a063c0a10056209c4de83b1072a02343c48325078218e41cf8b35189e25d2050c02b072e0284063808d19de071c12f81050a3a2e2c4b340c7875e20944108c290766049c0a6847f102e30ec40e82bd0c7216b440940a1872e00ac41389c118520ecc093814d08fe263c4d782bd02ae25d408780fe8057239c063802a80cb072c165402b805602844cd8c290a020ecc2cf817908c6250c089810b00c9044e1d8810b0ec21dec089877882170e5c1d8817d01fe050c31d8b4b1802091408788e0814300ac1d880a104c20ec41d9865317f6239a050c7870ec21e0c1d984b50ef500ae41287f9104e30a4280821707660ebc231881b102e02840158815128612d44104021800a00840dd81fb03f205a40858819031a1a343c180830eed0636046816912ce0e54087831082170014010818d13350086010800480cb1e1c10b877e80432fac0108065103230c431c863b166a31e41db402197d6042c1d881c3004206dc11882590f0e098647985351375096610b859512d108c61cb8c4f021e173c07f8b4b03960b2c1d9878717e623ca0e1c41b133500861c8810b07622fac0db8c31004218ec3c38a6f11e506de4d687c311d60ecc2788bfa82172fac41287f9103a1ccc1d9841b075a194c5fd408387620e541df81c717ea18ec0858b4b0146020c5cd4113814200ae18b81c2800b26640158819000a044c0fd8101011a0e540e08639166a313c31e861b0c762cdc5a58273176a04b42128b3d03f2081c047846309be226c4b7877704562594625835912c6045e1428072822702341ca81c10c722cd4627863b166e2eac5da820712d100160158819000a031c139876102020ec41ca83bf0c7218ec59a8b4b166e2ed4612856b040e239426f8cd9076d031e40c809b84e20ec41ca83bf0c762d2c59b8bb5025a15b410081bd0b3500161d8809b000a23a204dc3b104e217144c8407580da2d2c1a1406d809e0984095402b9032266c03680b1072e121c1d883bf0c762d2c03a802b0f0a07ec187402b872e0ec41df863b169618e4597802b03f60ec41788bbd048901d61cb83b1077e18e459a805900ce0a641db406d80ea026c03689ab137e33bc1cb825f12e216e40e3406d813601d41d88397077e18e459a8b2f00da02345de801d026d01b61d88397077e18e459a82f100da0eda04dc07507620e5c1df8639166a00840fc808d018e340c2d48c4f0136081c65482a107c5026e67083e5113500861d88397077e18e459a81ff076e081c327809b02e2047c08b81130cda0be40108195036e0b5455741718c9e081c5c58ce70a8e05c40ca866d046203dc0db8258876f0ec41168bff11d6313c470407580ea26641ef802b872e0ec41df863b169618e459a835d00060bc4602825f1822132428e804f020a2e2c4b486eb0056238203ac3df072e0ec41df863d0b4618ec5a583b9010a162c24b800303fe060c1db88ef0ec2239436688e9064a02641d081a7098a118407680f1017202d403a842d11e10ede5ff8c230ef509161228984822318e4618402b84de153c049812b00560442188c31101fd0e7e63c863a870b1ccc192882085e3)) (q (ReplayFast.packedGroup 6 0x3d6264820d182102263a482550ec9018e627874f0eca308c3ce82391732057a02bc72f0e86095439b403b80760ec45ff893d001201a44858255111900ee02b800900a201a4035839703ee00ec0148032807720343fe880b180a0c944088461001e00ea02bc05707622ffc02b800900d2018c1cb8915041e252a031c063112209544874063986218e459a8c4f1215015e004806b00ae07dc0408871012e0c9423040578fce203402b82550ff9017e180886080af018c004405180ae0024109839700be0cf4080808907620efc31d8b4b1932081c02886a90ee61e9c0ac8215012602740e38bf5020e09e407a4051842604041cb83b1077e18ec59b833d00a20e5c073c68900e902261cb87450e6231c439d80790c760cbc1df4079966e197419f405f80ae0e5c0ec805f07620efc31d86431696056403c86a90ee61f4c10a809d01da01ee0e3820d17e901e61cb8b4b02b22cdc1398bb5084a080403c81bd0c1101e63b68bab0ee1017e0db805780ae017c1d8807b00f10146028855080f70ec41ca83bf0c762cdc080865d1905017e02f81f702f9017e02b810100be17d4641405f872e002402b81011932081c3fe880d180a204402f863b18620f0c26083250c92202a02fcb4b166e2e6c59e803b09be0cfa02bc0570762017c03cc397077e18ec5a582fa80bf015c1d8800917fe017c183839717ea02d40e3810707620efc31d8b371696076410081f700f21b944ab827317361094232859b012a0b340d6407983ee0ec41cd834880bf0ec41cb83bf0c762cdc5ff805f00d3081c0308c9880bf24345d5891480af015c260805f02fa203c5ff8649075e221a031c207060d017e031805f1019018e5ff812f03860eac5f3405f900a188419281f71015015e05183ad077e18ec5a58b3700ae21ac61a880e80af0eb40fb811300f62eac406405189be320a01dc099012e2002012c10f06960dd40e3400b96aa1542004c00b004a002407e822d03ca089c5be80f7052215d2004c12503ee009401d80090232064a01dc20705be0642012c05703ee0094080806104890096005805703ee13f401280b104890096092820702e619b408d867f05be01a45b2817508422aba005c145001603f411681e5044e016a005c14503ee0224092800900160ccc641850f004a0aa42c7821b0892192c1c084170c55009619982471a020e0410d80f68013002455b822d0412018c08e400b828e04940a2805703ee0224005818f02320094154858f07f61964224828903e100960ec8aef03da01e401283cf0832017c16c823100760cb40738050831f00241168063032505160fb814502020a8a0a2c05709fa05120a3c67f095e08da0a2c397054623341178c8304e604a61e084df055903de16b818f028a2b92005c1eb001608b2044c1f700c2015c16f8207024a046c27681b880d30aec16c82a080c3081c0b9828b01ed015e12d812903ee096402b80fd023e08b41178061001e2f64056832b03de022456a874e80c3047c15883d3173a051c2c583810aee01845be84210366079c03440578252096c0fb82b1024a0af41178057001e146202bc00907a62adc0a382650412015c08e4129825203f408081f704b60a8c12c822c8547233411788c70c420a8a094c1f704b60af4466822f05461884463812909820ccc15c8bd90956124a15cc50f17ca167419588b885472cb43ad8bfb1129015e02b8c7a84b7081c0b9828b01ee0be412d82cf0561096e10381f70a9213041d682df037306441cb822f03720e3a122c4fd05460e44179825b0c7218ec5978b4b048a0a6429a82b8857b096461e858e857322645d38888848b091444a42b18b0e162425684ab0702018212cc1e518d60962094c3ad072e0efc31c863b166a2cdc0948c4f117622dc5a0888885471d5c5ff888e8513017c14442a18ea22ffc44541c98786175c0e487b4848b30043ad41918c22163a0afcae30322061458e815f15f5064e5468245032601e420c8b1c85370e44618833106810a663af8ba70e9d09ee057851880d3048c03480f684cf026415140d18f4e03445fd8916810f0efc31c8b350c76013412f8c1109920bb4228840d0a4e0d7c2fd85f7010e179200fc105003d098e3a38bf31021098619287ca82ef03a410a406982ee01a20f4c3ad08dd051e0a381e918d5096e46f82b911b908e61e783d1047109660f68ac0836f06dc3a241298fe204a43f3424595f606245464231823e0f1a117c61508f61d62116c58f17060aa210ac26f072e04aa0e7c2af07aa090a0e5cb4b072e05620dccbb50eba2d2c6008bb5112d05665cd854f0ee501460448b09158e2a8c0288b18824f0804131411390d20a6c40240d193ee0c943d3407b853609c40934035875215e41b4827b0b0d00360468035001a130424387c3015a019e2f580cb0bbe2a5a01ac021001a00d41cb84d90f8500d643887c30982023440380d100f61834427400d801a044c010815900ce000c1c985e30069019e00181590162167c03381a387620e4c2f181a303721dc40e3825f180a041428e8b8b0ec906e61d88c230b822d2c619863b0b760bcc3d041a387261dd40b4cbfd18450566001821505d2019c00180ad02b218ec5a5824901322a920acc39307860c6c25e83be82270084006839302d2178c1d881130006066431d8c3b0346197c0ac419985d2) (q (ReplayFast.packedGroup 6 0x18a41bb40eb910221a4068882e81cf20cc0a587f481bf0e6c1b1893481bb0ec417940d185fe30c2058c2290e75027617a880c802f20bc41a8017004101b61d8831b00d9026e2208436812b013c11d409187620e5c1df808b0c722cd4264863b16960e5c13782150a9e027406e8b35027a03d2044c0091055020e6588b6680ff09f4008407b8eea0c6c4994079872e00243ba8933120a01b62b783c080d30e541d681290045017608a87be80b301fc22381a503020b6202bc31b1425013e1298b4b0c7618c4155403b801223ea01ac0090f2100be3cb879316821d8a00fc321062e1cea004c39704260024006835d003e00bc002803b035200d41d683bf009e18ec3058271024e2ed2027cbff0e8900ee01a821300121cc400f800d06ba00ec408802f101e084c004803504e6007c00683ad000a0efc31d8b4b166e2cf45da8c79173633dc21284df07da08043fe8095012203a411b859b03560144027880509c603b409d8afa80a30654670403b806a084c00f8009001a001400a880b0652097c407851d007500d61cb8034809f03ac2884035842600d400f8009000a003426c81c7020a0d9c0274035806a002402882070426001400683ad09b20efc31c863b13ea31e43f2405180a200d41098009000a003426c81c7021e1e9c06f87a880a3007c0288057049e0d9a02bc051006a084c004800d1862081c31c80690c7501461098009000a013400640358426007c004800d06ba00be5e48381076630a428085630ace00bc5bb858b09a20ad424a83dd08b6193c2a9401f842600240288057072e00340e0863b1696016401a83ad003e2ffc0fe874500f2092202cc80300af0e5c1098009001a0eb41df863b166e001426c803500a20cf402b859909be01642a887ca80b3039c3b94057838e043c26c87a70d2201d2028c0b10069011631783ad06620d841cb831900560814153838d0c2e10ac21483cd04ee1384143829a806b084c004800d075a00d4022880304de2ffc3a1873f0b8a1d12022c035072e084c004800d000a011410380511862071c31d810516961004074813080a30e5c61884d90c761db43b88be30ee501161cb81a11862071c31d810f166e1e9c3d08bab0f4900d61cb8213001200341d6803500a201640228c310c762d2c131830d101a2ffc3a1404584260024002800d072e00d40288059040e121c0d1805d061a0112028c035042600240068051186218ec5a5848704923004401405184260024002800d072e0684027c1c7021e1e7a01ac3970426002400683ad000a013c0288157186218ec5a5826310062ffc01a824880a3015c028804e80bb0e5c61884d90c7227d43f14051842600241cb800d06ba07040e3863b020a2d2c6738b8b00a2100421180e90c320d9202bc213001200140278397001a13640e38771020a0c343ba805182e207fa027c213001200341d68005009e200c5ff873c809f0e5c1d6804d009e2ffc3cf404f872e083a026c4d9038e043c3b2401f875a0e5c0e0817d17fe18ec3198740801f19c433c8b350b4a04d459a8137027a01b2004c009003e07d428840098012200c1d88009009e003c00f859f02f2106c01d83970a3a0efc31c8b35165e16044a68c4f1231003e027801f001e01441d88397077e18ec30e8639166a002402b807b1232244c368890d121e30a41d9825f009a132460881090eca099c23189090a4e14a424c810d064a02d402e82f680f72cd46278c331299015e027801f00a20ec41cb83bf0c7200245e483b3015a0e0c1c08aa506da0454499400983ee007c004804f0766015c030c097015a2a9202bc73b0e820c641a6403b8a0215dc1c185750ac2137421a400983ee0022007c0610b6100261d8804f0012007c00783b30f9e0cec50f400f876212d429a83b30f6d002602b804f00120e5c1d88bff077e18ec5a5854f0802308c04e80ed07620efc31c8b3503b20ecc3df869501e900261cb83b1077e18ec5a5840101da153c04e8639166a2ffc02b81d900121f8c35280f48013015c02783b1072e0efc31c862f165e2ffc004803b0f860ed45de800f0f5100ee1cb83b1077e18ec5a5854f013a308c2008639166a2ffc0ec807b007603da03dc39707620efc31d8b4b080203b42a7809d0c722cbc5ff8ba717ea071c356820c80af013c00f80518a022f241018c29070233342c5404f809e200c0fb805104e60ec40278057072e0efc31d8b4b166e04ac2b580e909be1dbc344808306ca1d92028c93f009f014402b873c800f0ec41df863b0c72071c5fa82ed0c02013c003405183ee026c1cb83b1077e18ec5a58639166a015c0ec854f080202743e986a901da03d43f2805107622fac0fa87c3189e03441038ce502e6189c28d405183ea0142034cc7913ea256a02bc07b00ae01a41d88397077e18e431d82ef1866250203dc05700d20e5c00f83b1077e18e459a8beb0982313c177863a80d303bc02b4063989e130202bc80310c207dc620885c807705bc18e401f83ea0022007c207073a007c61b400980120144007810103aa14341208236801f00ec004805100d207641cb805707620efc31c863b166a2d2c03187c3001e1f443528771042a153c07680f100f5003e1cb806907620efc044863b169618e45978b35184608542a7809d01ee095414c800f0ea503de0ec87a10d221e74076800f0f52) (ReplayFast.packedGroup 6 0x19e43058c3109820ec40a9826f067a0d6c066800e80370ec42038c710ad2054c00d87b900721304618803b81b218ea01cc3a5072e01f431d83db0781009e0e781fd003e0ec40a987cb0072073c00f83b102a6001c0048487074e2f34056803b01fa009c12b875280771e543ad83c505a100e60e781fd003e0ec40a98009000e085c3cb875d005b056c0a58ae2805303a4083401f805207f4044801f02961faa00fc0070052007c01c88610012056c19c80ad03c62a6a00fc029005a022400f848710c213a402f873c803f20fc05681e3003e058201cc049005100b6014803903fa00b201cc089107e09a442f8007042e2fac43084c1031601a2016c0390e8621140168884807300241cb802900ae07dc01d8739102a025c0d48038807700240038057005207dc10b839704d2008c26f803b0cf217b42a880c701ce23b4412403b872e1694305803b03160f0202bc835105200b439a402990ba001c014805700b20eb4260814d0e8a187c05840598a6a1d1405885d3008100a642e800700ae0e5c02c8235070e0eac01480850a6a0f0439d863b16662d2c0bb405982f614d439e40578052090a01dc373075e098a016c32108b1001e0168007126900b6003802d0076092c49f4031801200c43b140338ee224bc2f188f080631364010402d800e00b401883910066037401640538b1a2492027c07b00f100ce24380090ec623e40fb8066806300b4003803b0ed60ec41298b4b0c76037a016c803000f00c4003800910ae00b4019804f146228bc07189cc809f121c1d8805717f500ce003802d0066215a018c00700621f0442b83b100662fec1908a310602137c4a189fc8063001c0168031090e07dc42b83b118022fec2e0831b166a0d1c4c14031800e00b40188033876214d4516403190d214d41d6854517d62192016c7c1000f001c0198031005a013c22786790b4a3002027c033000e00c4016804f148d00b6004802d04e2014c1d885c513a5014e2778300805b002441983b106d5001e003802d128600cc0048443041610141fe83d1079e137c2aa839100a609c42b586770cf217742d28059098203bc600839104e2250c26f856b0cf21694078405987220cc458e8ae300de0d12029c007005a250c01980090886082c202840307fa0f441e783e7019214741c88093010213045f581b1012a218407781f7015a15541578059029e025c0898a9d00a62a9a077cbeb08860c9c26b81f7096d025641989e317e608f42c04081801200cc04080938e8a02543cb403582862062016c033005a00c401a83b10496018629a8a44806b0ec4004853513a100c600480330f22092c3e5402d80660024018803504d200b201ac833188220ba018c7450e6a03cc01480308067018401980950069018601980498e7a121c0304035890e00240448027072213640fb8020806700d40248009012600cc0278a42806700cc01a4093806603bc4174033864a0e440194035812600d406ec253169618ec06e409380920024049404981f2025400489d101f20ec40038535009103e6003804910ba14d40bd8beb03d10126004873d012a0122066c79f04a21d5204ac269023101261d88793096a1e3c0b284390aca14cc06640318336130a003c0090062001c02480ef032d0126003839101f1001e0188007001209bc02483b102321e542e287968093025439a4031800e0e440048049022a00c42438bff00660ec42e34031801204541c8803104d200cc0278119064a21fa08ac3910e721e34137811480930e440e780f9090e00240138269009204661c8811581e6041a024c1df0e7603cc02440f9864200ca078c253004d03363cc80910f25024e39a804f0e85019e2f18020805f00bc5004031938e1e34414802f876214d200dc7970f26101c3c640078722006c017800709822fac137803104a6092c0798b4b020e18ec07c83510e8900c6004803107620efc5ff863b0f2e1e3459b865d004500c639a83051069001e00d802f072200241d68c310c7218ec59a8b4b166e09bc5ff8253042a04b439a879701da03c40498c4f084a2cf427181bd000d00be004848703ee02b40178aa503fa057422a811d012e2fb2017c1f7090e00bc1298b4b0c760722017c0ad0012009c0408066804f1cd407e878e8037009c134801b005b0e44079824b020e05f200dc027001209d40b2801b0a7215940668ba1082e2b8c1b7821d023e2b4200dc27502ca1554004802d0036033421d8ae3084608740d2812315a100b613a81ff04060e44276824d077d009e0048119005e00c40c1855504ba17fc2ec801b15c60454016802715a2048c546411582720fcc1f78b2317de2c7a00dc29f032a06740cf8b0515f62a3400d8b1c806300245f5811500622fbc5d28b1f15c6016c0df85a1154900be00484c1075a30c431d8b3717fe00ba08cc39104ea05941ec8009024e07d4066843b0a6614e429d8ccf163a046c08c8b21097e271a093c00902ba07fc5718203022a04740c2817515f5045627e8114823b057c02d411b819a10ec29c8421163a046415b8b0c823313b401083bb0c722cbc00b85a704de1e4c3cc816b0f1504563a685351161044e1d883f0820f0ec42e183be81fb0ec41c9816881f3058c42340f7863203e461d40f5872630ec1e0831b0edd01261c98317050e03d431d83bb06f60de402440f58c3a)))) (q (q (ReplayFast.packedGroup 6 0x841ca83ad004a003c0fc8005004200bc0118821005a164c015400f800613041d683950022008406882f504da00140178823131626e44d18325078200dc31d863d08c62d2c30d8b9b001e023c4be8bf1050a01cc0fc88a680670004018803301960e5400184c1075a00bc13980110072028419283c10c762d2c59b8b9b02562cf407484df007607e401f8233046e0d94104805110961fac41b800702ce2bc455e832d019e0884540403f814220aa01dc3ad072a009201cc00309820eb41ca8033002209cc065802f0b26042c1be8853078218ec5a58b37173604ac3378b3d011e03a423184df007220bc11b836502a220ec3f8816700a22af201cc213093e03aa019c02f0f8e1cf434c803c8063266c01887cb072e02844304031948a00be0fd8000805b00b4117825113d500b626d88a504a225ba015cbd3071214dc28d83090ac62dc420980e10a06117c225802d03ae023c015831503a61812016c381070e010c01f8352805710cc2f489ba803f06a400f4029966a2cbc023813703b6160a013c4910001008e010824b1341007e137829c80370e64015400b8376002a006c2130019001e05281ae800300240058397000e006c00f802710060ec400080110ec6008c33c85a50241008e59e8b4f09be250c3b84011863608fa000c00b0002007c40183b1072e001c013800900220f0431d8b4b166e33f459e87630ece137c27480230ee1009e004880f0ee601b4481401f80160004492401b8016001c000800900360ec401380f50c762d2c0cc8cfd003d009e0058001000e006c1d8839700121da4496893111f20096192803b0781007e21b89028037203c40087310456202a008c1c50ed20c8448d4007800e0e9c005801b091224dc00383a7003615e42bb84f900220004005801f04f609fc2538587004a0c5416d81f700d61dac49288e701320522012c4d31625007e003801b0022085c0058001072e007c09f81f70066009402688e0803f000413a401b8022002c00083b1009e00243b5805311f5003e149858509aa03a4047802f18860ff404140018036000400780070016247414983b1072e007c1e08315058a24fa00fc3a50c762d2c59b802d127d006e000800f072e001c1d2800b0e62203c3ff861f05260b142608315064e0eb41e0880b05ce0632000c487001e001c0058009000223ec40183b1072e1dac1cd891d078218ec5a589370c5a1612000c487000e003c1cb83a505d2002c0e08639166a200c627801b0aee08d41c38579003e31540138293166616ac1cd8000804f241c0da88e2803f003c003800b00121d8c3b3826b0071006e0058007072e085c0e08639165e24f45de8940801f0e5c00383a50016003c00f84c10666200c1d883bf0c760b0c49f40118016200a007cc310c762cdc5a58639166a00441cb800705d2002c004801f004e313c014800f127e09cc5cd8cf70ada15ac04780e908c6137c1ac82970082012432d80090062006c47b404981b22402020c3ad00120f544ab828311fd00a6618863b166e2d2c157800909720c7c196893f04e600dc5cd8463011e0c2c11188fa804f1fec04e880e803f121c0e74011800e085c1cb83a5001600442608beb05fa007c1e083210ed5007e31d807d127d00460038217072e002c618863b127e2cdc139856b09be008a007cc310c762cdc31c8b2f07620e5c00782730ada15ac1f680871281003e4ac8bbd12b5002e00f83b117fe007c00580fd0f69002e00f826f072e0024003800b001e009c2438011090a00a4017cc4316660cd42894027805e007c007800700160ec40048041148601245fd8027148901263ee87930c3e0bd42604041805e002c0038293003e0e5c00783b1001214d40208261078218ec5a581cb042a023c074808301a6310a020c027008100be00f800f076200240178a430f8e30045fd89d10b822cd41a38257132e07d4117402f803e09bc003800b076214d401c8091005d00e61cb8235070e00a4599402f803e0ec429a87cc80030abc5898ae3160a0c0c1478123154a184c02d80011519003e003800b003e0ec410b8397001e250c06484df0a3a00bc63883010aa219c433c8b35165e169430585810a9e0f0418a82c500ba05b45f580630f3900be003800b001e250c27a8503003e085c1d8802f014e01fc3e585d117f500be005800f019214740038217003e00bc60085c1166a2cbc1a3858103ee2702017c00b001e032428e801f072e001c10b87e50b020cdc3408b2f062a2d2c20582150a9e0a54140402d81520b0a007c01f000e085c00583b1001e00b40138bfa805b007c003800b042e003c1d8802700821f1a013c315058a02ba007c3b100c21f2a005c009001e002c3d68c010b9619ec0138a05138a2d3c5014027801e007c1d887ad0a6a2fec50084870bad002e007801f000e085c5028c710016300418085bd0b82137c2318b35165e0d1c01785670ac610f428e8581140e05044fc857f12f1002e00f8007001e085c502839700121e34013800b0f6605b45f5879b0982313c06c85ce801700b422285650ace147426f800b0b0100b63c6802d0ea1009e003801f001e085c50283b10f5e0f6c020400f803e0ec40048153004e003c3e483b102a60e5c1df863b166e2d3c3c8401b8afe12a2007c027003e001c004801b03fa009c2b4801f072e001c01184df0aa2) (ReplayFast.packedGroup 5 0x206a006c0150722215a005c3ad064a003c43680551069000e001800b0021000e007800309da0074003800d10aa209c0098393002e0744000400d820600340104013801e20d404d88548017003c00184ed003a001c2e680ff0c7218ec5978b4b0016001400a88550026005e11581548027001c007801d0b9a000c27680ff0c722cbc31d8b4b0016001400a886d10aa1b04004863d0b4616dc19280990742035c07480bb016e004c442850118ea30a2009cb4b003610ac21480248017003c00b800b178600362c688168017003c21b8854800f002c002800d000e0d1c59a8110800f001c005800d001e1f7c67787a3040e30c44fa8638800f002c00284ff000a084c00680090762008c19e8101002633bc06d8bc309421a0c57985d50c1604140868109182203ec05980270052001c1cb80c5063e0494110869305d61ec2014c009004e08940e04027854a13ac3ce401380460cf40068213001e1ab400987e5072a01d2009c009001e0a9427587a90f7e004c08785228047003400283b100462f0c05586828047001400786ad0faa008c01384910011008e00780050d5a008c013c03d0fc9008e00787bf001a0e4400281c7021e1ea4084810517ea02fc0608c310c7a168c31d8b4b0c721ab40048ce7171614742118045005a14c4322400b8052265c008801d004600a400582e9072e0c9401083b107820cdc0d381330c7218ec05c80b509322cd4264835f06fe0b8c5a5826b0b0a0bb407240238052003c005801d137a00ac4d280271382003c01089bd064a0e541d883c104da18ec5a5803708c60e945cd80230585009e013800a8057008419283b100a900a61cb84d9003b1df400e87c7072e022a00ec00f0f99002e005801d005226042c68020805300841d8800f131e026c4de401d80060d1c59a8639056600745988c3114450076159800f09fe28a2005c3b1003a002c0108783043e1dea005c3b1003a00ac1ca80030f86003c00580290f72012c34a8bc315e61a045fa810d074500a600187c3003a0ec40158cef01b61e4c3d1826d00520842015c00f0f7e1e6410f87de803b000c3e183b1001e00743c4868d0f061dec0328c3b0726069c19b81330c72149c2948499166a1324086810906be17dc17080c30b5e0a9c0bf846b051a027c07b401d803a00ac0168071042e00c4045879301ba1f3a018c217001e1e6406e87d4805b003c3f187db01b61eea015c00f0fca1f7406d87bc803b0e5c00187c3001e0c3400e8bf4804b08145a580ed07d6011428f85f880470e2c2ed400380060002007c00103e6003a008c08d0001003e007802f04f5003e0138001006200cc00184c10efa)) (q (ReplayFast.packedGroup 4 0x4c0fe802b0006003405e8011030e00540d481dd043217c2008c02b03f607f4001800d017a004c04c80d50b6616d459a8b4b194a00440f081a9002900466118018800f00440034005800a009a008c0bd002100ae00881f70013002400540298006002a000c0010591009e00089dc804b00044a940238002224a010c00111b1007600088da8037000443d40198002255200bc0011191005600089388027000450b401180022652007c001139d003600082c6801700043e2400980020062003c00110b500160008590800701dc000c00303e60002001c02f000e21740088009075a0014001801d064a001c0058397002a0f0401088250c76155c5a58b3708c6161416984d480170004192800f05ba040c4118397006a0732004c3ad000a000c00e8325000e003c0058835001204042758887072e155c1e084630c7618f45a58b370c362e6c59e808f09be054462583590fee045c424400b801e001c1d68005000600741928397078218ec5a58b370b0a1354074808f0016221c59e84e50849002e0078007000600141cb801d064a000416e888504ae07e433140058022000c00e8007001600240028013001a028c00a4013801e218a005c01d000e002c00980a3002a008441280d11035004e003801d0006002c000800d96a2137c006802107ea) (q (ReplayFast.packedGroup 2 0x304400e4007812e23b46468c44800b00a400740038006121c00281fb0006121c012826903fa00840a5802b012e23b42f685a50bce2cd42a7837318d2006a001c1fd03f6004c001802b001a026405681f70196001c5488007019602b40148b9f0cfa2a4c0c48a6a801b007c0114003800607f400b400383f6) (ReplayFast.packedGroup 1 0x4800b00060014015800104da001c007400183fa000c00881fb00460014000802b017a06a40068c46802300140a5800f83f60052006cb3503c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18780 : (runProg 6 (evenMask 217) (s18780,get4 s18780 0) p18780).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h24 h31 h39 h44 h64 h72 h76 h80 h88 h96 h103 h108 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u76 Z809 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z822 76) 80) 96)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u95 := (R u96 (R u88 (R u80 Z1640 80) 88) 96)
  have u94 := (R u96 (R u88 (R u80 Z1646 80) 88) 96)
  have u92 := (R u96 (R u88 (R u80 Z1649 80) 88) 96)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R (R (R (R Z6649 u44 44) u64 64) u108 108) u128 128)
  have u77 := (R (R (R (R Z6650 u44 44) u64 64) u108 108) u128 128)
  have u61 := (R (R (R (R Z6651 u44 44) u64 64) u108 108) u128 128)
  have u125 := (R (R (R (R Z6652 u44 44) u64 64) u108 108) u128 128)
  have u28 := (R (R (R (R (R Z7717 u44 44) u64 64) u92 92) u108 108) u128 128)
  have good : Claims4 f s18780 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5213 u79 79),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1254,(R (R Z5764 u39 39) u103 103),Z1254,Z1254⟩,(R u113 Z2555 113),Z3589⟩,⟨⟨(R Z190 u72 72),(R Z5308 u79 79),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6817 u64 64) u128 128),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2770,Z3882⟩,⟨⟨(R u76 Z501 76),Z5440,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1963,(R (R Z7747 u64 64) u128 128),Z1963,Z1963⟩,Z2985,Z4448⟩,⟨⟨Z988,(R (R Z5551 u39 39) u103 103),Z988,Z988⟩,(R u109 Z2313 109),(R (R (R Z3234 u31 31) u61 61) u64 64),(R Z4820 u72 72)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5231 u79 79),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u28 Z1323 28),(R Z5802 u112 112),(R u28 Z1323 28),(R u28 Z1323 28)⟩,(R u113 Z2615 113),Z3670⟩,⟨⟨(R u14 Z267 14),Z5334,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1799,(R (R Z7009 u44 44) u108 108),Z1799,Z1799⟩,Z2796,(R (R Z4032 u72 72) u112 112)⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z5468 u112 112),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z2048,(R (R (R (R Z7829 u44 44) u64 64) u108 108) u128 128),Z2048,Z2048⟩,Z3005,(R (R Z4644 u39 39) u103 103)⟩,⟨⟨Z1031,Z5568,Z1031,Z1031⟩,(R u45 (R u14 Z2338 14) 45),Z3333,(R Z4842 u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5270 u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1375,(R (R (R Z5831 u39 39) u103 103) u112 112),Z1375,Z1375⟩,Z2669,Z3763⟩,⟨⟨Z317,Z5378,Z317,Z317⟩,⟨(R Z1844 u44 44),(R (R Z7138 u44 44) u108 108),(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R Z2863 u24 24),(R Z4249 u79 79)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5487 u39 39) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R Z2157 u44 44),Z3038,(R (R Z4780 u72 72) u79 79)⟩,⟨⟨(R Z1116 u24 24),Z5586,(R Z1116 u24 24),(R Z1116 u24 24)⟩,(R (R Z2459 u16 16) u64 64),Z3451,(R (R (R Z4876 u39 39) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5290 u39 39) u79 79) u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1477 29),(R Z5865 u112 112),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R Z2731 u125 125),Z3830⟩,⟨⟨(R u65 Z440 65),Z5419,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u45 Z1880 45),(R (R Z7547 u44 44) u108 108),(R u45 Z1880 45),(R u45 Z1880 45)⟩,Z2949,(R Z4352 u112 112)⟩,⟨⟨Z933,(R Z5516 u112 112),Z933,Z933⟩,(R Z2210 u44 44),(R (R Z3100 u92 92) u128 128),(R Z4799 u72 72)⟩,⟨⟨(R (R Z1172 u24 24) u31 31),Z5648,(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,(R u113 Z2518 113),Z3521,(R Z4901 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5217 u79 79) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1286 93),Z5770,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u49 Z2576 49),Z3596⟩,⟨⟨(R u65 Z221 65),Z5315,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1729,(R (R Z6862 u64 64) u128 128),Z1729,Z1729⟩,Z2775,(R Z3989 u72 72)⟩,⟨⟨Z525,Z5445,Z525,Z525⟩,⟨Z1971,(R (R Z7775 u64 64) u128 128),Z1971,Z1971⟩,Z2989,(R (R Z4592 u39 39) u103 103)⟩,⟨⟨(R u28 Z997 28),Z5555,(R u28 Z997 28),(R u28 Z997 28)⟩,(R u109 Z2319 109),(R (R (R Z3260 u95 95) u125 125) u128 128),(R Z4825 u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5237 u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1342,Z5813,Z1342,Z1342⟩,Z2633,Z3708⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z5338,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R Z1814 u103 103),(R (R Z7046 u44 44) u108 108),(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2822,(R Z4041 u72 72)⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z5475,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,(R (R (R Z2078 u72 72) u103 103) u112 112),Z3016,(R Z4696 u112 112)⟩,⟨⟨(R u29 Z1044 29),Z5573,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u109 Z2363 109),Z3352,(R Z4848 u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5276 u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1407 u92 92) u95 95),(R Z5843 u112 112),(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,Z2676,Z3771⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R (R Z5392 u39 39) u103 103) u112 112),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1851,(R (R (R (R Z7157 u44 44) u64 64) u108 108) u128 128),Z1851,Z1851⟩,Z2867,Z4280⟩,⟨⟨Z883,Z5495,Z883,Z883⟩,Z2171,Z3044,(R Z4784 u72 72)⟩,⟨⟨(R u88 Z1122 88),(R Z5620 u112 112),(R u88 Z1122 88),(R u88 Z1122 88)⟩,(R u49 Z2494 49),Z3456,(R (R (R Z4880 u39 39) u72 72) u103 103)⟩⟩,⟨⟨⟨Z139,(R Z5294 u79 79),Z139,Z139⟩,⟨(R u29 Z1505 29),Z5871,(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2745,Z3854⟩,⟨⟨Z459,Z5424,Z459,Z459⟩,⟨Z1924,(R (R Z7590 u44 44) u108 108),Z1924,Z1924⟩,Z2959,Z4368⟩,⟨⟨Z953,Z5525,Z953,Z953⟩,(R Z2236 u108 108),Z3158,(R Z4804 u72 72)⟩,⟨⟨(R u88 Z1178 88),(R (R (R Z5682 u39 39) u103 103) u112 112),(R u88 Z1178 88),(R u88 Z1178 88)⟩,(R u49 Z2525 49),Z3528,(R Z5194 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5221 u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1304,Z5788,Z1304,Z1304⟩,(R u49 Z2591 49),Z3639⟩,⟨⟨(R u14 Z249 14),Z5321,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1737,Z6887,Z1737,Z1737⟩,Z2780,(R Z4001 u72 72)⟩,⟨⟨(R Z536 u12 12),(R Z5449 u112 112),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1975,(R (R Z7800 u44 44) u108 108),Z1975,Z1975⟩,Z2993,Z4608⟩,⟨⟨(R u28 Z1004 28),(R (R Z5559 u39 39) u103 103),(R u28 Z1004 28),(R u28 Z1004 28)⟩,(R u45 Z2330 45),Z3319,(R (R (R Z4830 u39 39) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5244 u79 79),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1355 u92 92) u94 94),(R (R Z5821 u39 39) u103 103),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,Z2647,Z3719⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z5348,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1819,Z7089,Z1819,Z1819⟩,(R Z2836 u103 103),(R Z4192 u79 79)⟩,⟨⟨(R (R (R Z745 u13 13) u16 16) u31 31),Z5479,(R (R (R Z745 u13 13) u16 16) u31 31),(R (R (R Z745 u13 13) u16 16) u31 31)⟩,(R u45 Z2084 45),Z3029,(R (R Z4769 u72 72) u79 79)⟩,⟨⟨(R u93 Z1077 93),(R Z5577 u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u45 Z2386 45),Z3385,(R Z4866 u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5280 u79 79) u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u28 Z1415 28),(R Z5854 u112 112),(R u28 Z1415 28),(R u28 Z1415 28)⟩,(R u49 Z2682 49),Z3794⟩,⟨⟨Z360,(R Z5403 u112 112),Z360,Z360⟩,⟨Z1860,(R (R (R (R Z7277 u44 44) u64 64) u108 108) u128 128),Z1860,Z1860⟩,(R u88 Z2879 88),Z4321⟩,⟨⟨Z920,(R Z5500 u112 112),Z920,Z920⟩,(R Z2183 u108 108),Z3049,(R Z4789 u72 72)⟩,⟨⟨(R u88 Z1134 88),(R (R Z5628 u39 39) u103 103),(R u88 Z1134 88),(R u88 Z1134 88)⟩,(R u113 Z2507 113),Z3463,(R Z4886 u72 72)⟩⟩,⟨⟨⟨Z153,(R Z5299 u79 79),Z153,Z153⟩,⟨(R u29 Z1509 29),(R (R Z6730 u64 64) u128 128),(R u29 Z1509 29),(R u29 Z1509 29)⟩,Z2750,Z3873⟩,⟨⟨(R u14 Z477 14),Z5428,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1940,(R (R Z7611 u64 64) u128 128),Z1940,Z1940⟩,Z2970,Z4397⟩,⟨⟨Z970,Z5529,Z970,Z970⟩,(R Z2240 u108 108),Z3201,(R Z4810 u72 72)⟩,⟨⟨(R Z1200 u95 95),(R Z5698 u112 112),(R Z1200 u95 95),(R Z1200 u95 95)⟩,(R u49 Z2531 49),Z3538,(R Z5204 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5227 u39 39) u79 79) u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u28 Z1311 28),(R (R Z5792 u39 39) u103 103),(R u28 Z1311 28),(R u28 Z1311 28)⟩,(R u113 Z2605 113),Z3645⟩,⟨⟨(R u14 Z262 14),Z5326,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1761,Z6954,Z1761,Z1761⟩,Z2789,(R (R (R Z4017 u39 39) u72 72) u103 103)⟩,⟨⟨(R u76 Z547 76),Z5453,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z2044,(R (R Z7814 u64 64) u128 128),Z2044,Z2044⟩,Z2997,(R (R (R Z4631 u39 39) u103 103) u112 112)⟩,⟨⟨(R u88 Z1022 88),(R (R Z5563 u39 39) u103 103),(R u88 Z1022 88),(R u88 Z1022 88)⟩,(R u45 Z2334 45),Z3325,(R Z4837 u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5253 u79 79) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1360,(R (R Z5827 u39 39) u103 103),Z1360,Z1360⟩,Z2662,Z3758⟩,⟨⟨Z305,Z5360,Z305,Z305⟩,⟨Z1825,Z7102,Z1825,Z1825⟩,Z2840,(R Z4228 u79 79)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5483 u39 39) u103 103) u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u109 Z2121 109),Z3033,(R (R Z4774 u72 72) u79 79)⟩,⟨⟨Z1091,Z5581,Z1091,Z1091⟩,(R u109 Z2420 109),Z3399,(R Z4872 u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5286 u39 39) u79 79) u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u28 (R Z1436 u12 12) 28) u32 32),Z5859,(R (R u28 (R Z1436 u12 12) 28) u32 32),(R (R u28 (R Z1436 u12 12) 28) u32 32)⟩,(R u113 Z2708 113),Z3823⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z5410 u112 112),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R Z1868 u108 108),(R (R Z7494 u44 44) u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u113 Z2921 113),Z4344⟩,⟨⟨Z928,Z5506,Z928,Z928⟩,Z2187,(R u28 Z3061 28),(R Z4795 u72 72)⟩,⟨⟨Z1148,(R Z5643 u112 112),Z1148,Z1148⟩,(R u113 Z2512 113),Z3489,(R (R Z4896 u72 72) u112 112)⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R Z5304 u79 79) u112 112),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6740,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2762,Z3878⟩,⟨⟨(R u76 Z489 76),Z5434,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1948,(R (R Z7616 u44 44) u108 108),Z1948,Z1948⟩,Z2978,Z4408⟩,⟨⟨Z983,(R (R Z5543 u39 39) u103 103),Z983,Z983⟩,(R u45 Z2302 45),(R (R (R Z3208 u94 94) u125 125) u128 128),(R Z4816 u72 72)⟩,⟨⟨(R u96 (R u88 Z1238 88) 96),(R (R Z5753 u39 39) u103 103),(R u96 (R u88 Z1238 88) 96),(R u96 (R u88 Z1238 88) 96)⟩,(R u113 Z2551 113),Z3566,(R Z5208 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z5214 u39 39) u79 79) u103 103),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u29 Z1255 29),(R (R Z5765 u39 39) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u113 Z2556 113),Z3591⟩,⟨⟨(R u1 Z195 1),(R Z5309 u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6841 u44 44) u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2771,Z3885⟩,⟨⟨(R Z510 u78 78),Z5441,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1966,(R (R Z7748 u44 44) u108 108),Z1966,Z1966⟩,Z2986,(R Z4452 u112 112)⟩,⟨⟨Z989,Z5552,Z989,Z989⟩,(R u109 Z2314 109),(R (R (R Z3235 u31 31) u61 61) u64 64),(R Z4822 u72 72)⟩⟩,⟨⟨⟨Z35,(R Z5232 u79 79),Z35,Z35⟩,⟨Z1327,Z5803,Z1327,Z1327⟩,(R u113 Z2616 113),Z3672⟩,⟨⟨Z270,(R Z5335 u112 112),Z270,Z270⟩,⟨Z1811,(R (R Z7015 u64 64) u128 128),Z1811,Z1811⟩,Z2802,(R Z4036 u72 72)⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z5471,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z2049,(R (R (R (R Z7831 u44 44) u64 64) u108 108) u128 128),Z2049,Z2049⟩,Z3006,Z4652⟩,⟨⟨(R u88 Z1034 88),Z5569,(R u88 Z1034 88),(R u88 Z1034 88)⟩,(R u45 (R u14 Z2339 14) 45),Z3335,(R Z4845 u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5271 u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1386 u31 31),(R (R Z5832 u39 39) u103 103),(R Z1386 u31 31),(R Z1386 u31 31)⟩,Z2671,Z3764⟩,⟨⟨(R Z323 u39 39),(R Z5385 u112 112),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1845,(R (R Z7145 u44 44) u108 108),Z1845,Z1845⟩,(R (R Z2864 u24 24) u64 64),(R Z4252 u79 79)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5489 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R Z2158 u44 44),Z3041,(R (R Z4781 u72 72) u79 79)⟩,⟨⟨(R Z1118 u24 24),(R Z5593 u112 112),(R Z1118 u24 24),(R Z1118 u24 24)⟩,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3452,(R (R (R Z4877 u39 39) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5291 u39 39) u79 79) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),(R Z5866 u112 112),(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61)⟩,Z2734,Z3831⟩,⟨⟨(R u65 Z446 65),Z5421,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1894 u39 39),(R (R (R (R Z7551 u44 44) u64 64) u108 108) u128 128),(R Z1894 u39 39),(R Z1894 u39 39)⟩,Z2952,Z4356⟩,⟨⟨Z934,Z5522,Z934,Z934⟩,(R Z2212 u44 44),(R (R (R Z3101 u92 92) u108 108) u128 128),(R Z4800 u72 72)⟩,⟨⟨(R (R Z1173 u24 24) u31 31),Z5652,(R (R Z1173 u24 24) u31 31),(R (R Z1173 u24 24) u31 31)⟩,(R u113 Z2520 113),Z3524,(R Z4902 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5218 u79 79),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1287 93),Z5777,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u49 Z2579 49),Z3613⟩,⟨⟨(R u65 Z226 65),Z5317,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1730,(R (R Z6863 u44 44) u108 108),Z1730,Z1730⟩,Z2777,(R Z3992 u72 72)⟩,⟨⟨Z529,(R (R Z5446 u39 39) u103 103),Z529,Z529⟩,⟨Z1972,(R (R Z7776 u44 44) u108 108),Z1972,Z1972⟩,Z2990,Z4596⟩,⟨⟨(R u28 Z998 28),Z5556,(R u28 Z998 28),(R u28 Z998 28)⟩,(R u109 Z2322 109),(R (R (R Z3261 u95 95) u125 125) u128 128),(R Z4826 u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5239 u39 39) u79 79) u103 103),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1343,(R (R (R Z5818 u39 39) u103 103) u112 112),Z1343,Z1343⟩,Z2639,Z3710⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z5339,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1815,Z7055,Z1815,Z1815⟩,Z2828,(R Z4044 u72 72)⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R Z5476 u112 112),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,(R (R (R Z2080 u72 72) u103 103) u112 112),Z3018,(R Z4700 u112 112)⟩,⟨⟨(R u29 Z1057 29),Z5574,(R u29 Z1057 29),(R u29 Z1057 29)⟩,Z2382,Z3359,(R Z4859 u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5277 u39 39) u79 79) u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1408 u92 92) u95 95),(R Z5846 u112 112),(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,Z2677,Z3773⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R (R Z5393 u39 39) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1854,(R (R Z7162 u64 64) u128 128),Z1854,Z1854⟩,(R u88 Z2870 88),(R (R Z4284 u39 39) u103 103)⟩,⟨⟨Z894,Z5496,Z894,Z894⟩,Z2179,Z3045,(R Z4785 u72 72)⟩,⟨⟨(R u88 Z1124 88),Z5621,(R u88 Z1124 88),(R u88 Z1124 88)⟩,(R u49 Z2496 49),Z3458,(R (R (R Z4881 u39 39) u72 72) u103 103)⟩⟩,⟨⟨⟨Z141,(R Z5296 u79 79),Z141,Z141⟩,⟨(R u29 (R u14 Z1506 14) 29),Z6713,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,Z2746,Z3861⟩,⟨⟨(R u14 Z465 14),Z5425,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1931,(R (R Z7598 u44 44) u108 108),Z1931,Z1931⟩,Z2962,Z4373⟩,⟨⟨Z954,Z5526,Z954,Z954⟩,(R Z2237 u108 108),(R (R Z3181 u61 61) u64 64),(R (R (R Z4805 u39 39) u72 72) u103 103)⟩,⟨⟨(R u88 Z1180 88),(R (R Z5683 u39 39) u103 103),(R u88 Z1180 88),(R u88 Z1180 88)⟩,(R u49 Z2526 49),Z3531,(R (R (R Z5200 u39 39) u79 79) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5223 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1307,(R (R Z5789 u39 39) u103 103),Z1307,Z1307⟩,(R u113 Z2602 113),Z3641⟩,⟨⟨(R u14 Z255 14),(R Z5322 u112 112),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1749,Z6888,Z1749,Z1749⟩,Z2782,(R Z4009 u72 72)⟩,⟨⟨(R u76 Z541 76),Z5450,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1976,(R (R (R (R Z7802 u44 44) u64 64) u108 108) u128 128),Z1976,Z1976⟩,Z2994,Z4612⟩,⟨⟨(R u28 Z1009 28),(R (R Z5560 u39 39) u103 103),(R u28 Z1009 28),(R u28 Z1009 28)⟩,(R u45 Z2331 45),Z3320,(R Z4834 u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5245 u79 79),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1356 u92 92) u94 94),(R (R (R Z5823 u39 39) u103 103) u112 112),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,Z2652,Z3733⟩,⟨⟨Z300,(R (R Z5355 u39 39) u103 103),Z300,Z300⟩,⟨Z1821,Z7099,Z1821,Z1821⟩,(R Z2837 u103 103),(R Z4196 u79 79)⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z5480,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,(R u109 Z2110 109),Z3030,(R (R Z4770 u72 72) u79 79)⟩,⟨⟨(R u93 Z1082 93),(R Z5578 u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u45 Z2394 45),Z3392,(R Z4867 u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5281 u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u28 Z1417 28),(R Z5856 u112 112),(R u28 Z1417 28),(R u28 Z1417 28)⟩,(R u49 Z2687 49),Z3800⟩,⟨⟨Z366,Z5404,Z366,Z366⟩,⟨Z1863,(R (R Z7363 u44 44) u108 108),Z1863,Z1863⟩,(R u88 Z2882 88),Z4332⟩,⟨⟨Z923,(R Z5501 u112 112),Z923,Z923⟩,(R Z2184 u108 108),Z3051,(R Z4790 u72 72)⟩,⟨⟨(R u88 Z1137 88),(R (R Z5629 u39 39) u103 103),(R u88 Z1137 88),(R u88 Z1137 88)⟩,(R u113 Z2508 113),Z3464,(R Z4887 u72 72)⟩⟩,⟨⟨⟨Z160,(R Z5301 u79 79),Z160,Z160⟩,⟨(R u29 (R u14 Z1510 14) 29),Z6734,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,Z2752,Z3874⟩,⟨⟨(R u14 Z478 14),Z5429,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1943,(R (R Z7612 u44 44) u108 108),Z1943,Z1943⟩,Z2973,(R Z4401 u112 112)⟩,⟨⟨Z979,Z5530,Z979,Z979⟩,(R u45 Z2297 45),(R (R Z3205 u125 125) u128 128),(R Z4811 u72 72)⟩,⟨⟨(R u96 (R u88 Z1229 88) 96),(R Z5700 u112 112),(R u96 (R u88 Z1229 88) 96),(R u96 (R u88 Z1229 88) 96)⟩,(R u49 Z2532 49),Z3540,(R Z5205 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5228 u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1315,(R (R Z5794 u39 39) u103 103),Z1315,Z1315⟩,(R u113 Z2612 113),Z3656⟩,⟨⟨Z263,Z5328,Z263,Z263⟩,⟨Z1762,(R (R Z6958 u64 64) u128 128),Z1762,Z1762⟩,Z2791,(R (R (R Z4020 u39 39) u72 72) u103 103)⟩,⟨⟨(R u76 Z548 76),Z5464,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z2045,(R (R Z7816 u64 64) u128 128),Z2045,Z2045⟩,Z2998,(R (R (R Z4632 u39 39) u103 103) u112 112)⟩,⟨⟨Z1025,(R (R Z5564 u39 39) u103 103),Z1025,Z1025⟩,(R u45 Z2335 45),Z3327,(R Z4839 u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5254 u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u28 Z1368 28),(R (R (R Z5828 u39 39) u103 103) u112 112),(R u28 Z1368 28),(R u28 Z1368 28)⟩,Z2663,Z3759⟩,⟨⟨Z306,Z5361,Z306,Z306⟩,⟨Z1828,Z7105,Z1828,Z1828⟩,Z2841,(R Z4232 u79 79)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5484 u39 39) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u109 Z2122 109),Z3034,(R (R Z4775 u72 72) u79 79)⟩,⟨⟨Z1095,Z5582,Z1095,Z1095⟩,(R (R Z2456 u44 44) u64 64),Z3412,(R Z4873 u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R (R Z5287 u39 39) u79 79) u103 103) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u28 (R Z1437 u12 12) 28),Z5862,(R u28 (R Z1437 u12 12) 28),(R u28 (R Z1437 u12 12) 28)⟩,(R u113 Z2714 113),Z3826⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z5411 u112 112),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R Z1869 u108 108),(R (R Z7500 u64 64) u128 128),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u113 Z2928 113),(R Z4349 u112 112)⟩,⟨⟨Z930,Z5508,Z930,Z930⟩,(R Z2188 u108 108),(R u28 Z3067 28),(R Z4796 u72 72)⟩,⟨⟨Z1164,(R Z5644 u112 112),Z1164,Z1164⟩,(R u113 Z2513 113),Z3495,(R Z4898 u72 72)⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R Z5305 u79 79) u112 112),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6742,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2763,Z3879⟩,⟨⟨Z495,(R (R Z5435 u39 39) u103 103),Z495,Z495⟩,⟨Z1950,(R (R (R (R Z7617 u44 44) u64 64) u108 108) u128 128),Z1950,Z1950⟩,Z2979,Z4416⟩,⟨⟨Z984,Z5545,Z984,Z984⟩,(R u45 Z2303 45),(R (R Z3209 u94 94) u125 125),(R Z4817 u72 72)⟩,⟨⟨(R u96 (R u88 Z1242 88) 96),Z5757,(R u96 (R u88 Z1242 88) 96),(R u96 (R u88 Z1242 88) 96)⟩,(R u113 Z2552 113),Z3575,(R Z5209 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z5215 u79 79),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1278,(R (R Z5766 u39 39) u103 103),Z1278,Z1278⟩,(R u113 Z2557 113),Z3594⟩,⟨⟨(R u1 Z206 1),(R Z5311 u79 79),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1712,(R (R Z6849 u44 44) u108 108),Z1712,Z1712⟩,Z2772,(R (R Z3984 u72 72) u79 79)⟩,⟨⟨Z512,Z5442,Z512,Z512⟩,⟨Z1967,(R (R (R (R Z7753 u44 44) u64 64) u108 108) u128 128),Z1967,Z1967⟩,Z2987,Z4556⟩,⟨⟨(R u28 Z991 28),Z5553,(R u28 Z991 28),(R u28 Z991 28)⟩,(R u109 Z2315 109),Z3254,(R Z4823 u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5233 u79 79),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1332,(R Z5807 u112 112),Z1332,Z1332⟩,(R u113 Z2617 113),Z3674⟩,⟨⟨Z283,Z5336,Z283,Z283⟩,⟨(R Z1812 u103 103),(R (R (R (R Z7021 u44 44) u64 64) u108 108) u128 128),(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2815,(R Z4037 u72 72)⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R (R Z5473 u39 39) u103 103),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z2050,(R (R Z7847 u64 64) u128 128),Z2050,Z2050⟩,Z3009,(R Z4656 u112 112)⟩,⟨⟨(R Z1039 u92 92),Z5571,(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R u109 Z2360 109),Z3337,(R Z4846 u72 72)⟩⟩,⟨⟨⟨Z88,(R Z5274 u79 79),Z88,Z88⟩,⟨Z1401,(R (R Z5833 u39 39) u103 103),Z1401,Z1401⟩,Z2672,Z3767⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z5386,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1847,Z7146,Z1847,Z1847⟩,(R (R Z2865 u24 24) u64 64),Z4256⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5490,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R Z2159 u44 44),Z3042,(R (R Z4782 u72 72) u79 79)⟩,⟨⟨(R Z1119 u24 24),(R (R Z5609 u39 39) u103 103),(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3454,(R (R (R (R Z4878 u39 39) u72 72) u103 103) u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5292 u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1493 93),(R Z5867 u112 112),(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2736,Z3832⟩,⟨⟨(R u65 Z452 65),Z5422,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u109 Z1905 109),(R (R Z7556 u64 64) u128 128),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2953,Z4357⟩,⟨⟨Z936,Z5523,Z936,Z936⟩,Z2232,(R (R (R Z3103 u92 92) u108 108) u128 128),(R Z4801 u72 72)⟩,⟨⟨(R u88 Z1175 88),Z5670,(R u88 Z1175 88),(R u88 Z1175 88)⟩,(R u113 Z2521 113),Z3525,(R Z4903 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5219 u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1292 93),(R Z5781 u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u49 Z2586 49),Z3620⟩,⟨⟨(R Z244 u77 77),(R (R Z5319 u39 39) u103 103),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1731,(R (R (R (R Z6868 u44 44) u64 64) u108 108) u128 128),Z1731,Z1731⟩,Z2778,(R Z3993 u72 72)⟩,⟨⟨Z530,Z5447,Z530,Z530⟩,⟨Z1973,(R (R (R (R Z7781 u44 44) u64 64) u108 108) u128 128),Z1973,Z1973⟩,Z2991,(R Z4602 u112 112)⟩,⟨⟨Z999,Z5557,Z999,Z999⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z3263 u95 95) u125 125),(R Z4828 u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5242 u79 79) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1353,(R (R Z5819 u39 39) u103 103),Z1353,Z1353⟩,Z2645,Z3715⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R (R Z5344 u39 39) u103 103),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R Z1817 u103 103),Z7082,(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2831,(R Z4045 u72 72)⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z5477,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,(R (R (R Z2081 u72 72) u103 103) u112 112),Z3026,Z4732⟩,⟨⟨Z1065,Z5575,Z1065,Z1065⟩,(R u45 Z2383 45),Z3372,(R (R (R Z4860 u39 39) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5278 u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1409 u92 92) u95 95),Z5848,(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,Z2679,Z3774⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R (R Z5395 u39 39) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1856,(R (R Z7214 u64 64) u128 128),Z1856,Z1856⟩,(R u88 Z2873 88),Z4313⟩,⟨⟨Z906,Z5498,Z906,Z906⟩,Z2180,Z3046,(R Z4786 u72 72)⟩,⟨⟨(R u88 Z1125 88),(R (R Z5625 u39 39) u103 103),(R u88 Z1125 88),(R u88 Z1125 88)⟩,(R u49 Z2505 49),Z3460,(R (R (R Z4882 u39 39) u72 72) u103 103)⟩⟩,⟨⟨⟨Z147,(R Z5297 u79 79),Z147,Z147⟩,⟨(R u29 Z1507 29),(R (R Z6724 u44 44) u108 108),(R u29 Z1507 29),(R u29 Z1507 29)⟩,Z2748,Z3866⟩,⟨⟨(R u14 Z466 14),(R Z5426 u112 112),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1936,(R (R Z7604 u64 64) u128 128),Z1936,Z1936⟩,Z2964,(R (R Z4392 u39 39) u103 103)⟩,⟨⟨Z960,(R Z5527 u112 112),Z960,Z960⟩,(R Z2238 u108 108),(R (R Z3182 u61 61) u64 64),(R Z4806 u72 72)⟩,⟨⟨(R u88 Z1181 88),(R Z5688 u112 112),(R u88 Z1181 88),(R u88 Z1181 88)⟩,(R u49 Z2527 49),Z3533,(R Z5202 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5225 u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u28 Z1309 28),(R (R Z5790 u39 39) u103 103),(R u28 Z1309 28),(R u28 Z1309 28)⟩,(R u113 Z2603 113),Z3642⟩,⟨⟨(R u14 Z258 14),Z5324,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1751,(R (R Z6894 u44 44) u108 108),Z1751,Z1751⟩,Z2783,(R Z4013 u72 72)⟩,⟨⟨(R u76 Z542 76),Z5451,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z2030,(R (R Z7807 u64 64) u128 128),Z2030,Z2030⟩,Z2995,(R (R Z4624 u39 39) u103 103)⟩,⟨⟨(R u88 Z1016 88),(R (R (R Z5561 u39 39) u103 103) u112 112),(R u88 Z1016 88),(R u88 Z1016 88)⟩,(R u45 Z2332 45),Z3321,(R Z4835 u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5246 u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1358 u94 94),(R (R Z5824 u39 39) u103 103),(R Z1358 u94 94),(R Z1358 u94 94)⟩,Z2659,Z3735⟩,⟨⟨Z302,(R Z5358 u112 112),Z302,Z302⟩,⟨Z1822,(R (R Z7100 u44 44) u108 108),Z1822,Z1822⟩,(R Z2838 u103 103),(R (R (R Z4223 u39 39) u79 79) u103 103)⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u31 31),(R (R Z5481 u39 39) u103 103),(R (R (R Z747 u13 13) u16 16) u31 31),(R (R (R Z747 u13 13) u16 16) u31 31)⟩,(R u109 Z2115 109),Z3031,(R (R Z4771 u72 72) u79 79)⟩,⟨⟨(R u93 Z1083 93),(R Z5579 u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u45 Z2395 45),Z3393,(R (R (R Z4868 u39 39) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5284 u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u28 Z1422 28),Z5857,(R u28 Z1422 28),(R u28 Z1422 28)⟩,(R u49 Z2688 49),Z3801⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z5408 u112 112),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R Z1865 u108 108),(R (R Z7376 u64 64) u128 128),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u88 Z2885 88),Z4336⟩,⟨⟨Z926,(R Z5502 u112 112),Z926,Z926⟩,(R Z2185 u108 108),Z3052,(R (R (R Z4791 u39 39) u72 72) u103 103)⟩,⟨⟨Z1140,Z5634,Z1140,Z1140⟩,(R u113 Z2509 113),Z3465,(R Z4888 u72 72)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z5302 u79 79),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6735,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2754,Z3875⟩,⟨⟨(R Z483 u12 12),Z5430,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1946,(R (R Z7613 u44 44) u108 108),Z1946,Z1946⟩,Z2975,(R Z4403 u112 112)⟩,⟨⟨Z980,Z5531,Z980,Z980⟩,(R u45 Z2298 45),(R (R (R Z3206 u94 94) u125 125) u128 128),(R Z4812 u72 72)⟩,⟨⟨(R u96 (R u88 Z1232 88) 96),(R Z5701 u112 112),(R u96 (R u88 Z1232 88) 96),(R u96 (R u88 Z1232 88) 96)⟩,(R u113 Z2549 113),Z3542,(R Z5206 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5229 u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u28 Z1321 28),(R Z5797 u112 112),(R u28 Z1321 28),(R u28 Z1321 28)⟩,(R u113 Z2613 113),Z3665⟩,⟨⟨(R u14 Z264 14),Z5331,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1763,(R (R Z6970 u64 64) u128 128),Z1763,Z1763⟩,Z2792,(R Z4024 u72 72)⟩,⟨⟨(R Z564 u79 79),(R (R Z5465 u39 39) u103 103),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z2046,(R (R (R (R Z7822 u44 44) u64 64) u108 108) u128 128),Z2046,Z2046⟩,Z2999,(R (R Z4636 u39 39) u103 103)⟩,⟨⟨(R u88 Z1027 88),(R (R Z5565 u39 39) u103 103),(R u88 Z1027 88),(R u88 Z1027 88)⟩,(R u45 (R u14 Z2336 14) 45),Z3328,(R Z4840 u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5268 u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u28 Z1370 28),(R (R (R Z5829 u39 39) u103 103) u112 112),(R u28 Z1370 28),(R u28 Z1370 28)⟩,Z2665,Z3761⟩,⟨⟨Z308,Z5373,Z308,Z308⟩,⟨Z1831,(R (R Z7106 u64 64) u128 128),Z1831,Z1831⟩,Z2843,(R (R Z4236 u79 79) u112 112)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5485 u39 39) u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2136,Z3035,(R (R (R (R Z4776 u39 39) u72 72) u79 79) u103 103)⟩,⟨⟨Z1105,Z5583,Z1105,Z1105⟩,(R (R Z2457 u16 16) u44 44),Z3417,(R Z4874 u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5288 u39 39) u79 79) u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u28 (R Z1439 u12 12) 28) u32 32),(R Z5863 u112 112),(R (R u28 (R Z1439 u12 12) 28) u32 32),(R (R u28 (R Z1439 u12 12) 28) u32 32)⟩,(R u113 Z2719 113),Z3827⟩,⟨⟨(R u1 Z408 1),Z5412,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1870 u108 108),(R (R Z7532 u44 44) u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R Z2942 u125 125),(R Z4350 u112 112)⟩,⟨⟨Z931,(R (R Z5513 u39 39) u103 103),Z931,Z931⟩,Z2189,Z3080,(R Z4797 u72 72)⟩,⟨⟨(R (R Z1169 u24 24) u31 31),(R Z5645 u112 112),(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,(R u113 Z2515 113),Z3496,(R Z4899 u72 72)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z5306 u79 79) u112 112),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6747 u64 64) u128 128),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2768,Z3880⟩,⟨⟨(R u76 Z499 76),(R Z5438 u112 112),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1956,(R (R Z7622 u64 64) u128 128),Z1956,Z1956⟩,Z2983,Z4420⟩,⟨⟨Z985,Z5548,Z985,Z985⟩,(R u45 Z2306 45),(R (R Z3232 u61 61) u64 64),(R (R (R Z4818 u39 39) u72 72) u103 103)⟩,⟨⟨(R u96 (R u88 Z1245 88) 96),(R (R Z5761 u39 39) u103 103),(R u96 (R u88 Z1245 88) 96),(R u96 (R u88 Z1245 88) 96)⟩,(R u113 Z2553 113),Z3581,(R Z5210 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5216 u79 79),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1281 93),(R (R Z5767 u39 39) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u113 Z2558 113),Z3595⟩,⟨⟨(R u1 Z207 1),(R Z5312 u79 79),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1723,(R (R Z6856 u44 44) u108 108),Z1723,Z1723⟩,Z2774,(R Z3988 u72 72)⟩,⟨⟨Z524,Z5444,Z524,Z524⟩,⟨Z1969,(R (R Z7762 u64 64) u128 128),Z1969,Z1969⟩,Z2988,(R (R Z4560 u39 39) u103 103)⟩,⟨⟨Z992,(R Z5554 u112 112),Z992,Z992⟩,(R u109 Z2318 109),(R (R (R Z3259 u95 95) u125 125) u128 128),(R Z4824 u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5234 u79 79),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1341,(R Z5810 u112 112),Z1341,Z1341⟩,Z2628,Z3675⟩,⟨⟨Z292,Z5337,Z292,Z292⟩,⟨(R Z1813 u103 103),(R (R Z7026 u64 64) u128 128),(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2818,(R Z4040 u72 72)⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z5474,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,Z2068,Z3011,(R Z4694 u112 112)⟩,⟨⟨Z1042,(R Z5572 u112 112),Z1042,Z1042⟩,(R u109 Z2361 109),Z3341,(R Z4847 u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5275 u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1406,(R (R Z5835 u39 39) u103 103),Z1406,Z1406⟩,Z2674,Z3769⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R (R Z5390 u39 39) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1850,(R (R Z7151 u64 64) u128 128),Z1850,Z1850⟩,(R (R Z2866 u24 24) u64 64),Z4260⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5494 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2170,Z3043,(R (R Z4783 u72 72) u79 79)⟩,⟨⟨(R Z1121 u24 24),Z5613,(R Z1121 u24 24),(R Z1121 u24 24)⟩,(R u49 Z2490 49),Z3455,(R (R (R Z4879 u39 39) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5293 u79 79) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R (R u93 (R Z1499 u77 77) 93) u94 94) u95 95) u125 125),(R Z5868 u112 112),(R (R (R (R u93 (R Z1499 u77 77) 93) u94 94) u95 95) u125 125),(R (R (R (R u93 (R Z1499 u77 77) 93) u94 94) u95 95) u125 125)⟩,Z2737,Z3843⟩,⟨⟨(R Z455 u77 77),(R (R Z5423 u39 39) u103 103),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u109 Z1906 109),(R (R Z7560 u64 64) u128 128),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2958,Z4364⟩,⟨⟨Z941,(R (R Z5524 u39 39) u103 103),Z941,Z941⟩,Z2235,(R (R (R Z3104 u92 92) u108 108) u128 128),(R Z4803 u72 72)⟩,⟨⟨(R u88 Z1177 88),(R Z5675 u112 112),(R u88 Z1177 88),(R u88 Z1177 88)⟩,Z2522,Z3527,(R Z5193 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5220 u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1293 93),Z5784,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u49 Z2587 49),Z3633⟩,⟨⟨Z247,Z5320,Z247,Z247⟩,⟨Z1735,(R (R Z6873 u64 64) u128 128),Z1735,Z1735⟩,Z2779,(R Z3996 u72 72)⟩,⟨⟨Z531,Z5448,Z531,Z531⟩,⟨Z1974,(R (R Z7797 u44 44) u108 108),Z1974,Z1974⟩,Z2992,(R Z4604 u112 112)⟩,⟨⟨(R u28 Z1003 28),Z5558,(R u28 Z1003 28),(R u28 Z1003 28)⟩,Z2329,Z3317,(R Z4829 u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5243 u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1354 u92 92) u94 94),(R (R Z5820 u39 39) u103 103),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,Z2646,Z3716⟩,⟨⟨(R Z298 u78 78),(R Z5347 u112 112),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1818,(R (R Z7088 u44 44) u108 108),Z1818,Z1818⟩,(R Z2834 u103 103),(R Z4048 u72 72)⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z5478,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,(R (R Z2082 u72 72) u112 112),Z3028,(R (R Z4768 u72 72) u79 79)⟩,⟨⟨(R u93 Z1076 93),Z5576,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u45 Z2385 45),Z3384,(R Z4864 u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5279 u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1411 u92 92) u95 95),(R Z5853 u112 112),(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,Z2680,Z3793⟩,⟨⟨Z354,(R Z5398 u112 112),Z354,Z354⟩,⟨Z1857,(R (R Z7258 u44 44) u108 108),Z1857,Z1857⟩,(R u88 Z2876 88),Z4316⟩,⟨⟨Z907,(R Z5499 u112 112),Z907,Z907⟩,Z2182,Z3047,(R Z4787 u72 72)⟩,⟨⟨(R u88 Z1133 88),(R (R (R Z5627 u39 39) u103 103) u112 112),(R u88 Z1133 88),(R u88 Z1133 88)⟩,(R u113 Z2506 113),Z3462,(R Z4885 u72 72)⟩⟩,⟨⟨⟨Z148,(R (R Z5298 u79 79) u112 112),Z148,Z148⟩,⟨(R u29 (R u14 Z1508 14) 29),Z6726,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,Z2749,Z3868⟩,⟨⟨(R u14 Z476 14),Z5427,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1937,(R (R Z7605 u44 44) u108 108),Z1937,Z1937⟩,Z2965,Z4396⟩,⟨⟨Z967,Z5528,Z967,Z967⟩,(R Z2239 u108 108),(R Z3183 u61 61),(R Z4809 u72 72)⟩,⟨⟨(R u88 Z1184 88),(R Z5693 u112 112),(R u88 Z1184 88),(R u88 Z1184 88)⟩,(R u49 Z2529 49),Z3536,(R (R Z5203 u79 79) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5226 u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u28 Z1310 28),(R (R (R Z5791 u39 39) u103 103) u112 112),(R u28 Z1310 28),(R u28 Z1310 28)⟩,(R u113 Z2604 113),Z3644⟩,⟨⟨(R u14 Z261 14),Z5325,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1755,(R (R Z6900 u64 64) u128 128),Z1755,Z1755⟩,Z2787,(R Z4016 u72 72)⟩,⟨⟨(R u76 Z546 76),Z5452,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z2041,(R (R Z7811 u64 64) u128 128),Z2041,Z2041⟩,Z2996,(R (R Z4628 u39 39) u103 103)⟩,⟨⟨(R u88 Z1021 88),(R (R Z5562 u39 39) u103 103),(R u88 Z1021 88),(R u88 Z1021 88)⟩,(R u45 (R u14 Z2333 14) 45),Z3323,(R Z4836 u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5250 u39 39) u79 79) u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1359 u92 92) u94 94),(R (R Z5826 u39 39) u103 103),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,Z2660,Z3756⟩,⟨⟨Z303,Z5359,Z303,Z303⟩,⟨Z1824,Z7101,Z1824,Z1824⟩,(R Z2839 u103 103),(R (R (R Z4224 u39 39) u79 79) u103 103)⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u31 31),(R (R Z5482 u39 39) u103 103),(R (R (R Z748 u13 13) u16 16) u31 31),(R (R (R Z748 u13 13) u16 16) u31 31)⟩,(R u109 Z2116 109),Z3032,(R (R Z4772 u72 72) u79 79)⟩,⟨⟨(R u93 Z1088 93),(R Z5580 u112 112),(R u93 Z1088 93),(R u93 Z1088 93)⟩,(R u45 Z2398 45),Z3395,(R Z4869 u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5285 u39 39) u79 79) u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u28 Z1428 28),Z5858,(R u28 Z1428 28),(R u28 Z1428 28)⟩,(R Z2705 u61 61),Z3813⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z5409 u112 112),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R Z1866 u108 108),(R (R (R (R Z7382 u44 44) u64 64) u108 108) u128 128),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R Z2887 u128 128),(R (R Z4340 u39 39) u103 103)⟩,⟨⟨Z927,Z5503,Z927,Z927⟩,(R Z2186 u108 108),(R u28 Z3056 28),(R Z4792 u72 72)⟩,⟨⟨(R Z1146 u94 94),(R Z5638 u112 112),(R Z1146 u94 94),(R Z1146 u94 94)⟩,(R u113 Z2511 113),Z3488,(R (R Z4894 u72 72) u112 112)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z5303 u79 79) u112 112),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6738,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2757,Z3876⟩,⟨⟨(R u76 Z488 76),Z5431,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1947,(R (R Z7614 u44 44) u108 108),Z1947,Z1947⟩,Z2976,(R Z4404 u112 112)⟩,⟨⟨Z981,Z5542,Z981,Z981⟩,(R u45 Z2299 45),(R (R (R Z3207 u94 94) u125 125) u128 128),(R Z4814 u72 72)⟩,⟨⟨(R u96 (R u88 Z1236 88) 96),Z5703,(R u96 (R u88 Z1236 88) 96),(R u96 (R u88 Z1236 88) 96)⟩,(R u113 Z2550 113),Z3559,(R Z5207 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5230 u79 79) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u28 Z1322 28),Z5798,(R u28 Z1322 28),(R u28 Z1322 28)⟩,(R u113 Z2614 113),Z3668⟩,⟨⟨(R u14 Z265 14),(R (R Z5332 u39 39) u103 103),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R Z1788 u39 39),Z6998,(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2794,(R Z4028 u72 72)⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z5467,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z2047,(R (R (R (R Z7826 u44 44) u64 64) u108 108) u128 128),Z2047,Z2047⟩,Z3002,(R (R Z4640 u39 39) u103 103)⟩,⟨⟨(R u88 Z1028 88),(R Z5567 u112 112),(R u88 Z1028 88),(R u88 Z1028 88)⟩,(R u45 Z2337 45),Z3331,(R (R (R Z4841 u39 39) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5269 u39 39) u79 79) u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1374,(R (R (R Z5830 u39 39) u103 103) u112 112),Z1374,Z1374⟩,Z2668,Z3762⟩,⟨⟨Z314,(R (R Z5374 u39 39) u103 103),Z314,Z314⟩,⟨Z1834,(R (R Z7130 u44 44) u108 108),Z1834,Z1834⟩,Z2846,(R Z4248 u79 79)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5486 u39 39) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2156,Z3037,(R (R Z4777 u72 72) u79 79)⟩,⟨⟨Z1114,Z5585,Z1114,Z1114⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3427,(R Z4875 u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z5289 u39 39) u79 79) u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1470 29),(R Z5864 u112 112),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u113 Z2720 113),Z3829⟩,⟨⟨(R u1 Z414 1),Z5414,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u45 Z1879 45),(R (R Z7539 u44 44) u108 108),(R u45 Z1879 45),(R u45 Z1879 45)⟩,Z2946,(R Z4351 u112 112)⟩,⟨⟨Z932,Z5515,Z932,Z932⟩,Z2205,(R (R Z3099 u108 108) u128 128),(R Z4798 u72 72)⟩,⟨⟨(R (R Z1170 u24 24) u31 31),(R Z5646 u112 112),(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,(R u113 Z2516 113),Z3498,(R Z4900 u72 72)⟩⟩,⟨⟨⟨(R u76 Z187 76),(R Z5307 u79 79),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6805 u64 64) u128 128),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2769,Z3881⟩,⟨⟨(R u76 Z500 76),Z5439,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1962,(R (R Z7734 u44 44) u108 108),Z1962,Z1962⟩,Z2984,(R (R Z4440 u39 39) u103 103)⟩,⟨⟨Z986,Z5549,Z986,Z986⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R (R Z3233 u31 31) u61 61) u64 64),(R Z4819 u72 72)⟩,⟨⟨(R u88 (R Z1250 u72 72) 88),(R (R (R Z5763 u39 39) u103 103) u112 112),(R u88 (R Z1250 u72 72) 88),(R u88 (R Z1250 u72 72) 88)⟩,(R u113 Z2554 113),Z3582,(R Z5212 u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18780 ok18780)
