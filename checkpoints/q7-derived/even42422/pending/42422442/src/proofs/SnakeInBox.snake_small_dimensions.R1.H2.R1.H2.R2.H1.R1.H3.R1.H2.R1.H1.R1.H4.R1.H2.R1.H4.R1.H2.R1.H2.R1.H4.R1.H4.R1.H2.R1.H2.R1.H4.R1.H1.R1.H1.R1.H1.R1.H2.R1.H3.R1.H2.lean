import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s31654 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178789) (lf 57349) (lf 57349)) (node (lf 8486322024707362447522) (lf 116557896908816) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 125358554284229) (lf 954855485617045544) (lf 125358554284229) (lf 125358554284229)) (node (lf 16577781927) (lf 972868784883367974) (lf 16577781927) (lf 16577781927))) (node (node (lf 9740205152083120300036) (lf 3539291) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 61026049777679) (lf 963849493148254224) (lf 61026049777679) (lf 61026049777679)) (node (lf 62127843385361) (lf 8855401025763917086774) (lf 62127843385361) (lf 62127843385361)) (lf 16175194347)) (node (node (lf 10671480967) (lf 1144003925214478352) (lf 10671480967) (lf 10671480967)) (node (lf 93696104730988573316399126) (lf 105565196386356) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 66526963769429) (lf 11141079078) (lf 66526963769429) (lf 66526963769429)) (lf 66528440377399)) (node (node (lf 1302683) (lf 1135001672419401772) (lf 1302683) (lf 1302683)) (node (lf 4362575925) (lf 139654889193596) (lf 4362575925) (lf 4362575925)) (node (lf 17114587295) (lf 90169349013516) (lf 17114587295) (lf 17114587295)) (lf 17114833137))) (node (node (node (lf 1089541) (lf 3457327) (lf 1089541) (lf 1089541)) (node (lf 10920940896786378424328) (lf 7084306408210998558736) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 57730333745221) (lf 9297969755648862617644) (lf 57730333745221) (lf 57730333745221)) (node (lf 132506789388457) (lf 16375513168) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9597722763) (lf 3309929) (lf 9597722763) (lf 9597722763)) (node (lf 3691421747) (lf 10603823134) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 9372081006510169096264) (lf 1744981) (lf 1744981)) (lf 1974385)) (node (node (lf 1204243) (lf 12886237248) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925142) (lf 131953610063926) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778323) (lf 16846258284) (lf 778323) (lf 778323)) (lf 135805189939383)) (node (node (lf 12953313425) (lf 100060658950198) (lf 12953313425) (lf 12953313425)) (node (lf 1135012671898681516) (lf 783713204634501150) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1892581) (lf 9002749776382260445198) (lf 1892581) (lf 1892581)) (lf 3187075))) (node (node (node (lf 11074117765) (lf 3440961) (lf 11074117765) (lf 11074117765)) (node (lf 1044936279962452104) (lf 7822203192758487072784) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 128106595131529) (lf 7379517380278345973806) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941613) (lf 972878680488017976) (lf 1941613) (lf 1941613))) (node (node (lf 5167751181) (lf 3277175) (lf 5167751181) (lf 5167751181)) (node (lf 64324987297813) (lf 117659019165736) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704738771093) (lf 1144031961552978006) (lf 134704738771093) (lf 134704738771093)) (lf 7986913395)) (node (node (lf 5704425477) (lf 16107462768) (lf 5704425477) (lf 5704425477)) (node (lf 11511308769138242388008) (lf 123158724870216) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1728667) (lf 1130531062973005892) (lf 1728667) (lf 1728667)) (lf 66527500640313)) (node (node (lf 1400995) (lf 116553870311491) (lf 1400995) (lf 1400995)) (node (lf 12819292335) (lf 9371909846634584522782) (lf 12819292335) (lf 12819292335)) (node (lf 7852630117) (lf 91269531746326) (lf 7852630117) (lf 7852630117)) (lf 3178761))) (node (node (node (lf 1122439) (lf 3244369) (lf 1122439) (lf 1122439)) (node (lf 11068532865973856059404) (lf 9371765723749927010320) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 100344237589254090412032012) (lf 1144009971320422446) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 132507057823917)) (node (node (lf 9961376916589078724614) (lf 3408255) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 9002857885867424759956) (lf 11543707692) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104422856315822162) (lf 747682759824424974) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 112434676557187077582389332)) (node (node (lf 10256777044239291965458) (lf 1144003926154002462) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1564861) (lf 138552693194836) (lf 1564861) (lf 1564861)) (node (lf 16980353237) (lf 76974940848136) (lf 16980353237) (lf 16980353237)) (lf 14020088513050138345532)) (node (node (lf 1368103) (lf 1135039055815114819) (lf 1368103) (lf 1368103)) (node (lf 12953559225) (lf 7084333443002902364200) (lf 12953559225) (lf 12953559225)) (node (lf 9003074085041038983332) (lf 127554355527716) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3195157)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326245) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 9664659472) (lf 1384489) (lf 1384489)) (node (lf 125358554259588) (lf 1144006672785178664) (lf 125358554259588) (lf 125358554259588)) (node (lf 66528037642341) (lf 127555697705016) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 92918464454789) (lf 3440993) (lf 92918464454789) (lf 92918464454789)) (node (lf 96218744414351) (lf 1080943083460100112) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728595) (lf 9371954895824997842998) (lf 1728595) (lf 1728595)) (lf 132507192058031)) (node (node (lf 1187857) (lf 11543085091) (lf 1187857) (lf 1187857)) (node (lf 135802505339063) (lf 117659824472116) (lf 135802505339063) (lf 135802505339063)) (node (lf 12691900403601495457864) (lf 1130538757541249062) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 66528440148023)) (node (node (lf 156136825323532) (lf 819754092724666420) (lf 156136825323532) (lf 156136825323532)) (node (lf 4094074925) (lf 756691606870229022) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401457348696) (lf 127552744914956) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 17114734785))) (node (node (node (lf 4630585349) (lf 3424567) (lf 4630585349) (lf 4630585349)) (node (lf 101716168335497) (lf 756683910288834576) (lf 101716168335497) (lf 101716168335497)) (node (lf 48933703852041) (lf 900814491527741484) (lf 48933703852041) (lf 48933703852041)) (node (lf 1080992019110461608) (lf 130856380121176) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 13624270987) (lf 3244399) (lf 13624270987) (lf 13624270987)) (node (lf 12148170899) (lf 131951999451166) (lf 12148170899) (lf 12148170899)) (node (lf 64327135043605) (lf 1080981565829988428) (lf 64327135043605) (lf 64327135043605)) (lf 62129722695761)) (node (node (lf 3422740499) (lf 622627) (lf 3422740499) (lf 3422740499)) (node (lf 1515577) (lf 109964048269376) (lf 1515577) (lf 1515577)) (node (lf 12765696389844770111562) (lf 16846323828) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 1112522164304265398)) (node (node (lf 12886196368) (lf 100066497855542) (lf 12886196368) (lf 12886196368)) (node (lf 4362592287) (lf 9371756724247253647390) (lf 4362592287) (lf 4362592287)) (node (lf 1925351) (lf 107761669537806) (lf 1925351) (lf 1925351)) (lf 3260675))) (node (node (node (lf 13221798021) (lf 3547567) (lf 13221798021) (lf 13221798021)) (node (lf 11745468587) (lf 9371729694952907980816) (lf 11745468587) (lf 11745468587)) (node (lf 7181279307) (lf 9297978763947629002798) (lf 7181279307) (lf 7181279307)) (node (lf 62129722662989) (lf 1107986671322398776) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 774698310208405636) (lf 3539321) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 99517816152213) (lf 138549740404776) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704470204565) (lf 10402988040) (lf 134704470204565) (lf 134704470204565)) (lf 16443662515)) (node (node (lf 117110136283269) (lf 983107) (lf 117110136283269) (lf 117110136283269)) (node (lf 106115288703145) (lf 139651399532616) (lf 106115288703145) (lf 106115288703145)) (node (lf 6510321749) (lf 127553751547984) (lf 6510321749) (lf 6510321749)) (lf 13872496542763149099064)) (node (node (lf 88255274378863047984037892) (lf 8053686339) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325167) (lf 9372026940224896368670) (lf 17114325167) (lf 17114325167)) (node (lf 7852564517) (lf 118757322850326) (lf 7852564517) (lf 7852564517)) (lf 3326217))) (node (node (node (lf 11208417415) (lf 3424597) (lf 11208417415) (lf 11208417415)) (node (lf 130303739125901) (lf 8855337954478412857360) (lf 130303739125901) (lf 130303739125901)) (node (lf 1958111) (lf 7822320306140008218676) (lf 1958111) (lf 1958111)) (lf 9298240007368016167084)) (node (node (lf 87420906365067) (lf 3539327) (lf 87420906365067) (lf 87420906365067)) (node (lf 1499191) (lf 100067235512366) (lf 1499191) (lf 1499191)) (node (lf 14564384919) (lf 10403086356) (lf 14564384919) (lf 14564384919)) (lf 134706483601589)) (node (node (lf 118208171532435) (lf 92369916100648) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056381) (lf 14362280022) (lf 2056381) (lf 2056381)) (node (lf 6510338079) (lf 90169080578056) (lf 6510338079) (lf 6510338079)) (lf 16980549821)) (node (node (lf 88859811120685952419553314) (lf 139648916504696) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 614467) (lf 9297942731852075089960) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 135250937036836) (lf 7047274535) (lf 7047274535)) (lf 3211543)))) (node (node (node (node (lf 1335429) (lf 3260711) (lf 1335429) (lf 1335429)) (node (lf 31338833174537) (lf 6715326490739862650896) (lf 31338833174537) (lf 31338833174537)) (node (lf 1892567) (lf 1134999473396580392) (lf 1892567) (lf 1892567)) (node (lf 108807751488355205487820840) (lf 135252279214136) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 756683911430455428) (lf 3539297) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 131403384938639) (lf 9372080975723843518480) (lf 131403384938639) (lf 131403384938639)) (node (lf 102158438002440724053245970) (lf 1135017065582264392) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 17114718443)) (node (node (lf 44531361882121) (lf 11678277678) (lf 44531361882121) (lf 44531361882121)) (node (lf 100617327796375) (lf 138550545711156) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709622509769) (lf 16845930564) (lf 123709622509769) (lf 123709622509769)) (lf 113039213253971786519593014)) (node (node (lf 1288063580368977934) (lf 963869287243235380) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 8389107757) (lf 8264916051025648255006) (lf 8389107757) (lf 8389107757)) (node (lf 1843423) (lf 6051198666989325418510) (lf 1843423) (lf 1843423)) (lf 16980385985))) (node (node (node (lf 2483200005) (lf 3359035) (lf 2483200005) (lf 2483200005)) (node (lf 128105521160357) (lf 8855211853688846254096) (lf 128105521160357) (lf 128105521160357)) (node (lf 14564270277) (lf 9371900847131911159852) (lf 14564270277) (lf 14564270277)) (node (lf 1080992018976014504) (lf 130857453863016) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 3020005387) (lf 3457393) (lf 3020005387) (lf 3020005387)) (node (lf 16308920467) (lf 94569274638376) (lf 16308920467) (lf 16308920467)) (node (lf 119311307530389) (lf 1144037459110920268) (lf 119311307530389) (lf 119311307530389)) (lf 1657386792662138960)) (node (node (lf 14161191059) (lf 14227767363) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023607) (lf 123158187999296) (lf 66524816023607) (lf 66524816023607)) (node (lf 2056413) (lf 138001057972280) (lf 2056413) (lf 2056413)) (lf 66528440393817)) (node (node (lf 15033958544) (lf 963875879145463872) (lf 15033958544) (lf 15033958544)) (node (lf 8523341879) (lf 7822320294045380313118) (lf 8523341879) (lf 8523341879)) (node (lf 1925283) (lf 90169885884436) (lf 1925283) (lf 1925283)) (lf 3326211))) (node (node (node (lf 1543577607) (lf 3260741) (lf 1543577607) (lf 1543577607)) (node (lf 15772016811) (lf 810727105817378832) (lf 15772016811) (lf 15772016811)) (node (lf 59928820162635) (lf 9371846805035894243374) (lf 59928820162635) (lf 59928820162635)) (node (lf 68726792429645) (lf 1108004263508508752) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 94567463469188) (lf 3391869) (lf 94567463469188) (lf 94567463469188)) (node (lf 103916265447573) (lf 100067101294636) (lf 103916265447573) (lf 103916265447573)) (node (lf 9002984002601856041108) (lf 85221278613512) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 9224480056519836713138)) (node (node (lf 954862087049461892) (lf 17046683683) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105565532881064) (lf 16107044940) (lf 105565532881064) (lf 105565532881064)) (node (lf 6241820749) (lf 1130533263338471512) (lf 6241820749) (lf 6241820749)) (lf 1007723)) (node (node (lf 125905692598437) (lf 1080980466318344259) (lf 125905692598437) (lf 125905692598437)) (node (lf 1441187619047702584) (lf 6715389554328785485864) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241477) (lf 91270471270436) (lf 15638241477) (lf 15638241477)) (lf 3211535))) (node (node (node (lf 22541129293831) (lf 3424599) (lf 22541129293831) (lf 22541129293831)) (node (lf 1062952877763674276) (lf 1080943082922934288) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53331750395977) (lf 1144013269854945332) (lf 53331750395977) (lf 53331750395977)) (lf 1135039063399366828)) (node (node (lf 9731956871) (lf 9664225296) (lf 9731956871) (lf 9731956871)) (node (lf 65424767508503) (lf 116559910174766) (lf 65424767508503) (lf 65424767508503)) (node (lf 16577650839) (lf 137998776270870) (lf 16577650839) (lf 16577650839)) (lf 134705544077493)) (node (node (lf 118209782210711) (lf 810742501865848876) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056383) (lf 15033368672) (lf 2056383) (lf 2056383)) (node (lf 15101321431) (lf 9127460872) (lf 15101321431) (lf 15101321431)) (lf 2089087)) (node (node (lf 96218610196615) (lf 92368640737296) (lf 96218610196615) (lf 96218610196615)) (node (lf 97926681115943860034904130) (lf 7379517376979811090472) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16040927463) (lf 101166210285606) (lf 16040927463) (lf 16040927463)) (lf 3440925)))) (node (node (node (node (lf 1204363) (lf 3375405) (lf 1204363) (lf 1204363)) (node (lf 57728185999397) (lf 9297870661063897497616) (lf 57728185999397) (lf 57728185999397)) (node (lf 1646665) (lf 9297942734051098345516) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205353373736) (lf 14496235600) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 900812294115631238) (lf 3342691) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1071961176664260750) (lf 98966650126366) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309215443) (lf 9298239987019668127816) (lf 16309215443) (lf 16309215443)) (lf 140203773452463)) (node (node (lf 9731956877) (lf 12214255651) (lf 9731956877) (lf 9731956877)) (node (lf 135802505322663) (lf 12214435894) (lf 135802505322663) (lf 135802505322663)) (node (lf 123159866687688) (lf 16846094424) (lf 123159866687688) (lf 123159866687688)) (lf 135805995245751)) (node (node (lf 10671546511) (lf 1135006073083625524) (lf 10671546511) (lf 10671546511)) (node (lf 16980123837) (lf 9371720695450234617886) (lf 16980123837) (lf 16980123837)) (node (lf 942181) (lf 6125057700878335901710) (lf 942181) (lf 942181)) (lf 139654889996480))) (node (node (node (lf 10000343173) (lf 3522875) (lf 10000343173) (lf 10000343173)) (node (lf 1044936279962468516) (lf 6641611572038928285712) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14564270217) (lf 1144008871808794668) (lf 14564270217) (lf 14564270217)) (node (lf 15906726059) (lf 135255768875116) (lf 15906726059) (lf 15906726059))) (node (node (lf 42334217707533) (lf 3277173) (lf 42334217707533) (lf 42334217707533)) (node (lf 64324987412501) (lf 105564391079976) (lf 64324987412501) (lf 64324987412501)) (node (lf 134705007239381) (lf 8855446079352376918102) (lf 134705007239381) (lf 134705007239381)) (lf 16175194345)) (node (node (lf 1220629) (lf 15033172003) (lf 1220629) (lf 1220629)) (node (lf 66524279119913) (lf 139650862661696) (lf 66524279119913) (lf 66524279119913)) (node (lf 2056415) (lf 107762542051396) (lf 2056415) (lf 2056415)) (lf 66528440164409)) (node (node (lf 352291) (lf 1080973869248479299) (lf 352291) (lf 352291)) (node (lf 12953575607) (lf 86869472280606) (lf 12953575607) (lf 12953575607)) (node (lf 7315726437) (lf 9002983966861419020308) (lf 7315726437) (lf 7315726437)) (lf 3482023))) (node (node (node (lf 2617434119) (lf 3457353) (lf 2617434119) (lf 2617434119)) (node (lf 59926403915789) (lf 819734302119346192) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388872717) (lf 963865985822670894) (lf 44535388872717) (lf 44535388872717)) (lf 139104396091627)) (node (node (lf 25839664226311) (lf 3506557) (lf 25839664226311) (lf 25839664226311)) (node (lf 134702591025301) (lf 116559775957036) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426915254355) (lf 10403020812) (lf 65426915254355) (lf 65426915254355)) (lf 68727597867093)) (node (node (lf 47830836371475) (lf 900806791725080606) (lf 47830836371475) (lf 47830836371475)) (node (lf 516139) (lf 117661971955796) (lf 516139) (lf 516139)) (node (lf 761933) (lf 1130533264412213352) (lf 761933) (lf 761933)) (lf 2056427)) (node (node (lf 125906229502117) (lf 117658683899990) (lf 125906229502117) (lf 125906229502117)) (node (lf 175926223028280) (lf 774711502937882664) (lf 175926223028280) (lf 175926223028280)) (node (lf 15906676901) (lf 101166076067876) (lf 15906676901) (lf 15906676901)) (lf 3408145))) (node (node (node (lf 9740205138888510980100) (lf 3359067) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1062952877763625100) (lf 8855391997673941401616) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 53331750395921) (lf 900819989085880374) (lf 53331750395921) (lf 53331750395921)) (lf 69826572574767)) (node (node (lf 96217938911371) (lf 79169937760272) (lf 96217938911371) (lf 96217938911371)) (node (lf 65424633159703) (lf 11677925422) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526426882133) (lf 16845668388) (lf 66526426882133) (lf 66526426882133)) (lf 1103514964915290292)) (node (node (lf 963870386419851410) (lf 94563100811308) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1400987) (lf 138554572243056) (lf 1400987) (lf 1400987)) (node (lf 17114587351) (lf 134149546344456) (lf 17114587351) (lf 17114587351)) (lf 14093884496544365527102)) (node (node (lf 127004935774343) (lf 100065222246416) (lf 127004935774343) (lf 127004935774343)) (node (lf 97926681115943859833552900) (lf 900812289551695912) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577847527) (lf 129753513033766) (lf 16577847527) (lf 16577847527)) (lf 3359007))))) (node (node (node (node (node (lf 90119) (lf 3195173) (lf 90119) (lf 90119)) (node (lf 8486285992611741450374) (lf 117657408552976) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 116561655931012) (lf 1008898681950797864) (lf 116561655931012) (lf 116561655931012)) (node (lf 1892519) (lf 107764488110136) (lf 1892519) (lf 1892519))) (node (node (lf 92918464454791) (lf 3318163) (lf 92918464454791) (lf 92918464454791)) (node (lf 11142112669538808283150) (lf 9298122862643030704144) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 62128917192721) (lf 9371909859828724056118) (lf 62128917192721) (lf 62128917192721)) (lf 132507192090799)) (node (node (lf 11745222791) (lf 10940039198) (lf 11745222791) (lf 11745222791)) (node (lf 101717107957927) (lf 109963242962996) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769417) (lf 16845684774) (lf 66526963769417) (lf 66526963769417)) (lf 69827109511271)) (node (node (lf 1269907) (lf 1144008874291871788) (lf 1269907) (lf 1269907)) (node (lf 4362575917) (lf 6346436652957855711262) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 101164465455116) (lf 1843297) (lf 1843297)) (lf 17114833121))) (node (node (node (lf 872488965) (lf 3309875) (lf 872488965) (lf 872488965)) (node (lf 101716168335525) (lf 7379454313390888255504) (lf 101716168335525) (lf 101716168335525)) (node (lf 48933166948361) (lf 9297978762848117375020) (lf 48933166948361) (lf 48933166948361)) (node (lf 128108474212521) (lf 16509747280) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 11476770955) (lf 3342697) (lf 11476770955) (lf 11476770955)) (node (lf 7717953587) (lf 116558836432926) (lf 7717953587) (lf 7717953587)) (node (lf 64327403610181) (lf 1080980466318344268) (lf 64327403610181) (lf 64327403610181)) (lf 62129856946281)) (node (node (lf 1543675923) (lf 12885450816) (lf 1543675923) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 12214796342) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778315) (lf 15973179502) (lf 778315) (lf 778315)) (lf 1144050111280365782)) (node (node (lf 15100797073) (lf 963870386754863158) (lf 15100797073) (lf 15100797073)) (node (lf 1564735) (lf 9297942726354516951070) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 9076536752677232869390) (lf 1925349) (lf 1925349)) (lf 3195139))) (node (node (node (lf 13221601413) (lf 3473729) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 8855220860888101011472) (lf 1400875) (lf 1400875)) (node (lf 128107668906121) (lf 7896026214343152943150) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129722712141) (lf 1044936275599687736) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 81000834017446539126980612) (lf 3342711) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 93091568025198314593337364) (lf 123156577386536) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134705007206597) (lf 9372026976508780085344) (lf 134705007206597) (lf 134705007206597)) (lf 7986896979)) (node (node (lf 5704687637) (lf 16107044931) (lf 5704687637) (lf 5704687637)) (node (lf 106115288719541) (lf 131954818023496) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056395) (lf 1130537660042870852) (lf 2056395) (lf 2056395)) (lf 13872496543863466164312)) (node (node (lf 1466531) (lf 117658683621452) (lf 1466531) (lf 1466531)) (node (lf 12819292319) (lf 8855446048566051340318) (lf 12819292319) (lf 12819292319)) (node (lf 7315693637) (lf 101165136543766) (lf 7315693637) (lf 7315693637)) (lf 3211529))) (node (node (node (lf 10134610055) (lf 3293523) (lf 10134610055) (lf 10134610055)) (node (lf 11068532865973856010252) (lf 900799095412162576) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 100344827939109294114947084) (lf 9372080992216517935150) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 139104396091565)) (node (node (lf 9961448974183116652550) (lf 3441023) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9002839869819446395028) (lf 138550008840236) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12617996333166656897046) (lf 10403037198) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 112434528969722038816768052)) (node (node (lf 10256777044238822162438) (lf 774711505823563816) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1548467) (lf 139652204838996) (lf 1548467) (lf 1548467)) (node (lf 138553499295956) (lf 78074452492296) (lf 138553499295956) (lf 138553499295956)) (lf 114852565098911132447113276)) (node (node (lf 30239724216359) (lf 1144046255204073539) (lf 30239724216359) (lf 30239724216359)) (node (lf 1581245) (lf 7379481348182792060968) (lf 1581245) (lf 1581245)) (node (lf 1892455) (lf 129753378816036) (lf 1892455) (lf 1892455)) (lf 3277077)))) (node (node (node (node (lf 1106053) (lf 3162407) (lf 1106053) (lf 1106053)) (node (lf 31338833174565) (lf 138548129792016) (lf 31338833174565) (lf 31338833174565)) (node (lf 1761481) (lf 963862687287787560) (lf 1761481) (lf 1761481)) (node (lf 66528037642313) (lf 129754720993336) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 110510650499205) (lf 3473761) (lf 110510650499205) (lf 110510650499205)) (node (lf 131403384971431) (lf 9372026932528314974224) (lf 131403384971431) (lf 131403384971431)) (node (lf 5839167571) (lf 954873077803089992) (lf 5839167571) (lf 5839167571)) (lf 17114734831)) (node (node (lf 9346855575561) (lf 11544059948) (lf 9346855575561) (lf 9346855575561)) (node (lf 101717107859607) (lf 123157382692916) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691900407449987481672) (lf 12349300792) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 69826975260759)) (node (node (lf 156136825651220) (lf 864790088998453300) (lf 156136825651220) (lf 156136825651220)) (node (lf 499765) (lf 9297915704756752678942) (lf 499765) (lf 499765)) (node (lf 1585320401457348688) (lf 129751768203276) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 17114603713))) (node (node (node (lf 1409392645) (lf 3178809) (lf 1409392645) (lf 1409392645)) (node (lf 128105521160359) (lf 9371702673355143708688) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729796874249) (lf 1008900880974053420) (lf 57729796874249) (lf 57729796874249)) (node (lf 8855486620552901755048) (lf 134154915053656) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7453250302387237781643) (lf 3285391) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16308936883) (lf 10604183582) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726248130400632900) (lf 117655797940300) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 13577312605488510992464)) (node (node (lf 5570224147) (lf 1335372) (lf 5570224147) (lf 5570224147)) (node (lf 35737953558581) (lf 12885524544) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827037) (lf 16510050422) (lf 1827037) (lf 1827037)) (lf 1144050110474928310)) (node (node (lf 15033680016) (lf 1135007172595253302) (lf 15033680016) (lf 15033680016)) (node (lf 8523358271) (lf 7379517371482252951582) (lf 8523358271) (lf 8523358271)) (node (lf 1990887) (lf 9530114062) (lf 1990887) (lf 1990887)) (lf 3285391))) (node (node (node (lf 7231862348606289805445) (lf 3178821) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11611234443) (lf 6715425569931664982032) (lf 11611234443) (lf 11611234443)) (node (lf 1925323) (lf 9371765740242601426990) (lf 1925323) (lf 1925323)) (node (lf 68727060930637) (lf 972885277557784644) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 79174300680324) (lf 3187075) (lf 79174300680324) (lf 79174300680324)) (node (lf 134702322573477) (lf 139649252048936) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002018649834406084) (lf 16845438984) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16577880275)) (node (node (lf 98966046916740) (lf 16912449571) (lf 98966046916740) (lf 98966046916740)) (node (lf 105565532897460) (lf 14227767372) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510321741) (lf 138004279394384) (lf 6510321741) (lf 6510321741)) (lf 2056315)) (node (node (lf 88255274414891845003001860) (lf 138546787221571) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114325151) (lf 1134993975838441502) (lf 17114325151) (lf 17114325151)) (node (lf 6778560549) (lf 135249997512726) (lf 6778560549) (lf 6778560549)) (lf 3178765))) (node (node (node (lf 1237127) (lf 3539285) (lf 1237127) (lf 1237127)) (node (lf 130304812884133) (lf 900799098364952592) (lf 130304812884133) (lf 130304812884133)) (node (lf 1826959) (lf 900818889574252596) (lf 1826959) (lf 1826959)) (lf 1080994218402152620)) (node (node (lf 9731956875) (lf 1335363) (lf 9731956875) (lf 9731956875)) (node (lf 65424767508531) (lf 105564793733166) (lf 65424767508531) (lf 65424767508531)) (node (lf 135804250415255) (lf 16845537300) (lf 135804250415255) (lf 135804250415255)) (lf 139104664461525)) (node (node (lf 118209782145171) (lf 92369916461096) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564851) (lf 138552827412566) (lf 1564851) (lf 1564851)) (node (lf 8523604055) (lf 91268592222216) (lf 8523604055) (lf 8523604055)) (lf 16980484317)) (node (node (lf 88859811084653856798556166) (lf 1144052854756982908) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 680003) (lf 9371729708147047514152) (lf 680003) (lf 680003)) (node (lf 7986864231) (lf 9002893903664964468772) (lf 7986864231) (lf 7986864231)) (lf 3277079)))) (node (node (node (node (lf 1138823) (lf 3309863) (lf 1138823) (lf 1138823)) (node (lf 57728185999399) (lf 7379409277394614468624) (lf 57728185999399) (lf 57728185999399)) (node (lf 1761415) (lf 1144006672785539112) (lf 1761415) (lf 1761415)) (node (lf 108807456308923179341512744) (lf 13153992772) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 900799099506311300) (lf 3195235) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 855780147877691534) (lf 92369580261406) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14430150867) (lf 9298113886230101524552) (lf 14430150867) (lf 14430150867)) (lf 140203773485231)) (node (node (lf 1225023080250851340) (lf 11677491246) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 135801968418983) (lf 139650057355316) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709622493385) (lf 1269840) (lf 123709622493385) (lf 123709622493385)) (lf 113038991888536552793096246)) (node (node (lf 1288081172555022350) (lf 1080962874132160564) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1024061) (lf 8855211861385427648542) (lf 1024061) (lf 1024061)) (node (lf 1843421) (lf 81373390077966) (lf 1843421) (lf 1843421)) (lf 16175079617))) (node (node (node (lf 4630683653) (lf 3391803) (lf 4630683653) (lf 4630683653)) (node (lf 128104447385737) (lf 774698308798349328) (lf 128104447385737) (lf 128104447385737)) (node (lf 15638012101) (lf 8855446056262632734764) (lf 15638012101) (lf 15638012101)) (node (lf 7449976939) (lf 134155988795496) (lf 7449976939) (lf 7449976939))) (node (node (lf 5167489035) (lf 3482023) (lf 5167489035) (lf 5167489035)) (node (lf 8929043885775664726162) (lf 95668786282536) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704470319301) (lf 138546787582028) (lf 134704470319301) (lf 134704470319301)) (lf 1657386792527921232)) (node (node (lf 12013723795) (lf 14362001443) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136297) (lf 131954281152576) (lf 66524279136297) (lf 66524279136297)) (node (lf 1810587) (lf 1130522266074546232) (lf 1810587) (lf 1810587)) (lf 66528440393785)) (node (node (lf 1335331) (lf 1080969474624847936) (lf 1335331) (lf 1335331)) (node (lf 4228243487) (lf 900806794946347038) (lf 4228243487) (lf 4228243487)) (node (lf 1990819) (lf 118757188632596) (lf 1990819) (lf 1990819)) (lf 3350935))) (node (node (node (lf 2617319431) (lf 3293509) (lf 2617319431) (lf 2617319431)) (node (lf 8633859947400709554314) (lf 9297969740255699828752) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388921869) (lf 963865983540887598) (lf 44535388921869) (lf 44535388921869)) (node (lf 68726792233005) (lf 1099005860212703312) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 94567664820356) (lf 3416479) (lf 94567664820356) (lf 94567664820356)) (node (lf 134702859493557) (lf 105564659515436) (lf 134702859493557) (lf 134702859493557)) (node (lf 9003002017000365523092) (lf 137997836746760) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2007157)) (node (node (lf 116560313360516) (lf 17046986878) (lf 116560313360516) (lf 116560313360516)) (node (lf 516157) (lf 983116) (lf 516157) (lf 516157)) (node (lf 8389369941) (lf 1130534362850115672) (lf 8389369941) (lf 8389369941)) (lf 2072827)) (node (node (lf 99517145063557) (lf 116559172272212) (lf 99517145063557) (lf 99517145063557)) (node (lf 1441187619047702584) (lf 774711499985092648) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241445) (lf 7969741127546529169444) (lf 15638241445) (lf 15638241445)) (lf 3244303))) (node (node (node (lf 40133315338247) (lf 3490135) (lf 40133315338247) (lf 40133315338247)) (node (lf 1062944631225090188) (lf 79172890886160) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62127843418185) (lf 963869284357554228) (lf 62127843418185) (lf 62127843418185)) (lf 1957999)) (node (node (lf 96217938927759) (lf 756694357259911184) (lf 96217938927759) (lf 96217938927759)) (node (lf 30239992635415) (lf 117659421818926) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061571222) (lf 1130533258909286422) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1135041812513980628)) (node (node (lf 118209782145159) (lf 819749701120606252) (lf 118209782145159) (lf 118209782145159)) (node (lf 1466539) (lf 138553498501216) (lf 1466539) (lf 1466539)) (node (lf 1843423) (lf 118756383326216) (lf 1843423) (lf 1843423)) (lf 14093884496544902529118)) (node (node (lf 127005338443943) (lf 94567664025616) (lf 127005338443943) (lf 127005338443943)) (node (lf 97926090784102505085681668) (lf 819747496258879528) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577798375) (lf 11140726822) (lf 16577798375) (lf 16577798375)) (lf 3473693)))) (node (node (node (node (lf 1335435) (lf 3457325) (lf 1335435) (lf 1335435)) (node (lf 57727112224777) (lf 6346436645261274316816) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933703852101) (lf 9371729710346070769708) (lf 48933703852101) (lf 48933703852101)) (node (lf 132506789404841) (lf 15570108496) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 900812294115631236) (lf 3178857) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1071961176664227982) (lf 100066161770526) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430134419) (lf 9372026963314640552008) (lf 14430134419) (lf 14430134419)) (lf 16040911023)) (node (node (lf 9731956873) (lf 12215148598) (lf 9731956873) (lf 9731956873)) (node (lf 135801968320663) (lf 116560447045686) (lf 135801968320663) (lf 135801968320663)) (node (lf 123159866671304) (lf 15570526312) (lf 123159866671304) (lf 123159866671304)) (lf 140204310323415)) (node (node (lf 14966579351) (lf 1144013272338382900) (lf 14966579351) (lf 14966579351)) (node (lf 12685058221) (lf 6641611579735509680158) (lf 12685058221) (lf 12685058221)) (node (lf 876647) (lf 90169483231246) (lf 876647) (lf 876647)) (lf 139654084690112))) (node (node (node (lf 11074084997) (lf 3350935) (lf 11074084997) (lf 11074084997)) (node (lf 1044928033423917192) (lf 6715398548333900709904) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15638012041) (lf 9372080991117006307372) (lf 15638012041) (lf 15638012041)) (node (lf 16040943819) (lf 134156391448686) (lf 16040943819) (lf 16040943819))) (node (node (lf 3020005381) (lf 3309941) (lf 3020005381) (lf 3020005381)) (node (lf 31339638464533) (lf 109962437656616) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510599237781) (lf 1080981566367072342) (lf 121510599237781) (lf 121510599237781)) (lf 16175177961)) (node (node (lf 3556941843) (lf 15033720928) (lf 3556941843) (lf 3556941843)) (node (lf 66524816023593) (lf 13422395464) (lf 66524816023593) (lf 66524816023593)) (node (lf 1826971) (lf 138001863278660) (lf 1826971) (lf 1826971)) (lf 66528306077785)) (node (node (lf 417827) (lf 109962102505544) (lf 417827) (lf 417827)) (node (lf 12953575599) (lf 1134993975838081054) (lf 12953575599) (lf 12953575599)) (node (lf 7852597349) (lf 6125057705276382412822) (lf 7852597349) (lf 7852597349)) (lf 3514795))) (node (node (node (lf 9597689991) (lf 3391821) (lf 9597689991) (lf 9597689991)) (node (lf 11068316684945203691532) (lf 7822239221555506102288) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 59928820162573) (lf 9371909855430677545006) (lf 59928820162573) (lf 59928820162573)) (lf 132507057873069)) (node (node (lf 25840603766799) (lf 3539325) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702322458773) (lf 117659287601196) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106587159) (lf 16845471756) (lf 48934106587159) (lf 48934106587159)) (lf 68727597867061)) (node (node (lf 30238650327047) (lf 86866519416862) (lf 30238650327047) (lf 30238650327047)) (node (lf 1007679) (lf 123159530176596) (lf 1007679) (lf 1007679)) (node (lf 1024093) (lf 1130538761970434152) (lf 1024093) (lf 1024093)) (lf 2072701)) (node (node (lf 125906229436549) (lf 1135024764781297750) (lf 125906229436549) (lf 125906229436549)) (node (lf 175926223011896) (lf 9297933724652820332584) (lf 175926223011896) (lf 175926223011896)) (node (lf 16443547845) (lf 107763145932836) (lf 16443547845) (lf 16443547845)) (lf 3457297))) (node (node (node (lf 79791760605864921497911300) (lf 3391835) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1433647) (lf 954842293893496848) (lf 1433647) (lf 1433647)) (node (lf 62127843418129) (lf 9371846809433940754486) (lf 62127843418129) (lf 62127843418129)) (lf 69826438324271)) (node (node (lf 10671480971) (lf 79169938022416) (lf 10671480971) (lf 10671480971)) (node (lf 93694038668630720082395158) (lf 138550143057966) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 66526963769431) (lf 1130534359360454692) (lf 66526963769431) (lf 66526963769431)) (lf 1135041811574325428)) (node (node (lf 963870385950048390) (lf 963864889196724268) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056363) (lf 139654083887216) (lf 2056363) (lf 2056363)) (node (lf 14967038111) (lf 78074720927756) (lf 14967038111) (lf 14967038111)) (lf 17114783983)) (node (node (lf 100617059360903) (lf 105562780467216) (lf 100617059360903) (lf 100617059360903)) (node (lf 125908377215173) (lf 7896107275837910876200) (lf 125908377215173) (lf 125908377215173)) (node (lf 1958119) (lf 130853024677926) (lf 1958119) (lf 1958119)) (lf 3408159))))) (node (node (node (node (node (lf 155655) (lf 3227941) (lf 155655) (lf 155655)) (node (lf 8486322021408760414342) (lf 123154966773776) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 125357748953220) (lf 92367030419496) (lf 125357748953220) (lf 125357748953220)) (node (lf 1908841) (lf 12348686392) (lf 1908841) (lf 1908841))) (node (node (lf 110510650499207) (lf 3375457) (lf 110510650499207) (lf 110510650499207)) (node (lf 11142328850567594852390) (lf 1008885489422041104) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12396644407632368042000) (lf 8855446061760190873654) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 140203907735783)) (node (node (lf 11745353871) (lf 10603749406) (lf 11745353871) (lf 11745353871)) (node (lf 135802102669491) (lf 12080218164) (lf 135802102669491) (lf 135802102669491)) (node (lf 103972048137830297584173128) (lf 137999850012710) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 69827109511255)) (node (node (lf 1269899) (lf 95662612439086) (lf 1269899) (lf 1269899)) (node (lf 532541) (lf 6715371534432717832222) (lf 532541) (lf 532541)) (node (lf 12986944728738600517712) (lf 9395896332) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 17114833089))) (node (node (node (lf 1409359877) (lf 3424565) (lf 1409359877) (lf 1409359877)) (node (lf 92919941079177) (lf 756683907336044560) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259970569) (lf 9371765739143089799212) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789159081) (lf 127557845188696) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 13624254603) (lf 3359083) (lf 13624254603) (lf 13624254603)) (node (lf 92487031301390908245950482) (lf 117658348077086) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48933972254741) (lf 1135023662652096588) (lf 48933972254741) (lf 48933972254741)) (lf 62129856946257)) (node (node (lf 3422724115) (lf 13423108168) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651826838) (lf 138550679928886) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1007711) (lf 16846274670) (lf 1007711) (lf 1007711)) (lf 1144050111280365750)) (node (node (lf 15101075615) (lf 1080963977066709046) (lf 15101075615) (lf 15101075615)) (node (lf 4362592311) (lf 9371729702649489375262) (lf 4362592311) (lf 4362592311)) (node (lf 1990885) (lf 91268994875406) (lf 1990885) (lf 1990885)) (lf 3219847))) (node (node (node (lf 11074183301) (lf 3506497) (lf 11074183301) (lf 11074183301)) (node (lf 3154485291) (lf 783705508053106704) (lf 3154485291) (lf 3154485291)) (node (lf 1044953874296242312) (lf 8264961095818015064110) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 68726792478797) (lf 1062950674377605176) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 95117487743115) (lf 3424633) (lf 95117487743115) (lf 95117487743115)) (node (lf 101716973740197) (lf 131952670539816) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510330671253) (lf 1144037459111116896) (lf 121510330671253) (lf 121510330671253)) (lf 16577896691)) (node (node (lf 10182981059645083369476) (lf 983075) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 101717107974313) (lf 13422755912) (lf 101717107974313) (lf 101717107974313)) (node (lf 1663131) (lf 118757658394704) (lf 1663131) (lf 1663131)) (lf 13872496543863466033208)) (node (node (lf 1351717) (lf 117653516156995) (lf 1351717) (lf 1351717)) (node (lf 17114325175) (lf 1008893186003435550) (lf 17114325175) (lf 17114325175)) (node (lf 7315693605) (lf 107762206408726) (lf 7315693605) (lf 7315693605)) (lf 3260681))) (node (node (node (lf 11208351879) (lf 3342675) (lf 11208351879) (lf 11208351879)) (node (lf 95119232770189) (lf 7822320286348798918672) (lf 95119232770189) (lf 95119232770189)) (node (lf 1958091) (lf 7896026217641687826484) (lf 1958091) (lf 1958091)) (lf 139104127590573)) (node (node (lf 9961448981879765196810) (lf 3473791) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 9002857884217955877012) (lf 139649520484396) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215151126) (lf 16845488142) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 139104664576213)) (node (node (lf 10256777044239291965446) (lf 819747502097350696) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1548459) (lf 123159664394326) (lf 1548459) (lf 1548459)) (node (lf 6510338135) (lf 81372987424776) (lf 6510338135) (lf 6510338135)) (lf 16980549869)) (node (node (lf 30239724199943) (lf 138549404860536) (lf 30239724199943) (lf 30239724199943)) (node (lf 1581241) (lf 8264925063722461151272) (lf 1581241) (lf 1581241)) (node (lf 7449944167) (lf 130852890460196) (lf 7449944167) (lf 7449944167)) (lf 3293461)))) (node (node (node (node (lf 1138821) (lf 3211559) (lf 1138821) (lf 1138821)) (node (lf 22542605918217) (lf 139647641436176) (lf 22542605918217) (lf 22542605918217)) (node (lf 1892553) (lf 9298122875837170237480) (lf 1892553) (lf 1892553)) (node (lf 66528037642281) (lf 130854232637496) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 110512261111941) (lf 3490145) (lf 110512261111941) (lf 110512261111941)) (node (lf 105015105872015) (lf 1134986279257047056) (lf 105015105872015) (lf 105015105872015)) (node (lf 7718232147) (lf 1080973869248512072) (lf 7718232147) (lf 7718232147)) (lf 140203907735727)) (node (node (lf 44531361898509) (lf 11543273516) (lf 44531361898509) (lf 44531361898509)) (node (lf 135802102669479) (lf 131953475846196) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622509781) (lf 16845832248) (lf 123709622509781) (lf 123709622509781)) (lf 69826975260727)) (node (node (lf 156136825651212) (lf 98961147322420) (lf 156136825651212) (lf 156136825651212)) (node (lf 8389107765) (lf 9371702681051725103134) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401457315920) (lf 134149814779916) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 16980517089))) (node (node (node (lf 2483134469) (lf 3277113) (lf 2483134469) (lf 2483134469)) (node (lf 128104447402121) (lf 6420241635954756255760) (lf 128104447402121) (lf 128104447402121)) (node (lf 57730333745161) (lf 1135001672419475500) (lf 57730333745161) (lf 57730333745161)) (node (lf 1049465172316979368) (lf 135254426697816) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1155085) (lf 3375473) (lf 1155085) (lf 1155085)) (node (lf 12282388627) (lf 138549069316126) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726248130400632852) (lf 1144031961552699468) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1657386792662171752)) (node (node (lf 10134659219) (lf 622659) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136309) (lf 116561118134336) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810643) (lf 16846340214) (lf 1810643) (lf 1810643)) (lf 9372058511608756486326)) (node (node (lf 15033958558) (lf 1135007169977540662) (lf 15033958558) (lf 15033958558)) (node (lf 4228309039) (lf 819741998700740638) (lf 4228309039) (lf 4228309039)) (node (lf 1892515) (lf 118756785979406) (lf 1892515) (lf 1892515)) (lf 3293443))) (node (node (node (lf 1105927) (lf 3195205) (lf 1105927) (lf 1105927)) (node (lf 15772000427) (lf 810727102864588816) (lf 15772000427) (lf 15772000427)) (node (lf 1663115) (lf 900815588086579246) (lf 1663115) (lf 1663115)) (node (lf 68727060930605) (lf 1044953867785797712) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 774698310208405636) (lf 3219847) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134702322573461) (lf 95669054717996) (lf 134702322573461) (lf 134702322573461)) (node (lf 8117540287063797563540) (lf 882790748243132424) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16577880243)) (node (node (lf 116558232961156) (lf 16912769148) (lf 116558232961156) (lf 116558232961156)) (node (lf 101717040857256) (lf 14362001484) (lf 101717040857256) (lf 101717040857256)) (node (lf 8389402717) (lf 138004682096720) (lf 8389402717) (lf 8389402717)) (lf 1024123)) (node (node (lf 99517413531813) (lf 139646433067075) (lf 99517413531813) (lf 99517413531813)) (node (lf 9371810785588483047582) (lf 1144001175227400222) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15906709733) (lf 9076626829067826954262) (lf 15906709733) (lf 15906709733)) (lf 3244301))) (node (node (node (lf 1368199) (lf 3359063) (lf 1368199) (lf 1368199)) (node (lf 130303739076749) (lf 9371846788543219826704) (lf 130303739076749) (lf 130303739076749)) (node (lf 1958031) (lf 9371846808334429126708) (lf 1958031) (lf 1958031)) (lf 1135039063399415980)) (node (node (lf 87420906365063) (lf 9663963152) (lf 87420906365063) (lf 87420906365063)) (node (lf 31339772698647) (lf 109962840309806) (lf 31339772698647) (lf 31339772698647)) (node (lf 16577650899) (lf 10403102742) (lf 16577650899) (lf 16577650899)) (lf 139104664461493)) (node (node (lf 100615985488007) (lf 1134999476013858856) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564843) (lf 139652339056726) (lf 1564843) (lf 1564843)) (node (lf 6376054815) (lf 101164197019656) (lf 6376054815) (lf 6376054815)) (lf 16980484285)) (node (node (lf 88859811120682653817520134) (lf 1144052852273938499) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1613893) (lf 7379508369780556333096) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 9076680879959936892964) (lf 7449927719) (lf 7449927719)) (lf 3375389)))) (node (node (node (node (lf 1204359) (lf 3326247) (lf 1204359) (lf 1204359)) (node (lf 57727112241161) (lf 7822131135164449013776) (lf 57727112241161) (lf 57727112241161)) (node (lf 1892487) (lf 9372080988917983051816) (lf 1892487) (lf 1892487)) (node (lf 108807751456828358694338600) (lf 118760409858116) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7379454313395251101828) (lf 3228003) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1071961176664260774) (lf 94568603549726) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16309199059) (lf 9371900862525073948744) (lf 16309199059) (lf 16309199059)) (lf 16040943791)) (node (node (lf 1225023080250851336) (lf 12080021539) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 135801968418967) (lf 105565330604086) (lf 135801968418967) (lf 135801968418967)) (node (lf 123159866687700) (lf 2056272) (lf 123159866687700) (lf 123159866687700)) (lf 140204310421719)) (node (node (lf 1288081174635470870) (lf 98966986227764) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 12953559221) (lf 774706005379743774) (lf 12953559221) (lf 12953559221)) (node (lf 1843417) (lf 6051207674188580175886) (lf 1843417) (lf 1843417)) (lf 139654890127584))) (node (node (node (lf 4630814725) (lf 3473723) (lf 4630814725) (lf 4630814725)) (node (lf 128105521160329) (lf 9297933711458680799248) (lf 128105521160329) (lf 128105521160329)) (node (lf 13490495625) (lf 9371954890327439704108) (lf 13490495625) (lf 13490495625)) (node (lf 109412288176133265261412394) (lf 135255500439656) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 3020038157) (lf 3539313) (lf 3020038157) (lf 3020038157)) (node (lf 1482805) (lf 98967321215016) (lf 1482805) (lf 1482805)) (node (lf 117112149942421) (lf 8855446078252865290324) (lf 117112149942421) (lf 117112149942421)) (lf 132507192107241)) (node (node (lf 14161207443) (lf 14362632278) (lf 14161207443) (lf 14161207443)) (node (lf 35737953542185) (lf 12885884992) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827027) (lf 1130537659237564472) (lf 1827027) (lf 1827027)) (lf 66528440295513)) (node (node (lf 303139) (lf 1135012670153392192) (lf 303139) (lf 303139)) (node (lf 8523341871) (lf 9298059819944828796958) (lf 8523341871) (lf 8523341871)) (node (lf 1089999768121016482) (lf 129752305074196) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3416479))) (node (node (node (lf 1543626759) (lf 3342661) (lf 1543626759) (lf 1543626759)) (node (lf 1417261) (lf 9371756716550672252944) (lf 1417261) (lf 1417261)) (node (lf 59928551710733) (lf 1144009971320061998) (lf 59928551710733) (lf 59928551710733)) (node (lf 110016824881924623630630988) (lf 1108013059601662032) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1171471) (lf 3441021) (lf 1171471) (lf 1171471)) (node (lf 101716973625493) (lf 109962706092076) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834291348) (lf 1130522262853320712) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 68727597867123)) (node (node (lf 1237015) (lf 17046683715) (lf 1237015) (lf 1237015)) (node (lf 499763) (lf 16912449612) (lf 499763) (lf 499763)) (node (lf 761941) (lf 1130537661385048152) (lf 761941) (lf 761941)) (lf 2089211)) (node (node (lf 125906229469349) (lf 1135023665269669972) (lf 125906229469349) (lf 125906229469349)) (node (lf 1441187619047702584) (lf 7822194198753371848744) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443613413) (lf 9002758795676143108132) (lf 16443613413) (lf 16443613413)) (lf 3293455))) (node (node (node (lf 40134926016521) (lf 3277145) (lf 40134926016521) (lf 40134926016521)) (node (lf 1062952877763674252) (lf 1143993478645645328) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 44535388905489) (lf 9371909858729212428340) (lf 44535388905489) (lf 44535388905489)) (lf 62129856929839)) (node (node (lf 10671497359) (lf 810727102260609040) (lf 10671497359) (lf 10671497359)) (node (lf 65424633258023) (lf 123156980039726) (lf 65424633258023) (lf 65424633258023)) (node (lf 1777753) (lf 1130538756467507222) (lf 1777753) (lf 1777753)) (lf 1135041812513980596)) (node (node (lf 819742003734659206) (lf 864785697394393132) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1466523) (lf 139653010145376) (lf 1466523) (lf 1466523)) (node (lf 17114603743) (lf 127552476479496) (lf 17114603743) (lf 17114603743)) (lf 14093884496544902529086)) (node (node (lf 100616656707719) (lf 95667175669776) (lf 100616656707719) (lf 100616656707719)) (node (lf 97926681079912863791333380) (lf 819747499211669544) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908967) (lf 118758396592166) (lf 1908967) (lf 1908967)) (lf 3490077)))) (node (node (node (node (lf 1335443) (lf 3522861) (lf 1335443) (lf 1335443)) (node (lf 57728185999369) (lf 6420223621556246741008) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729796874309) (lf 810742496027377708) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108608430249) (lf 15838576720) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1138699) (lf 3211625) (lf 1138699) (lf 1138699)) (node (lf 8781505959233624260750) (lf 105563719991326) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309182611) (lf 1135017065582624840) (lf 16309182611) (lf 16309182611)) (lf 17114718383)) (node (node (lf 9731940489) (lf 12214362166) (lf 9731940489) (lf 9731940489)) (node (lf 7010591510958326464662) (lf 117659958689846) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778333) (lf 16846225512) (lf 778333) (lf 778333)) (lf 140204310323383)) (node (node (lf 12819095695) (lf 864791188510081078) (lf 12819095695) (lf 12819095695)) (node (lf 16980091061) (lf 6715398556030482104350) (lf 16980091061) (lf 16980091061)) (node (lf 942183) (lf 7231862345302922264590) (lf 942183) (lf 942183)) (lf 138554573062336))) (node (node (node (lf 13221568645) (lf 3375425) (lf 13221568645) (lf 13221568645)) (node (lf 8560118005452542083208) (lf 7379481334988652527632) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107668906181) (lf 7084360467899201519662) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040943787) (lf 135255903092846) (lf 16040943787) (lf 16040943787))) (node (node (lf 5167489029) (lf 3162487) (lf 5167489029) (lf 5167489029)) (node (lf 64325255864357) (lf 11274911784) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704738771141) (lf 9372026971011221946454) (lf 134704738771141) (lf 134704738771141)) (lf 132507124990184)) (node (node (lf 5704425491) (lf 15033172035) (lf 5704425491) (lf 5704425491)) (node (lf 11511308765289750364200) (lf 116561655005256) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1728715) (lf 1130522266879852612) (lf 1728715) (lf 1728715)) (lf 66528306077753)) (node (node (lf 1351843) (lf 1135017065582231619) (lf 1351843) (lf 1351843)) (node (lf 12953575583) (lf 1144001175227039774) (lf 12953575583) (lf 12953575583)) (node (lf 7047258181) (lf 90170020102166) (lf 7047258181) (lf 7047258181)) (lf 3547567))) (node (node (node (lf 10134560903) (lf 3457357) (lf 10134560903) (lf 10134560903)) (node (lf 11068532865973856059428) (lf 8855256889685120040976) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 59928551661581) (lf 1008901982096457774) (lf 59928551661581) (lf 59928551661581)) (lf 139104127639725)) (node (node (lf 25840603750411) (lf 3359103) (lf 25840603750411) (lf 25840603750411)) (node (lf 6936804533563976614036) (lf 123156845821996) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426915254295) (lf 137998105182220) (lf 65426915254295) (lf 65426915254295)) (lf 66528305913909)) (node (node (lf 47830836371463) (lf 1080950779504255006) (lf 47830836371463) (lf 47830836371463)) (node (lf 417835) (lf 131955623329876) (lf 417835) (lf 417835)) (node (lf 15101305045) (lf 1130537662727225452) (lf 15101305045) (lf 15101305045)) (lf 14020088513050675347548)) (node (node (lf 8412490009117514285188) (lf 1144031964036055126) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575609) (lf 9371720700947792756776) (lf 12953575609) (lf 12953575609)) (node (lf 16443547813) (lf 11006509092) (lf 16443547813) (lf 16443547813)) (lf 3522833))) (node (node (node (lf 9740205152082650513412) (lf 3440987) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 61026049810471) (lf 9298113855443775946768) (lf 61026049810471) (lf 61026049810471)) (node (lf 62128917192777) (lf 963870381587398710) (lf 62128917192777) (lf 62128917192777)) (lf 69826438291503)) (node (node (lf 11745222795) (lf 963859940119330832) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407855654) (lf 139649654702126) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526426882121) (lf 1130538757407031332) (lf 66526426882121) (lf 66526426882121)) (lf 2023543)) (node (node (lf 963870386419851398) (lf 94566053601324) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 2056347) (lf 16912449656) (lf 2056347) (lf 2056347)) (node (lf 2089183) (lf 6051198665889813790732) (lf 2089183) (lf 2089183)) (lf 17114783935)) (node (node (lf 127005875364007) (lf 109960827043856) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111478853765) (lf 8855337967672552390696) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911015) (lf 134151559610406) (lf 16040911015) (lf 16040911015)) (lf 3440927))))) (node (node (node (node (node (lf 548871) (lf 3309861) (lf 548871) (lf 548871)) (node (lf 8486322024707295297670) (lf 131951059927056) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1026937276696404100) (lf 1134999473396219944) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 66528037642343) (lf 118759604551736) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 110512261111943) (lf 3408225) (lf 110512261111943) (lf 110512261111943)) (node (lf 11142328850567594852366) (lf 9298167898639304491024) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12396716465226405969936) (lf 1008906380142968886) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 16175194343)) (node (node (lf 6420178585566483398790) (lf 11275624488) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105015777091735) (lf 116560312827956) (lf 105015777091735) (lf 105015777091735)) (node (lf 12691792317210438565960) (lf 1130533259983028262) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 69827109511223)) (node (node (lf 156134677839884) (lf 95665565229102) (lf 156134677839884) (lf 156134677839884)) (node (lf 8389140541) (lf 8855193846986918133790) (lf 8389140541) (lf 8389140541)) (node (lf 12986944728738600517712) (lf 118756651761676) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 17114734817))) (node (node (node (lf 2483101701) (lf 3359031) (lf 2483101701) (lf 2483101701)) (node (lf 128104447402149) (lf 8855193839290336739344) (lf 128104447402149) (lf 128104447402149)) (node (lf 57730333810761) (lf 900814488574951468) (lf 57730333810761) (lf 57730333810761)) (node (lf 1080992019110461640) (lf 129756868477016) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 11476787339) (lf 3244397) (lf 11476787339) (lf 11476787339)) (node (lf 12282405043) (lf 123155906297886) (lf 12282405043) (lf 12282405043)) (node (lf 64327403610133) (lf 1008923970718318668) (lf 64327403610133) (lf 64327403610133)) (lf 62129856913489)) (node (node (lf 5570207763) (lf 13422362691) (lf 5570207763) (lf 5570207763)) (node (lf 9076653868811560468630) (lf 139650191573046) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 680011) (lf 16375832692) (lf 680011) (lf 680011)) (lf 1144050111280234678)) (node (node (lf 15101075601) (lf 1080963973643788342) (lf 15101075601) (lf 15101075601)) (node (lf 4362592303) (lf 7379508364282998194206) (lf 4362592303) (lf 4362592303)) (node (lf 1876131) (lf 101164599672846) (lf 1876131) (lf 1876131)) (lf 3227907))) (node (node (node (lf 13221666949) (lf 3522881) (lf 13221666949) (lf 13221666949)) (node (lf 7181033515) (lf 9297942718657935556624) (lf 7181033515) (lf 7181033515)) (node (lf 1663051) (lf 819750797746552878) (lf 1663051) (lf 1663051)) (node (lf 68726792478765) (lf 1098979471933440056) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 95117487743109) (lf 3449251) (lf 95117487743109) (lf 95117487743109)) (node (lf 101716973740181) (lf 11275272232) (lf 101716973740181) (lf 101716973740181)) (node (lf 134705007206549) (lf 1269883) (lf 134705007206549) (lf 134705007206549)) (lf 16443662547)) (node (node (lf 117110136283283) (lf 1335416) (lf 117110136283283) (lf 117110136283283)) (node (lf 106115288719529) (lf 138551887888456) (lf 106115288719529) (lf 106115288719529)) (node (lf 9224371956932425629850) (lf 138003205521488) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 13872496543862660726840)) (node (node (lf 29140078370853) (lf 131948912148547) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819226783) (lf 9371954882630858309662) (lf 12819226783) (lf 12819226783)) (node (lf 7852564549) (lf 10066984982) (lf 7852564549) (lf 7852564549)) (lf 3293449))) (node (node (node (lf 1171591) (lf 3391829) (lf 1171591) (lf 1171591)) (node (lf 130303739125925) (lf 7896107262643771342864) (lf 130303739125925) (lf 130303739125925)) (node (lf 1663119) (lf 900818886621462580) (lf 1663119) (lf 1663119)) (lf 1135039063399416036)) (node (node (lf 9961448981879765196806) (lf 3506559) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 9002857885867424645268) (lf 98967723868206) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16577667287) (lf 137998239399950) (lf 16577667287) (lf 16577667287)) (lf 139104664576181)) (node (node (lf 100615985488019) (lf 900812295390167080) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548443) (lf 131955757547606) (lf 1548443) (lf 1548443)) (node (lf 8523620447) (lf 82472499068936) (lf 8523620447) (lf 8523620447)) (lf 16980549853)) (node (node (lf 56628540203047) (lf 138546787582019) (lf 56628540203047) (lf 56628540203047)) (node (lf 565315) (lf 783718702192640040) (lf 565315) (lf 565315)) (node (lf 7986815079) (lf 134151425392676) (lf 7986815079) (lf 7986815079)) (lf 3162391)))) (node (node (node (node (lf 1204357) (lf 3227943) (lf 1204357) (lf 1204357)) (node (lf 57727112241189) (lf 6641539514444890226704) (lf 57727112241189) (lf 57727112241189)) (node (lf 1646727) (lf 9371909852132142661672) (lf 1646727) (lf 1646727)) (node (lf 108807751488355205487820872) (lf 134152767569976) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 110512261177481) (lf 3514795) (lf 110512261177481) (lf 110512261177481)) (node (lf 131404458746023) (lf 1143993478646005776) (lf 131404458746023) (lf 131404458746023)) (node (lf 5839151123) (lf 109959216463944) (lf 5839151123) (lf 5839151123)) (lf 16175194287)) (node (node (lf 44531361898505) (lf 11677319203) (lf 44531361898505) (lf 44531361898505)) (node (lf 135802102669463) (lf 12080578612) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441764553) (lf 13154607172) (lf 119311441764553) (lf 119311441764553)) (lf 69826975031351)) (node (node (lf 1302559) (lf 954862087988478004) (lf 1302559) (lf 1302559)) (node (lf 499757) (lf 6715389548831227346974) (lf 499757) (lf 499757)) (node (lf 1585320401323098192) (lf 135249326424076) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 16980517057))) (node (node (node (lf 4630618117) (lf 3309881) (lf 4630618117) (lf 4630618117)) (node (lf 101716168319113) (lf 7822194185559232315408) (lf 101716168319113) (lf 101716168319113)) (node (lf 12101532535098593321028) (lf 9298113870836938735660) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1080992019110232232) (lf 129757942218856) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 42332338626571) (lf 3408241) (lf 42332338626571) (lf 42332338626571)) (node (lf 16308953267) (lf 139648580960286) (lf 16308953267) (lf 16308953267)) (node (lf 134704738771155) (lf 1135030259721961548) (lf 134704738771155) (lf 134704738771155)) (lf 1657386792662171728)) (node (node (lf 12013707411) (lf 14228414548) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558569) (lf 117660629778496) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810635) (lf 1130511270958104632) (lf 1810635) (lf 1810635)) (lf 66528440393833)) (node (node (lf 123158188507280) (lf 1144014371850010678) (lf 123158188507280) (lf 123158188507280)) (node (lf 4228309023) (lf 8264961087021922041886) (lf 4228309023) (lf 4228309023)) (node (lf 1990891) (lf 127552879132686) (lf 1990891) (lf 1990891)) (lf 3318163))) (node (node (node (lf 1006706695) (lf 3227973) (lf 1006706695) (lf 1006706695)) (node (lf 11745452171) (lf 7822230214356251344912) (lf 11745452171) (lf 11745452171)) (node (lf 15772246155) (lf 900815591039369262) (lf 15772246155) (lf 15772246155)) (node (lf 62129722466349) (lf 1098997064119550032) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 94567664820362) (lf 3375485) (lf 94567664820362) (lf 94567664820362)) (node (lf 103916265447589) (lf 98967589650476) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002018649834406036) (lf 1130511267736879112) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16309182643)) (node (node (lf 116560313360530) (lf 16912449603) (lf 116560313360530) (lf 116560313360530)) (node (lf 105565532897448) (lf 15033172044) (lf 105565532897448) (lf 105565532897448)) (node (lf 794717) (lf 138005219033168) (lf 794717) (lf 794717)) (lf 1040507)) (node (node (lf 95119098552453) (lf 963886879429279828) (lf 95119098552453) (lf 95119098552453)) (node (lf 1581121) (lf 9372080983420424912926) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 972859988790345750) (lf 16443580645) (lf 16443580645)) (lf 3162383))) (node (node (node (lf 1122313) (lf 3408215) (lf 1122313) (lf 1122313)) (node (lf 846771849111306380) (lf 954842291477512208) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130856783528078) (lf 954862082686812212) (lf 130856783528078) (lf 130856783528078)) (lf 1135037413930598572)) (node (node (lf 96216999387271) (lf 10939924496) (lf 96216999387271) (lf 96216999387271)) (node (lf 65424767508519) (lf 11677564974) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430134423) (lf 16845553686) (lf 14430134423) (lf 14430134423)) (lf 139104664330421)) (node (node (lf 118208171532423) (lf 1144006675268616232) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564827) (lf 131956428636256) (lf 1564827) (lf 1564827)) (node (lf 8523603999) (lf 107761266884616) (lf 8523603999) (lf 8523603999)) (lf 9335178535360133824700)) (node (node (lf 100617059377319) (lf 86871082516496) (lf 100617059377319) (lf 100617059377319)) (node (lf 46734412161093) (lf 7822230227550390878248) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986798631) (lf 9076870031144286797860) (lf 7986798631) (lf 7986798631)) (lf 3391773)))) (node (node (node (node (lf 1335431) (lf 3457321) (lf 1335431) (lf 1335431)) (node (lf 31338833158153) (lf 711647914015047696) (lf 31338833158153) (lf 31338833158153)) (node (lf 126458200129670) (lf 8264925065921484406828) (lf 126458200129670) (lf 126458200129670)) (node (lf 108807751488355205487591464) (lf 135253084520516) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 900812293645844612) (lf 3309923) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1071952929991475342) (lf 95668115193886) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14295916691) (lf 1080973869785677896) (lf 14295916691) (lf 14295916691)) (lf 17114718439)) (node (node (lf 1225023080250834952) (lf 12080930868) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 105015642742935) (lf 109963377180726) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311374647496) (lf 14496784472) (lf 119311374647496) (lf 119311374647496)) (lf 140204310421687)) (node (node (lf 1288081174635470862) (lf 98964100112436) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 12953559213) (lf 9297933719155262193694) (lf 12953559213) (lf 12953559213)) (node (lf 843877) (lf 82472901722126) (lf 843877) (lf 843877)) (lf 139654890127552))) (node (node (node (lf 9463472261) (lf 3506491) (lf 9463472261) (lf 9463472261)) (node (lf 828755251310133384) (lf 9371720687753653223440) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15638143177) (lf 1135001672419835948) (lf 15638143177) (lf 15638143177)) (node (lf 16040960235) (lf 130857722298476) (lf 16040960235) (lf 16040960235))) (node (node (lf 5167521805) (lf 3195253) (lf 5167521805) (lf 5167521805)) (node (lf 29140480991253) (lf 100066832859176) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704470319253) (lf 9371954912317672259668) (lf 134704470319253) (lf 134704470319253)) (lf 16175194349)) (node (node (lf 7748434236364146507923) (lf 14362001475) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023605) (lf 138551351017536) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827019) (lf 1130538758749208632) (lf 1827019) (lf 1827019)) (lf 66528440295481)) (node (node (lf 319523) (lf 1135012667535679552) (lf 319523) (lf 319523)) (node (lf 8523341855) (lf 9371846796239801221150) (lf 8523341855) (lf 8523341855)) (node (lf 1876069) (lf 134150351650836) (lf 1876069) (lf 1876069)) (lf 3449251))) (node (node (node (lf 2617368583) (lf 3424585) (lf 2617368583) (lf 2617368583)) (node (lf 59926403964965) (lf 7379517363785671557136) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928820162629) (lf 8265096203806836424750) (lf 59928820162629) (lf 59928820162629)) (lf 110016382146554406048989228)) (node (node (lf 25839664226315) (lf 3473789) (lf 25839664226315) (lf 25839664226315)) (node (lf 134702591025317) (lf 11543347244) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761367) (lf 1130531058946473992) (lf 1761367) (lf 1761367)) (lf 68727329415221)) (node (node (lf 30238650327059) (lf 819744752982736926) (lf 30238650327059) (lf 30238650327059)) (node (lf 499755) (lf 17046683724) (lf 499755) (lf 499755)) (node (lf 8389369933) (lf 1130538760896692312) (lf 8389369933) (lf 8389369933)) (lf 2056435)) (node (node (lf 99517413499013) (lf 1080981565829988419) (lf 99517413499013) (lf 99517413499013)) (node (lf 175926223028284) (lf 7895981175048344272936) (lf 175926223028284) (lf 175926223028284)) (node (lf 15906676933) (lf 9076545771971115532324) (lf 15906676933) (lf 15906676933)) (lf 3326223))) (node (node (node (lf 9740061023700435124228) (lf 3293529) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8707709974640019669132) (lf 7896161305839299887120) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192781) (lf 1080962874669400116) (lf 62128917192781) (lf 62128917192781)) (lf 62129856897071)) (node (node (lf 11745239183) (lf 900799095143686160) (lf 11745239183) (lf 11745239183)) (node (lf 65424633258007) (lf 131953073193006) (lf 65424633258007) (lf 65424633258007)) (node (lf 53332287348821) (lf 11007123492) (lf 53332287348821) (lf 53332287348821)) (lf 1135041812513849524)) (node (node (lf 963857191810515078) (lf 94568939356204) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 2056371) (lf 16107110512) (lf 2056371) (lf 2056371)) (node (lf 1827031) (lf 130851011411976) (lf 1827031) (lf 1827031)) (lf 14093884496544902398014)) (node (node (lf 127005875314855) (lf 98965710602256) (lf 127005875314855) (lf 127005875314855)) (node (lf 97926681115941660810297348) (lf 9371765736944066543656) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257831) (lf 127554489745446) (lf 15638257831) (lf 15638257831)) (lf 3522845)))) (node (node (node (node (lf 729663413244969092) (lf 3359023) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 10920940896786378440712) (lf 6715371526736136437776) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 44535120437257) (lf 7822230229749414133804) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789388489) (lf 15972810832) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1006739467) (lf 3260777) (lf 1006739467) (lf 1006739467)) (node (lf 1466419) (lf 109961766567966) (lf 1466419) (lf 1466419)) (node (lf 1089988771796639890) (lf 1144024264971583560) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 9372026984762366017710)) (node (node (lf 79724123619464) (lf 12885426211) (lf 79724123619464) (lf 79724123619464)) (node (lf 9076653869361651925158) (lf 123157516910646) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1007709) (lf 15838961772) (lf 1007709) (lf 1007709)) (lf 140204310192311)) (node (node (lf 8191210140077751713934) (lf 900819985864613942) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980091053) (lf 8264925058224903012382) (lf 16980091053) (lf 16980091053)) (node (lf 106994141370981130044981282) (lf 7969732108252646506510) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162371))) (node (node (node (lf 10000375941) (lf 3408193) (lf 10000375941) (lf 10000375941)) (node (lf 1044936279962468488) (lf 783705505100316688) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 119310502109321) (lf 9371756733043346669614) (lf 119310502109321) (lf 119310502109321)) (node (lf 9224444023324234301610) (lf 882806687403638840) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 42334217674757) (lf 3252619) (lf 42334217674757) (lf 42334217674757)) (node (lf 64325255864341) (lf 116559507521576) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311307415701) (lf 1135024762164019286) (lf 119311307415701) (lf 119311307415701)) (lf 1990771)) (node (node (lf 3556941829) (lf 16107044899) (lf 3556941829) (lf 3556941829)) (node (lf 11511308769138242404392) (lf 117661166649416) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 2056403) (lf 1044942876092203076) (lf 2056403) (lf 2056403)) (lf 66528305946681)) (node (node (lf 1368227) (lf 1144024267454660680) (lf 1368227) (lf 1368227)) (node (lf 17114341567) (lf 8265096195010743402526) (lf 17114341567) (lf 17114341567)) (node (lf 7047258149) (lf 7231862349700968775702) (lf 7047258149) (lf 7047258149)) (lf 3383707))) (node (node (node (lf 11208302727) (lf 3490125) (lf 11208302727) (lf 11208302727)) (node (lf 11068532857727317475340) (lf 9297978747454954586128) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100344827939109294114947140) (lf 9371954891426951331886) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 139104396091621)) (node (node (lf 25840603750407) (lf 3383707) (lf 25840603750407) (lf 25840603750407)) (node (lf 9002857885867424759972) (lf 131952938975276) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426781003799) (lf 1130533258238197772) (lf 65426781003799) (lf 65426781003799)) (lf 68727329169461)) (node (node (lf 47832447049751) (lf 1134996726899245086) (lf 47832447049751) (lf 47832447049751)) (node (lf 11585104751533025017898) (lf 14228062292) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 16980386013) (lf 1130538762775740532) (lf 16980386013) (lf 16980386013)) (lf 14020088513050675216444)) (node (node (lf 8412526037914533249156) (lf 131949449314371) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1581247) (lf 6641611585233067819048) (lf 1581247) (lf 1581247)) (node (lf 15369543845) (lf 118758262374436) (lf 15369543845) (lf 15369543845)) (lf 3178773))) (node (node (node (lf 9740205152083120300038) (lf 3490139) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 61026049810447) (lf 9371900831738748370960) (lf 61026049810447) (lf 61026049810447)) (node (lf 53331750363153) (lf 1008906378532192310) (lf 53331750363153) (lf 53331750363153)) (lf 13503521126143666995246)) (node (node (lf 96217938911367) (lf 1080943082922860560) (lf 96217938911367) (lf 96217938911367)) (node (lf 93696104730989123407855638) (lf 100067638165556) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287332425) (lf 11141341222) (lf 53332287332425) (lf 53332287332425)) (lf 69827109511283)) (node (node (lf 7896026205551422750854) (lf 1135001675037114412) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9224227824150015983770) (lf 17046683768) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1826975) (lf 81373255860236) (lf 1826975) (lf 1826975)) (lf 9408965512754617893054)) (node (node (lf 6715398561535624495238) (lf 9664299024) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 125908377182341) (lf 9371846801737359360040) (lf 125908377182341) (lf 125908377182341)) (node (lf 2023655) (lf 135251071254566) (lf 2023655) (lf 2023655)) (lf 3490079))))))
set_option maxRecDepth 524288 in
private def p31654 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b142ed85b49ec712941fb4f618a36102c28a4f058bb612f47824f5f805201f27aec03f1e413d6e17c88bc8337066c7a14f5980fa1f1e44187c6864b17fc030841686470c8c1b583249eaf173c3164efb836a3bea7aac6f3055619b245ec1b711793d4e01d8061012d3d460bd8179001e03d40494f4f901e1f4e45f87d29e9b13a420b4f4b801e002c0ba4ebb801605da45ec5e900b207b2173c8ab0fd50b8e173836305c51bde732819482fb01b475d417982fa00540bc4335866a1bda388c5e70b761b04307889b119622f438846fb875215a43fe46f7961e0cec5804671825a052a336c6fb0b4a1bda2d1c6710b4619b27a4c74d0aae02e477b865304c23d1e46b881b9166206a40ec849103912d625a85469e8b1b142ed86f48613059c09982e506950c16184830506fd081e1e183c7040d3cf654e8a9906562a6a729c3c10639393e2d9801e9c9b393c79e8e531c993d0e09681769e83168479fc5a30d3d3cf67278e429ca71cfc7294f3b893a151a0e4c1b5005a09640e44e4f9e76393c39e8e409e771d0439d8e469e7304b40a84f378142041a79ac0a101993cce3aa87530f311cae36286f88e4f1c9c2d5872a8d47387470f86a31c353cc63b28f289e5f06fc796c601040d3cae1dd8ec49e53388470d873b1c313c9e474883986be212441c4829918e20a2792c7090e0a2c9a791c27104f2092c0654f218142032a78fc1850195395624a86d0916f233445b47399caa1ce278ec1c10496007a78dc77b0d3d3c6617781ec9e2f005c2da48b9915622e278ac2a706fd3c4e0df85fd0b693c460f68f0f9cea1f02529cf0f14a61b645274f0f8db61b7453e4f0d919a1f0a785ce7511353c2612482929e0f12ac46a8869918e21a2782c43f007a101a781c5b50eae1b2c2a348d18be218a23dac8d10f6a221c2c44f01870a0f52462c8d50e8a1ede3db88c48ebb15343ae43f587ce0fd277fc1b503911d763a6875c8d8f1d5c3634efd87ce16f420e83f48d8f1b1c2a34efb857616fc01881ca905716f42108614867b0cf440588cb1055029e12480a7020d034e096814c819f033c00680d28ffb1ff42c4428d874e0a3277cc6eb0dca16d277bc3910ca61d82438c58b0ffb0f5c0a9c88d111e21120a7c4e510e21ff204dc14f001e054a04cc09b0016026277ac04708051e963e187a380121e943d14eed8b161de4771ce6311091ce67128e090e7238d272ace551c0e1cdc7164e558e821cd47084e5187921dfa724c5d1080118ae2e982270c55388e0df830b045608123f2c5bf03910136026811100a2371a3d7c7af0fc920b62738416898712cc26185468f570c6c77247a1905620b43d087ab117a227c2ccc7130b321852026c11100a601346f94007800e00047714875855e0dfa284c2a7063d0a361c383d680e701cc7208e430e6a3922039c0731c9a1ce472a40738e821cdc72840718f5621d4284404d8222013c6d581991a263454084804d00e23b0408383170622029c1bf83e3035101c6088804f1b5606646898d1500e20424144828d00e60c2c18d81ef06223814711837f1dda0f8c2ca81ae9ddb386439c8ac680e70444039804f009a3bb2779c12d02f51dfe3aa877e9de322ac4164eef837a012400f4eed821234546d58d1303320a24146817d1da60dfc776839703513bb620580b515a93bae124826e8fc323343f044ef89de151a774c5df00921012429c88310a53b9e0cc81750032041a759c7371d65200e46688029dcb1b143944809825e0dfa3d9c7b3101102ae0c280aa9dc716f430a8eb107ed3b8645588749dbf17ec30182949d97073c00f47f99d961fe276ec67305311efe3fc87bf110a162a76dc5d90cd53b663aa82070bfa18043bf4ed78c02081276ac1bf040d3b4e09981749da304b40ba4ecf8d3a3b3608282989d97237c4424ec9839e09ba763c1051d8b092414c4ec39d6e162a760c1bf0c06081a3e6c8bf0f991f8e45587e2914f22fc4534ebf8d8a1bca75ec8cd10993aee301820490db237c4364eb98fde221a75bce6d110d21ce447887290e31edc4384eb590a6220c4034825872e3a8a3f8c825118e1fc2759c007000216f41fa86151d632134466889c9d5f18347184ead8db60e343af4eab915a1aba754c249052918c62e786f50b56189a25bc4b70a8d18be31785a10c6123763dd88d8916302b43208ea2915b237446f88ac8f731ee44584e89871e3a22753ce63119d3a7e1c58e9e9d4b07040e1837e9d47092413a4ea18c1a1ac273dc74d1cf53a7e3a6855b0db61d7a74ec3a51cf93a6e41f87ef91a61fba74cce8107a53a5e0e68e95873609ba749c4f9091612b2748c48b09c93a3e1628e849d1b04e436984ce9d1719341304e898ab619343b04e87854e3a16124839b06fd3a0e2ad818a9d0339b441f4e7f8e1239f615082fe9cf7156c3af4e798b9e189a73bc5db080d39d6465880a9ce7396c1ec4e7191d2211e1e987bd8f7a211a410c8b31041207e46f881e9cdf124c2674e6d91a62342735c3a907ae065c734c83d1ccf237c3fc4e6591ce1ffe44787fe9cc7237c46e4e61815a09d272fc39b04e139761eb8e5b91ba237c41e47f5874e1f661c283d7016a21140c687bb8f761fd21edc0b5031a044c3f788d30fb10f661ed835307b139662a783850315163e2b483a9032916362c7851d0b19395e31f83790a8d) (ReplayFast.packedGroup 6 0x3fbc6f34d999b7e37b413c8dea9b2308e4043808d0412106421c84351fee36546cc8d9f1b3a17a42de8fbb1b2204b477982e9068a07b40a884a1000d3fde1048dd11bbe376c2f480570b7a3eec0f68ff585d236f47798db09fe705643d14ff185e2137458e4fef8d8a3eca7f6c00709423dd27f5c849094a214475e8ee1113a142c24186169e93051c09b4ef78b761cf430a4c4d805e3bda2e3c5c707ed2cfe25f8406864b3d2462683251b7a2cfc7b98fe99bbe13746f44fe78afe0f0c0cf47a78f4e038a756c03d1d593d267b98f489fcb0a9c16f4f499bba01844698f489fc702940654fe18d72189a7efc5f31f393a267448dd88f4f1f4c3d3461990c2213a30bc6190b2e185a73bc09f0f4513262648e769fbb01844694fd58b02067a7dec7ad10253d3e22c83f4989b01744698c4c9d173ef40704c4d9bba3a2c007803d006e3d3c02e88df1ea205dc0bd83c30536366c6e88de51bb63604140845918993f3e0868d809f9b3ac47d34e8b80ba024c04b811d0412042420b88df1ea2178c6cd8dd11bca360402b8e8a833704b40cd801f1f8711342374fa78b7a184a7a8c5fb082d3d3e6f0841d1bb53d266ef84271bc13c462e686269def116477e4ee78bae101276cc44d003d3ab62e884049d3b1ad43134e8b813e0a040718f4f03d53a266f082131ba1395e2fe82028fc71f8c00448df8c06105a469c5f5082d0c260968308919710d47ea48c780c63d42460c2111e211e862f387a087b70e3c1ed48bf807e3f32262c5f909890cf6029833c91670e447a447118e5e1c42455c0631dcd22960df8ed891331d6472b489787223a2a44ac0691f85223e0298fa6866b0f3c19a47e5836a1f92446c74d1ded1d8e3a68762839706d40e543f187ce0fc21f9c3e707e50fe61f383f891070cac74e41eb836e07aa0f4c1b703d11dd63a787748eef1d3c3bb47738e9e1dca440c74d1d1121fe3a68eac8ebf1d343af47618e9a1d823bcc74f0ef121262108fce8fef21243fb47dd90921f7241bc88f106d217e447888c9077223c42f47b190761ec23ebc83b0fad1f2641d87c89067220c41947ad91061eb243bc88310ed1f5644187d490bb22cc42e48599166216240bc8b3102d1f6e45987da90af231c42b483591a620d23d4c8d30f51216e469885a8c6b237c31a486391be218a413c8df104d21f645588c090c322fc430479f91961e7a31ac8a50c69167e44c859e90f7225c2cf4879912a167a294c8810a51219643e852890c721e4294483790fe14a241ac87b0a51124643284909067218c248435f906e0d7a411c83506bd1ea6419835e854b208c15240098f5200223d3c7a700111e7e3cf80088f5b1eb400447b18f6200227b6c7650baa3db2103c1bf040d39563ab8e54839317140e44efb84323bea315c5f70c5504de0c181368da31d5c36842538382094a101c1bf040508060df820083bf06f40ef41dd837a07720ffc1bf03fd18fe3ac863e8567070c159419f8302067a3b7c7530edd39ee1c98e7a9daf01a476b4e518afa39427d6c5ff1f59388e0348e229d8301b47604fdb86e60db418f4fd9898e034a7dec7cf10953eee2108fbc84f317fc1878ee483db17a40db8fbb03d909ce139836504f13f5e297846e9fab00f42ed84049fa71a3c35e4f6388423d8a7e8c09f01c53f3e0198f629f9b052c00c80c89f97179c7dd8f5a9f9310e427383249f1b175c7c64e8787823a1a7e1c12d1f853f1e02f82291f05205641d88149f8b1dec3934f8f84263e3a7e1c31b02f53ece2fc8fb29e173c2c3094fc18bf21dec2624fbf8c6e16d27dec03310563ac47b14fbb9e16185276bc1bf06363b5a7c1c1bf1f05219e46988669efb176c7be876509423d1415a81449ec70f9c2de8f629f733a6c1e84fb78d8e151c09a849e898b3dbc39144b5898a12d22ccc5e70b310fde1f383f69f6b06dc0f64f8f836e17a47c74fb38ef61c8a796c10b00f5230e03481bf06363cb2451c5d51ef9166645188c30b3105f60df817c9f63009403e48bd81fa007a28bc4bf0a2d05f6185817c9017232c40588bc9f0718047c14e518d3a39427a6c06b1e9912c625885469f5f11ac2a34fad80d613c420b4eed8ace3bb27d5c4ff16bd3ea61dc83209f4f0afc399833d84220bbc19e80808f9f232c3e748a9917e22a27d2c039012d3e8e08d80929f4303dc04c483191be20c41af47eb8fd622ac3e24f858bea3e127cfc123094a00cc0a247138d821cc43894f9d8d8a1c8a7cdc5cd0c6e1ad43354f998072024a7cbc1bf02f93e56260851a89ab00e404844d189a214b426a4f93806e04740484f91806e047404947e791961f9a7c7c2ed03d93e3602184049f170c3c1a742c785a20b1c1bf4081836e020232bc6330cad3d362fa84371e993e262e680431f0f10cc2024f858ba23e12466c5770a8d20b62f9843710590c6601f80ca86270c4c18c837e91272334449859e840b06fc1024f198bea10cc2e8862c8bdf213403c40818bde3c6203fc07f000202027c2c4330c4d3e0e18682049f030f9c01483f69eff3dac3334f7d8d8a1d943794f7b8fde1fea786c25106fd2136786884c9ef300a47b44f77898e1d9c3794e238bee388a788c1b705da3c4403f4f75807e034a7b9c5950a313dc611e8aba9edf16bc34f4f6d8cd23dae2d786f29ed30f9c2e384a307ed3d9e24984f29ecb)) (q (ReplayFast.packedGroup 6 0x92407b869d20e141ce124907187920a62837c6790ef141b6062801ea0d7073411b5069888e218a833c60d1c1141962eb8406a0c73a643af50618dfa0554191505f8ade40621e9c3d310773a043b0445f9076117a82ec60d0e8d416e0f082fca0b317f410050579cc61de282ac2ad20a7125c09b5051841a37da077c0ef052521ae3fb886a91931ef4464504f8e0a1dda826c5d903bd412e30686b2a0930e4c2ad86410ec1411e0e69043208b1d941385043839a0b7a820c4110b6940fe36982e0a07b078c17e503b8666382281cc13905c540de032801ea06b236442f8584a06708bc6d050318e0e0bfa755ceab0ef140be42d8462a05b13ec2c6502b876e1ddc7328196a0531b1c37c4cbb8e0e1c3c65d4f7b9ef6062a813c8e11cda21fa812c37304e1408e2a986d90ebd408636c8e7aa03f3a9c3af4869891220d2255c869095540761dd8298895f12bc2a3501b8e1e1dda80cc3b1202f1c1c3bb5015854220c2230c46110ba1fca439c87311cd20ee41d88d8a027235c42e846287db0fb422f501184de0934333500f899640360238ee6a017175437a85af0ccd40260aa86fd0641401e0f782929fbb10ec7ee5005806a3e7c75a8f68896f019425b4f638b7e009c3e187c1100639d43f281cb0f420e241228822809b013403e48238bd2014c3d08fb505420eb41438821104521360128fb1109a3d8a2e3c4a90b8d12c603284b0a00717a43a0882aa003102c0bd4fff808207727fec041023d3fee1bf86c98d920aca7fcc2031d0e08127fbc069061608127fac0450bba0b6c0ef4fed8086100a59fc431167d3fae2ef804908113fa67b084449fc3094c1bf4fd9804e01f2796c023009e3cb2026c04d00fd3f3e274843111bd132602384c89f0f17447c34faf88ce3eba7e6c1191e693e7e15e8f9e9f6f172c1fa4e578bda008c0858e569f3f17240e54f4f8b963d3a778c2a706413ac62f68053021e395e140807b1e1e07aa6f7c60304051f2e3cf87cb018537a608d80989bcb0fd475886129bb700cc15d81ca9b7b17740ef4da18076025a6cec39b1d45366e02f8096950b174c0ee48cd8926233245fc0350b9622fc15d88550f66072a45fc4a507ed22de01d8da0913f00dc04948778be23f82430c5cb1dfe3ad41fb482f8bbe077a405c5df03b9202601983e702461f8c7cf47cf807602423d0c5e9042a07aa1f9c03307e5142e30180f7040512ee5408a8509ee29ea25bc2910bfa3b52258c2911cad121e7e68c4c890b12ec2584325856a026a071cd9b01c610ec19244698c723fda1a0c589106a221a13cc2a705b9039e300820281c70c9421c80e704f2017c301822904063e5c19284351bba3e4c20c8fcf01c63782103c2af1ca9039e13c80e71f2e017c3018203064a10d41038109023a378413c832508323774071c3c104f6376c67c8cf71b02027c62684591096213c3e7886101ca038c2428487031e01542c186a71b7a06b46f2831107c60a2c1bf420781ce0c9421a8206867f09442da420784f2017c6ee8f931f9e37746ed8d8108b227fa0cdc5350a7a11ba073c27901ce377c7fa8de081cf0c94047808d04f2017c21a84191bbe08243018ddd01ce04d45048fcf1bc2376c6ec8cf919ee36f47f58db1035606a42c18573079e3f8c237819b0dfa081c19f834105d20ad476a88bf02960a3c14583971011081e4178ef110ee227c2858617094636720cdcde91fd20bc43d0833e826b081c1f040e7841206fc6ee80e71f9e37846ed8cf919ee16f40cd846508d204d46f485e71f7620ac6d8889d025a12dc7ba88b71bce052c25086c1056a1b8a0cdc19b1bca36c42f28fba81cf08243018ddd01ce04d44058de0896f3f6425b8fb6901706fc4058f43025a063c00f809d1bb637a42f3882b113a226c75e87cf189a03847f68d80826b180c23484650636230c0bd828f05161a740c18133026a1cb43ab837f0a8e0f8c2c981b09017376c7fc85e71bd1039e0df819b1bc237746f78ed502f605e413d83c7053200640c78249019a376c405884b0f9e0396073800301c937be104831b1bb63fe42f285e71bdd3fe67dd8db087c315fc0cf42d385a60f841a8463d8c7a3fde05182529feb1d0439a8dd91f8e37a27c7ceb10c1d09e613c8d9a9d172ddc27d8b669bdb00dc7c980130195368e1f281b084f3374413c83251bba106421c843b00c210d47c98ddf1f9e015c6f08ddb1b0217a46268459109e21846d187350e7636742434da388b23784626884f1d7a2274430882b1d120f946d184851bd7063c6ebc583035937562f885cd0d6a18a26e9c4571df9186630c848687e712941f94dbf878a0dfa6ddc5830355368e04f8e8b1899368602e80909b3f1fbc72c4d998b721aa43074d9180b23e3a405c84910150b6616c84ca9afb218c3f6480b989a35f213cc325087637846ee832504f2364420c8439086a37446ef82090e6a1cec6ce85e91bb637a46f38fa70bfe3b9444d82e9101536461048419087210d46cd8dd100aa17a46ef8ddb0b7a20ac7e581ed113637a41748e7503d60a047e28de484f33774192823904f236426cac4fb140509e60438209083210e421a8dbb1b3236546cf87350e76368c13c8da09b7736ec6e987350e76375c13c8dd49b33377c2f480570e6a1cec6cc85bd1b3a184c44e889b1d7a39d44248ff51f6936763538de51bd2) (ReplayFast.packedGroup 6 0xc9468547cd905a01ea25fc5bd0b7e343c0248cf6864b1f0c4018ebd00421f3469584bf0fd6343c192804519d2171c69386c505ae1be2192c02119ee0c9402547eb804201240238cf719d2072c15a82c10e56349a25fc8031d7a008425083f71a1e012467b84bf03951f363e388a10f863af401085e70c261854350872f1a4e1f3425084bd07ee343a3e6c76506f20d9c7b6866d03ae09ba3d9c7c310063af42438d0f189a344a243c049008e33dc77d8ce882ff060c0c0805300a233fc6768fcf09d205fc18d8d0f1a260c2c69584591a16179c7594443880e008403b8d1b19b2000c1bc8367030216dc2eb85d90baa343c1378cf71a4e121c3f58cc9009610943e684a107ee21543e487b31f3e342c416807b00a60144221482d8222344a402c05300a233fc0be8cec8f9b346c664842519ee1f344038325864a072a3e6c8530f991fae6938cf71a1e0d9c29983750a8200e467484d305ca12a41608bef183e022405a8a4e890f33dc6878d2706ce14cc1ba85410436332401c8ce909a60b9425482c1160d101e2038d16887f060c0c28e4e880f01dc68d8cd900060de40c18367030a344c00f81bd037e169c2d8826f19ee33fc01685bf0bd2083c243843f080e184c44e8803039612fc2189064897f12fc25e8ce90582349a203c1bd19ee169c1b38375083210ac2038cc9097e12f47e48ce905ca349c69582c10e5e265221fc00300ee346c0c28183003e169c2d8836706f206f413781bf19fe17a467b820f090e0dd435086690eca349c21f84190c16101c25f8ce905ca0b044ca443f9a26346c35381bd19ee06fc67f820f19b200b4663843f199208ec088805311e601ec08f80d51ec510fe68d81bd19ee06fc67f820f030210fc4b382390b2a0f940d644879a263364687841d090e1a8433540778306061403b801f06ce0de40de826f0b62000c2e686bb0cd51f367a78d1280ef01dc10480030bea0fce2e681c98d7618a2061c5a90cdd01de00185cd06f20d9c0e486b50c6e01dc664803b04de19aa03bc1c90006173431b86b500ee030c0378d171a1e336429985411a2611643f5866b19d2012c26681cf094a30020e4c0771a2e030c687802119b2072466484231a2611643f58ce90f9a0fca3f5c4230042011467b8f4f0f9b21543e4804c888733b47688cfe8393030c68780771a2e00e467484a50a8214cc266803b19b2344c22c81c9180101de2fa80c31a1e008466c8077007201146648cf71a26044420f8f4f10aa3d343e48ced00a201ea21ec6370cd501de67480210006173466c843d007633246898111086e18b403b822719fd10f606180030b9a012c22186270d76000a0e4ccf719d20de41b3836f06ea06140c08089045a08d414a8d0b05ba041c15d8ce3021a2932061c0c3000501de0298f4d11a620b467684d71a56048c03b82f90fd6058a061c4330bea173435d862680070de41b3827512ee347c66c90df1a1e012401e8cf71992388c00182090436083468d8cff0ba210f42fb862c80070d9c1bc827512ee347c66c90df1a1e388c0248cf704b200f466480210392201440387cd0f8e307468d8d1308b6044421580c3000601ea60ec049008e10f466c8d1f19ee0964674836706f209d41ba8d131c92116c25e8d2705ca0b0460e4e23807a332468b8e230852344a711c03d1992345c0248cf704b2008429d854121ca082410d8217041a346c6858cff1f06388c69584f321c633b2872d0e50391437e66c8d1f12ee170c22e90df04b233dc01d8cc9004243ac1fa88550f9243a401d8cc90042082402650eb883e344a874c0b500f227fc029804f19fe142c67150df99b2347c1b3837904ea437a613c0b7184d01de0288076a1cf12f417250e5900e1f1c02650e389ba2b6a870c5692161437e22e8ad6a1bb17dc1014d39885634e286dc4e7064125de1b3837904ea347c66c90db19ee09644bb845b1a25436e0c18185037a007a86cc3a907a925de0c1818512ee007a86bc435086608ea86ac08f0475434e060818ca1a313fc2808a6aa19f175c2ea84ca87a715341e950cd874a0bec865c3d51052210231dc7590c76151a864c1c1037e0a4a863c16902de007a862c5670e9e153c41a50c38926143c26650c1849e0a6232cc65f0cb216d285fc6e70dda16d285ec567202e3b8c2c450bb8a9e42ba80bc3b1202d42e62a790af1d72162285bc54f215e3ae42c550b58b1a044c3eec7dd112142ce29e853709e542c60cb82638ff2162212fc26306ae097a857c38f016a0632856c3bd07961e6a787cf0f1f690a6e34e829785360db414b50ab81ee1a3c14c488d8a9640d444650a983de0c8a853c6fd063d429672d877699271b6c36e8c928403180410050a38a9a21fa850c2451165427e24d8136a13b01940ff509b9f5a237c18f50998cf2425e1db856f0ef142563068748a1271134055503f827240fa7b7c5ab1edd42462ab87609e4f1d3c38382a11e4e1dda768c30b00d23b4276ec0d51db9423e33c8774a11b207c14350178ace405a845c24504c142262ab888ca10f07c400f50858d1e03dc2375083891613e427250818c821dba83fc44d01d602aa83ec76504e541ee0fd8e528f5b1eb443d50798e2e1c7483bc6610cb616d2827c56b209d41d61d58776a05f236c8104eab871a1b7c3af48af9d561abc291902f115d41b6063906ca0e3))) (q (q (ReplayFast.packedGroup 6 0x3e3a3e9c05d1de51f366b18daf042a36923e1c183030a259a2e5c4e70e4d0b062ea8f7e83d7179c397861483930b040e540879e1607aa011c0231992021c03087cc810f1f8c0438f1f0005021e2e587e30392021c4f88f1f05b1172e3f1844380c2024a03bc5cb006a01da0f4c06703d101de1fa8eb51dfd008e0118419100e019c67187e10e5633fc02980770392347c2218d2310560a0440787d30f860b647e88cd88f873e248758d0e8047201c0338ce30fc21cac67f805300ee072468f80231a2e10dc2218d231cae33644bb8eb11a25008e403806719c61f84395806b19da33fc02981b700de07240c0882d05b2336403f8023013e1f0c08f8413081e299c50988f71fe520b640387e10e56019c67f805300ee17d468f81c912ee3e2403e8d0f0f861f0475e8e751ed220ac6938d230d6a103c73c48078fc21cac67f805300ee072468f8183030a000c00f89771f1206f46878cf70b9643ac03e87c31006293477f47e18016000c0218d0f21d6002c001803f19d2010467b80431a1e008403b81c91a3e20b44038d0b117e1f8468b80511e9a33b2416c00b0006008403b81c91a3e33fc689882d1a463ac45278ce2905b17d41bc836f105a11b414948078bee08ac1f947e18fc23d644034a4f823207a2416c0110b9a18dc35a85b5105a199a3f0c5cb1bb512fe0a189f680ef01bc68f87e1097e10647c68077097e1f8468f84191f1a34fc20f8d48897f12fc68d4967837a010400f44bf9a261f845e9896700862fbc020803f039233dc68784bf19d2293c671804f00f61f0c75e880307ee050c0e54a4f823207245274bef839204240878d0f19c6293e2368d230bca1a9c7d3889d1006293c06749678e562f4c3f081c9030a034478f82550212259c3f288070f8e01ec029804f023233824b3cd1f030a259a5e9c7e112ee347a527c1c91a3e095413687e519ed25de0c28976949b095406849778042009c4b3ccf704da0342416c82d06ea15043b286d0909316f41fa482d8c6e1dec35b869e905717b40f5828119c51f861b7800300ce0de4036829300d6005c0e48d1f19fe338c68d8cd919da344c2f4802308563ac47968d230f861f043e386370bf63af473a88a1189a3d6c6878d2b1eca349c2dd86130d423c6a243cec30ec1072668f820903921f84243882b0fd601b4001482b9a36086c67b47e18fc233220e4c5f503911fae02087ea8393173410481c8902b33fc67b820d1991201638f83268fd7176413681dc8fc31f843f1c00b006e000a3f0c061041202443e6c11d00051ece1bc8367030a032c067804104e11cae0c18185037e01b400f41ed83da02d45e945ef8ade065a2dcc5b9042a184a2ccc55b07261d8229dce6907a912960368dee890f33fc10a8d1a888717342f88e9c887b1f8c0a24325830206aa16cc00319b20b64671810d1a250b6602d882d199107b651280c1143507a61bc836f030a0604083846d052905fe2b7902a80ef01dc2128d3880ef334420e8ccc80e3011c338404d830601140a6402d8c6e3c4a001c00319b201dc68d817f00e2342c0168cc900460874216804d0f861f1c75e880311421d040f48d0f0b7a3da4801882b080e349c67f85e30bca34ac2ea86c5037e3efc69141e983060614777848719ee007c2df81bf0c2a17a467f402d80ee346c0bf80711a161d0466c837906ce110c0f481bd037e09bc67b8cff047200b42df82190bd2259c30a8963113a030475e83f5086a343a0f4c0771a3605fc0388d0b088607a40c18185003d07a601e803b0072343c67b8ce9043222fa038c17f00ee346c0c1818100e205dc0ba82e906160c3c67f8d2b03d214ec21e84bf0e6a07b42038053113a332475e832483d334ac39a85e909ae060c0c281810886007c0de8cf70b7e083c0f6859900a6015c40a8cc919c607a413d811b020d01c60bf8183030a01c416c85ef003e06fc67f42d989ea060c2998541030a343c16c8ce9099a1294497801e85b3060c2998541029a0b640a545ef80ee346c0f0817f00e2110c66c837903060d9c0c28eef003e09bc67b820f124a242c48380b50476023c4774443884e344a038cced02fe01dc68d8cd9000601c467f84430a7710b42108cc9007a343a221c43d0bd212fc66c837906ce110c695853b0c261854350873b1a4e175436287650dea0b5c13785a28a77008444e88a11d7a1f1c192804d1991110e39a8fca887b083c10a8cf700763322038cced1a3610f401e80391f8e0c946878ce91a56214421084a50e6a1374038443d9a3612fc0108ced09ea14ec2a08cc9085a10f4687844309e6111446f44439f060824111804d19ee1f0c75e88031ed20fdc0e58d2709420ad42ea872a887b014421684bf004201240238cf719d2086c0918fb10f861f1c3f088031142072c1608d27080e3df469544078bce1cd430a4325807a00e4687884919d105fe0bf8407004201dc68d8cd9087a0c94664443d82fe082422184071a2e01dc68d80030a8a0de41b3853b06de00ec21c826f19ee083c67f86030132080c7d090ab087a11ba192c2090306061410d821d19ee342c77788051a1e10946898c4d022217ba0bfc0771a36101c0bf8325199210ac6894325807a343c20e8d1282ff101c66c817f007a343c6898459157a023459d417f80ee346c20384bf0886008468b8cd9000633240bf87cd0f66) (ReplayFast.packedGroup 6 0x8446b182811aed4456153831d0302059c0b8816d07360a9c88e831f16e224ec5b28d0b11c2460c5ba87551efa0dfc88a81d91e3a0b7c01f85d504e54686314919f8be61dfa6d3cda51ac608446d34f37814e3cdc13a519d95ea2c7c8ca8ac2a3371c1c0bf519983c60ccc6f851978fde284a8cac1e3230237c28c9c39b09aa3e4c04881d705ba0dcc13751918af61c9a8c7c1d90b9e0b7a8c6c60100ca080a8c5c13905b946262f98724a05f0e4c74187f7205d461e00681068903120430586b0893f127c2a351858ada0edc67b815f0ded45961d99164a3070ed4827518186662dc28a7c39b00ba02440eb914ea2ff07fc84e806907c145f602e817aa2f745845985179806e09ba8bbc1050525399612482931d5203543398e650bdd45d60ec8a4ea2e7017402d819ea2e3017c102516f84923b343ca516d8eae42328b5cd871ae6042c6d651698eae16d28b3c1051e55459633c90031ccb399484b51638e0e1dd28b0c3cf22a53d3e7a788daa2bf15ac600515d84923b328adc3c71d093a463308e909d9b0f1c76651598d7235d28abc55708b61d828aac00b03fd454e08481b0a2a33a0c73d90df8272437a8a7c03905b945368a5817a896f16041e584b6a2970aa409682dca2930dcc1725147870e1d7a8a2c71f0efd450e345877ea1fb43f45b84ecd8d1e3b325dfcb9119da2efa8a0c1fd1ca542062999081004544fe3ba87370d61423e383908e84fb09f43ba513d8aee237a761c39b1d860b7289dc1cd04e544e623d8ca6a26f1dbc85f913584a2439231fc44b0d2218fa141ce6701b60a0c2928196a26743fc415513187921a6414a86011f1143e6056818c996b30cc6768cb4896f43e425b8f88a25f1d94171512d870a20aa895c67322531bf47c451278086133266cc36b06e63362892c6f71a1d402668790090329448e0e282e2a243070c8714edda12e3b742f74e3f88ba38fa88fc0ad12cd43a634e90e8a23b1d64126837e8507399c40f82831061400e2b7900285eb0bd4142511b8ce61af288cc64d048a097288bc37305c144561cd837f05ba075c78e50fb820243ea1aec55b0ec10bf614f883084fb0d7413e82fc917b0ecc0cb4103820622f2889c18305523a1207fc55b0726442c0c540f981fe03e2888c71f0641443e6d3909d1be1443606d83b31eb1442e46e8e7a9e37206c3f945378a6e3c6a884c1d71e4112d625a82e0a20f01a410147f58ab61fd2882c6f305c1440e5b88331163d44061b98294a1ff3a6c1eb50fd86762b0a164c39b06e60b2413750fb81f6007a87cc8c3114a019440744b7896e2294034819ea1ef078c6f850f584860dfa879c37306ca0de419f50f186e60d9416f40f981f2007a877c89505c143b615586d0a1d70b7c170804503b943a61e48ec6a1cb112c31f50e38552007a846c39b1d0a3a9415585b485e742343f6428385060bcc0c848f78722156c47b8eeca1bf1b4c1724f7d8e3a3df2869c24f003d42460f880ff052d41e614a903f053141be2ff8728a0cb093c14e50438086111219fcea5067e0dfa81fc065040940de74d83d8a0571a2c2be83c520f21dfa80dc1cd0475401e155837ea007036c0cb4ff387f61bc42f04fd585560b927e7cec305c93f2e1bf8ea5049a16d27c7c39b1f1d3f1e03488a49f7f010c2044fb7803205ea365c6cb0b693ec602d880e9f4f017c0ff4e8f84920e6c0118e8f04dd3e861ae82849f3f075c1394f8f84e20b16162837e9f1316041e5877e9eff1a642da4f7d8e2e16d27bcc6730d613db624a84ca9ec702e40894f5d874a3a627acc56d032d22ce1c390891166236c1ac8f4f8f7a0f5a796c3c306fd3c7e0e68bd305b93c6e126863e9e17057c2b681949df70e6c0e68bd305c93bce32590909ddf07541204eed8ab642ba768c8810ab623748574ec386e609da75ac63906fd3ace34086870b693ab622388349d5707341204e9d8aee11ba748c39b03b2395e12482708d071a0c34485b49c9f1d3c77647e1885a1f822dcc5e90b710f4e1c383d2909b108442648c180a62302600c3b520dd17262b28c0083d716ec0f541c98b920722711c213200537be1cd904290c300fc7f1450b80da142a3a8c03510c118d63a8863490670fac419449187d61242152c1bb0549376e1c78d229a1f15bc6874cf7876233da509c3931425352601a8fb69a7f154c75545c78066171a59fc047167d338e2bf8ce2901701244054d3988823ab246fc06d11bd34ae1db8e671cc615bc68781950dfa05542794d278a9611dc2c54d238ab2434a68fc55907aa3a6c8694d1b9dd23e341374d1791b61ef41464d0f876e1dda685c3930ab61fbc736818b207e39ea67fc1ef1ca533de2b5901a99db15548574ce98ade399c731819505e21dda415c5591055338e1e38105033d33862b3858899b30aa45334cd18afa0f2c07a877f1f5a203a666c5650a9e1622664c1711fcd053e0a7819485eb398c3ba82f5106110f604f802b0879331e2b4874f0b163bb444286731cce3cac06a8196983f162460ecee30eed300627b8e9097df0f048034bd386e60d8c0e6827094cf0a5414c80a1206d293e1cd902505bd29361c390229427156c0c6497788f6044a4b3c18d11ef1fdc46d8760917f0194797482d8f7e065a415c0b70319203e1e58fd4900f088c7c147e382323d723d0c0530f411f862de8f790e76)) (q (ReplayFast.packedGroup 6 0xf2c0b89110a013124c26984cf0a1e3e327ffc87309c13ea672d8f2d87060f5a6a4c2e1191233b636386f2998706f40e182de996f11bc2259040996b32247ff82dc996315bc1db8e671cc64022644c2dd0bba0b8262bc3c3063d2e46225846e8f5b01ac0bd451f854e3cb2141c2df0bb243aa0f3c2390482017c76a4187a2a6079c1ce82830f5a2bd43c28b9f071e02d4122818718ae0a7c1538b9110621d3c28f8cc3215e1fcc40d908b0c9e32c2642d0f518ad31167318d0e8f5b1e3c0f342fd9e36098217ac3b5103e0bd212dc3ab07ad079e08481b116e62bd412d839505062e7c05a824505fa0a9c62b41e583ce07943d6425b990a2dca0c3c38f0fda20640c38c4504b5315e1c782df05c2071409c8c56990b2bd41ca82830e9a0e4c5cf80b5048a3bb43f687f31036096c0e282df053e0a9c41887891721317e0a390fa84fb0eb4731882704fa20c262ec14705c10bf612280b5071e1d3477687ed0fe6206c12d8897038a321416f83ad05f9315e8a78186988b04e48914c178af6067a141c28322a50bce7408e7a85070a0c3c28bc485072f1414186ef098a2bd460b8add0f1e0bca61ac4571a9130ce1da8679050d0bce1228b5b16ea2dbc67683b50cf20bca60bc4c501aa2b743c78b5b16ea2dc45b78ced0fda398c833915f163e33245b24bc78c161aca5e2cb9f17871b4c5dfd10b16e52ebe2ff8724973f131456e4b91875a0ed4644428397222e7c12286ef098a423c3c78283054e0ee45d78bc7177e2f0c3f686791cc6207c142877503c2429a5d7c0db048a0e3c05a8baf198632dc2aa8ced07b61fb43f9881f10360a1c3528260975f400c3fd87ef22ca32d2141d08f05062f145e38bbf17862ebc3f68e6320cd0a0e122838f05061fb46768cb522ca32da141ce670506400c6444b9f97221bbc62b878519da1fb47318e6718ba2e7c62f856f076e06540aa8d0f0dfa1c1c62282a71f512e462628b91182e1e3c61991650f0a30d28bfc7bb11cd1e963d2807ca217442c776514f9e36096a887c1e30666443a87ec2191bed1d8e3fb8762a11f0ecc1da8bc68153150c054844b1fc1414629f8531099937862f8919e9ba300fc791414f8e12122c2b6814e915f11ec1da8679115d35a634891ae8437086c6f090511ae9086e6b48215043637427e0c16d02ce3c7271ec373059609c263fd0fd166113168a98fc1073613141a481cd18fe0eec12490471d2e09c415586650eca0b8c3f18d77853200b41494c7f87363f042628349039a04248478c7f054e37bc16e90470dde1b9c3768765038209341398f7522ee07dc2da4c7f9f820e6c26283490212423c3c281cd0f1e1d4c1928ea51c7a199432e87651bde43c417182ab1d2e00fc18c80130b6a453c6bb8f2f22fe31146448c8518fe19e423d8e1e9c7b3f043a9839b021213148478349064a3a943c281cd0f1e2f4c527827305ba447437786e70dda00fc0a680150b6a453c6bb8f2f0bee45fc6228c89190a321c33c8e0d1c7a1cdc718517f96de2bd45ba8b710e0e19e471e514f847208dc30e8092a11f0ef40d54f8f8ea60e6c7c782710a660b5c3b75067875a423a262c3e5098935a66b4820f1ad540ee2048feb008609ba262cfc10ea6042426283251d0e40ec56142ff85fe0554671503b9f820e6c26283bb0f0a1e3c12487530212453c0e182ab2076467483382910bfa081403491ad033e00b4295917f04e1419e1cd83bb0ea6444c12490671e5545fe155839b03b20b2c016876ea077092414981052075419e07c81d704de09c43f1912ea0770924754917f230240ec7328cc520ce330a8c7c39b03ae45e28c0c39b11a237540ec8270a2ff45fc7328bc506662eba8bfccc5066632228a7c249073604241bf8eaf80460b643d9c6410f6513167e08785098a2b0a6fdc0150299369e8c08b1e898b3f041cd919d03020ef43c7917f054e447457a84c5231e35dc5b88b7516de19e47574d778bfa1a7a262d17f15ea0a9c084831f22ee06640b8914f1b4e13146bb8df1050238326bbc4c51aee2dd45b786791bf545fe57a8b1f22fe46528d7c697217d463e2fb918ea2f717dc314516f802607fa892c6fd02aa44928b6c0b70311459e1c9882aa2c319cc84b511f87263a0a7e0cfc122f543962fb82409f833f041de919ca07f41dc7fcd0e50b691bde1db856f0dee425a7e0cfc122f53fde082829c9f8346747e091611ff20d241a181091fee17f48b34ff7830209247fb903f040a41e40cf91ad223e14e431b8f8ea0772f0c5d78bc50c1a40ea898c69d1ca2180483c4ff99ff2467288fd16d1e253fe65b9911f1f8245848b7818104921d548988e871ff240fc034880ea2c345848ce51ad8016004c1cd81d9234d39961db8e64a327016c8c95177854e0c728b0cfc1049245da7e0d1611f822cc27d8c05d1f6146ae1f78e4aa2a30e4c8a84fc187ca3f028d4c0a706fd259e1c9855b12cd1d8e46d8762a34f032c13751a5806e02428d1d0fb07c1467608481aa9f832dcc88f8fc09af7358c6bd81111b55463e314839b231d35866658d0d043a3472086cd631ac204346b84fc1894a3f028acc6f305bd3f065b98fc1223f07341cd8393223e37bc16e86d3027239ec46e8e82a23f156c1c9837317a63a5c320911ea22b186c2da4fc195ea04248ce8b73222a06aa6bbcd771f82084410991591aef) (q (ReplayFast.packedGroup 6 0x483600c8015020d1b2e3658546a417070c00e801702ee0c9a81ec1331f431b3415941e383c60ccc7d0903c9e4f0e2c7934ed380d23b4a801c3b52005470e2bd8f6690030f048e14005800a200217dc3c705f548262bb8d2aa40f05c46715205870e1d82781c5ff1e05079e2d085d903cd44961e081ef076e15bc67f9125063d480e1cf837ea1970cac865520183a208e288ac621222919de2ec866685870e2c16191ba8c0f19dc30386b0a3ff19743328f7ca3fb19041395015875a40528fdc57d0b6a3df434b877ea3670e4c8d946cf8d9e126c15951c187760e5c8e051f98e0e31128fbc2af063d47d60f783c11cc947ce1138296a3e307bc1e08ea8a10f0eac84351ef893a1b42866c2a1219947b646e835c994f02dc65351eb91d21de2866c32b219947a63ab82b106fd479e00c80ca8fcf399c7318edc82cb0e048ee4161870a0f5a002c7e702ca00140b05133870a44ca8f2c7ef2375478e8dd88dd1a7d23a61c988e88daf1b5c44948e991c223a4423d065108d47860de81bf04710b0e0a182c2a27f1fb43f98e630f7244fa8efc037019509f63a7870704f947761d5833707a9416e41e8e63209d3c9e38383b1065a0a842b78d0f02fe3c9c47180d5048620a482d8292a3b70f946c15145878a45128ecc8e11a1d475e2fa85b4a3ab398c60051d381aa3322691d08b1e36348a8e8d067163d0a2e0f78bef052e0dcc1455101a3a22fba854c19302aa42a467f877b220147461b98cfea0cb0e4c83251cf83de3f6c854819917dd0bee41388310486338c08281550526078417d47b1827604fc3d851c58bb247128e6c1fb0525472e1888292a3930ab41bf51c784e2077e02085d303bd41ce34e9072a38b00ec0ef51c39cce398c65883731db9470612488b111c21fec76e51bf8ba609ca8dec7f711b63a7a865d0cb110546ee1c585550286062a8dcc3a507a922c61c9855b0fde39b44585131877644c276ec3b71db944c61249130a367459c46e8ef29e170ebc78551818db6442a8a7c8cf10fd44c6898869d1d5122c650988b10ec1409e2ad902720bd45061249137878e453a853c7ef031520be024882ea0cb1fbc7368e831eff0afc73d47f18b9e1bd2161c7f105851d8e2ad83930ec6284a767c01b0022032a6c5c041007e0b72622cc4510791a4e1e38ece898b1a4c7bf433f9cc641d212bc38304c102d68a983e504ae1e1405a41878016053205ac18704ae131419f80b498570e74141876e8ecf034c601433f854e04240d5907b073a0eec19288b50ea63a943b38c2b067e33fc0f7819902e2059c832831e98570e7485f8bbf85c2011416f4767854e07f48bb831f033217e414b433f873a0a9c601833f0506429a19fc2a7073a1d4c37786e70dda034c8a0833e816b02d412b8109064a46cc0c383bb098a06ac3b3913706e60aac1548bbf1855321601c8236977f0e743a98ea5020a0a4c14c802d03aa173406782e3048200e45df4c2b8212033c6158b6f15ba32146c551378ece095c0c383bb073a131417082df008a46ec853d1b501a6338a3b3c257030e0eec3b28767214e0dcc1ce87531d4a44da853c2570dda1b9c1ce8753030e3a9408291b9067d32163278b4e816b04240d584c504ae32140c383bb073a46040848add016a360c853803f196946ee45a82df03aa19aa89bc39d0ede1bb43738bc3052a07cc89b4ce9876233a43f651b997862e7a8dbc56f076e06528dac39d0dde15843b745ef876e17ba8d9c78f04ad46c6601803b05b9440e8818b30a1a73e24187880ea0cb41942d985ad0e454196832872321a6401a832c5f920ca007a8d7d0070b6940e63699038a35b174c2e782e284af095c8a95161820a45828cfc1050d1e448a8cac67301aa0a5a8b0c68f052d448e7cb829684af0f9412b507b82da41ea849c5d50cd1076e0ed82e2a10f39c43bc428b8ef60a2a7ebc24f21253c360e081bf0529369e2958fd69b03176469041038206448a662c44b1199321e2bc877e990b369c5614c0385ba32240ee4bbf82060a4c8499086973f07cc14b425784ae454a45ac7591e19095e8ce818104ae0a9c0c383bb072a2efc5cf87950eaa1dec1bf828b85160c7a40ec81d11692efe0c3868f173f095c0c383bb072a46741538b9f0da60b8416f81bd008a46525cfcbbf173d095e12b8b7297871a5434d85b484af095c5e18b9e978b04b41704bc39da22dba12bcb73030e1a3c5cf919d17862f141ca8789030e0eec26281092216300c12b90f51e69300e1048789030233125e1cb9f030e0eec26281091786467c05a88f71b06194c6d38c0285b3398c8b0874f075e399c73185ef05ee035441882430531095e16c86d307221d340c380b51dda23dc6c18cdb0f761904642829f06e60aac35e82950c36089c3928d811b1e095c3998c8706bd467e87a90a6a32b041467190c1232305b40b3801ea3030dcc8a7c10519c6423c0348292a2470a5c86081fb003d44460828ce32182431a17bc3b10ade343c17b8194998b0eec1ca90c905320a5c860837306f643c41708045158642440f981d5003e0cfc0968131033e46443684c87998a0ec464350078eae401a87ac03f00820b8a847d08f0531429e79a80c90026093c860908f852617f41024c2b816a02dc6154d7b879616043bf810d89e2203a085c10d1af6042c0878d84830f04246d18186a083) (ReplayFast.packedGroup 6 0x372431285830ed6127a71ec3b907763b023b5c34904823fac7f4449f8b061df46e486250d7a119c235840b093e1e647e58fe8893f190401181d3048208ec1a491490f32011c1ce876b0eca127c1724049809248f2624c6fd1c7a307e2b38c1f0b120ed41d888871a16312271ecb8116c640bc5bf4d1f97d6488c5c64bdd873638f25ebc38f1a3d273e5eb84fb0a02273a5ebc9d309ee27625e8c01117070e7485f876e94532f445ee8bd7230a2e0a50fca29145642f450f4d49893e35227aac567183d3016177873717e92fce9198c09180a42f45f941dd83ba3d528a6c8990b69127e154849e9f97197c2044dc9881611ac2338583036206ac19283950f1e0f941ef81991ec2372435e84450bae10247c5c00f008e01242b1849f05b9372608284a522b203ec205840d00ce11ac23386bb0c3e372489091a30ac607a68ac846b08ce352409881e91c7f22648b44dc9801e158c24f8d49008a38fa24fc3770556127a460ce191b0e38a46fa8dc91ae6381c2f68111118101de70c8e271bea377c70a8d73041a01da7aacc031eaa0b8a6d4d0e11ac70edc1d78b268efb160c34587890efa3e2c9228da91ac6023c8a64d638d161e248a6868b0afa11bc226844b0a8a14bc29e87810c4a358c35e844524b641c47e550e78292074c8739276a5030ecc5af423d837a06fc11e527f871e0e4c571527d831a284c1c78ae29f97190401181cd1f963b0486b5257837a495a93dc47114e549e62818a08a4ef05240e9804aa4eb362c068524d8dd216d27c5c68b0afa36a4922846f089a112c2a2852f0a7a1df43c485831f16358c345914d99a206b2867c5f51e3218b47ab85a709a605240a385190826007a6b1c7810f1210dc21c86bd023e06b47c490cf073609a46b150cf9b2e05240684f8b8f121e043be8da9248a160c0d6868b0afa11bc226844b0a8a14bc29e875507963e24668880f0bfe103c2058f8b249a1af453d90cf0cde0e6c7e5914ca49b187c78c8fdd099a047c0a3924d02f53d261548f48a4e749cc337801f0de2051c269524d8eaa0a9c1e2877f0e2e3df4722924ca4e7169c2d8866e81871684061512781a2052489352718bea3c6431685a70de213440a4925c84c715a41318192a4df0ea41eb526d84e609c479183731b15497e774925ea4d7362c06552698de20b7a933c01d0b69499625782e2a4c71ba472a526180ca494292fc4cd05b6132a92ec147003d496e22283fb0cdd041e006800b020d36566ca8a08895f12e4257524ba16a02dc0f6506f8292317a821c39b05c13f2e1cd924a9eeb1ba462e4e4587363f2a71fcced05bd228e71f8e448efb1df43458da919a2490a3bec68b1b5249142c1877d011e189408f86bd1f7e3fa23bec5830d1636a492287890efa3e240d6477d8d161e243c0857d08de1514225844d081a103c2058f611eea10ec35e808b0eaa1df44518a7b035a203c7c580d305c53dd608f81ad07963e244078f8b1eea410c39486c5249e0b8a821c2a70e2e4864837839b0c3e410c068525981ea06b292bc1bf046d49563f78ddaa4a7189491584451d823fac1a28240a4a315f476080e7078a1dfa53dc1bd0bb229ec337524f8b660104068801f073609948f4524d8022034253dc39b04ce075c53d524b8eaa0f14752902aa493175c2004fbf8bae3efa923c0f51bad49166d480f52487160c3c481ac9ac736fc3be84e71ac51fe63fc819496bf15a41318194859f2d7c27d850116b10b1616782c49b7f1d541538dbea48311fc2388a24a47f2aec2818ac6a47b0e6c02180471f9d3b0e1a78ec296bf2da427b8b5ea47717943095149845214542224df7a29237c46fb821d1ad545268a48d75042635b28a4c21504223822276c0670bfe000c276841683d307a47d750e39e4609cc138803f229141be2da86f3037a0b8a276c4ed1f5d36be031806522ed36a63c48da58b0606c26cbc431086e134c35e86f10cdd364e2a691469ac71dfc803906e982311fc6484c0d9d4a29ee871837e94ef217c2c5484d982213ec60647cd9b2e36946c98da91ac61f346d780591099299674083d8897712ec2058a33a1a229ec2818a648977160c25d84fb0a0229da517ca330a0229bc517908914f948e66c590f51eaa17542e786bca46f16ac2d086f2a2b306f40e19158a46b2aac2808aa29e9f0e1c7a79146a46711e485a5231a00e41da8acc5b30b4e4562917ce191ae6107c70a522d949a0e1c74c522b8c4a08ec7f58444a45315a41d4882ca44f399c912c83d1e59488e1d990e0a44311e45fc521fa1a228ba652c54d0a9615246524bcb9796140c5da407788ae01da90ecb2d0a022cd290dcae109f62b6a90cc2e10d8a3222829c19921f60aa482951058c4a3eb2644cc892209485e42f858ca3fb18947244a33951a29cc8448a32a3ab11fc23c8b3a9f6f004c7db4edd9cc6399c12483c11db92f1e2398bc6892b11bc2a384951785422e6ed8e9b1e5939c61d58e71209d206640c908a9a4703043278d22862b060418a819e9033475440c4f3f91a217c479f435d87261fbc7368a1306ba02b48fe42c38dba0b0a753cc011d4e3bca90ac1a1154d3a0e1c591bd1d05484e0f780f705250c0e1bf83030525484636d8b0a9cd70e1c735520f8bba1bd28c3c05b230e024a18ac31506fd40f62e68238861f0c3c1a54315862a40f2865c3a52195))))) (q (q (q (ReplayFast.packedGroup 6 0x1afa519c6b70afe11bc22586bb081a3fa42eb866f0eca0e747e58feb0022011c7ea8658945f0e743b74a2394ee239a510cc1d0b15286e82b8884939f159c83a48f99dae3f9c10048f39c3238946b98dad0856043c51147d586d60d8416f4739a0b2080c1e1816d07c1170e1558eb282233b0466488de819b48fc1678df719923b02025d149030201d43be8583019a495c02586b90d1e1a1c340823f04823bbc0e98111072a1e3c1de83e1118601a40698ed5054e33246448515059e401c31e916b0e722822088c799217e2e0c296806d1e2604d446190ec8097452406692570afe060403a877d0b0611bc35e853d0a5e112c22685f50c4a18848fe85b517061e646528395077a0f848038f61220a01ac129928d21da105c14b86d32222089c0258139022228cc93f818b0fde1fdc44388db0b1639ec072c567170103368a480750b06033435c80e5072a1e3c1de83e11ec2160c2e186be867b48fc7038d731bea1ce419e8e2c8d7f033c2768111021628ba2e1c57f0302111440584650816103c8a58f8b02f60a9c3b340e5819a1a3c35c914900ea1df406784a5021637dc50e8a211456286c51283b5211503368a4857f00ea11bc35e852f089617d478c80cd072a1e3c1de80cf01ca49143168e49054e07a42e785d3145e47547608f3481cb15fc06786bd07c23d348ac8f190bea11bc226844b031e060430f840b0b6a0b3c35f82ab200e43ac1298ebf04f6042c7148d871c5a385470c8e271b5a039422d85eb07ce170c31987d511f221ea066c5f5229215fc03a877d0b061e641ce80cd17a21dbc54286ed217e18b42058437139e49048b588f2980f159c1d5887097e738646b98e251bea085477a4be3852e38a46b98e151c4a36b46fa8425050208545f148099ad6359c6b28d6f036e015c4044bb782a60f62066c46f089611342fa8bd101992ece1558e54826304c40a64bab9fd6293a5cac1bd189d2e261cd8271221209d25c2c39b21c501d6236807492d3085468148c18756393a3aecb89170a42f45c641ed8a9e31049118bb3175642f45db41e986e60a9c83c40758b0601d40d5419da242317208acec1047d02a600782a9028e300a03ac19d03324524080810503d202a43be857f12d204548bb8df70d7a190446084f501f6060406a81ed1dea1634443885b1cda36941ca878f0a9e287c03a8b95015a032c6c590f506ee1b4c257875d088e118c6034b9598be2e540a481d717e612f417140758a9e01d20f6c19d03324524080810503d202a42c1877d12d204548bb8df70d7a230427a818101aa10340d883950a9e287c0f690251d9e09a4918502598be2e541fe8bf298bf06f40e0826e97e705240eb804a83db153c9258bf308f207b2460c0a9229207a44608969a4ae317c12048c1815206640ce8101020a45240f4877d022a37dc4608ef5247e3862460c19d03320404082811522ee111420583fd0e4e2e544b5896911e611e403940a9820204148a481e90efa160c35d91b50f320e5405488c1086e4a3c92b861b172a05240e982dd046e3dde1538ed49183169c83791ac8153160c3be81e90d7646d43cc839501f6452405488c104e606f40eb8b949183032c0eb90251b1502a62c1877d03d21aec8da8799072a040408291491182189492b861b0c4202a476a823718bf074c5cacc5f20a502a62bf8199033a04040828181054e0c7419080a9044e234c16f82dd09261c647bb914c918307a40cc819d020203ec082914901aa045493891770d7646d420c840b1182365490d8b9515662af48508ac8972b084423c8aef1632443c5a948c1819e23025c7cb99171e42f45ca523da4f227f290fc4971e9129ae155926294af295c91e9285243d295e5358a6d217a295a949c7590cdd4a46222925b07fa1d6431c8c0c8a3f060428f528b8cc646d2943c14d05c5127e3f182dc83d336ec0f48da50f1e0f941ef849f020a03ec080819907364a349488eab09da0454943928aa5231aec13981d922764a3e2fa862ca51b48e4065528b8b06146c088527b8ace162a628c3850319313e0e08270946740145194c41989e310485e8c50a483381c6b982171bbd096e1c3825aa4431764337521f94ea11c453650d1847e1af40618ed4984f19040114115a13a039c77840758b1a222c3ed924b216a04541ed8075184d29be2a5854914dd28be517921f21a2236453787bb1bb53cd66ee82111e6907768d681dca00b11fc23c8c8b0a02323a79ace131c0a35c4710842320093bd69209221144513b677484011dea176c17141e9a292127c2c18325036206ac1ca878f07be49ec79a91590332040407d81050ac613b435d861b0c424a2476a823703a643ec89081e889db066408081050d7a08fc12080c31daa075415383210cde1d642765289854e45dc19082271d7e0b7a93dd1490b0606c41ca878f03560404082849f24f54a1e6fb923ea4f73cd493d923f146647547028d710422087410185f71c3508467028d71042237ca93dc5830a3649ec724c5830a363922942c471217a2962941c61b1da949ee92481109ed717547b5866e9c931af472481109e6b48e479a5245a45e18b487585ab0de548be2e785d305bd044670c8e15245e35cc6c384590222298a91ed27b14d548ce70c8e271c2a48bc22b8b3aa2930f946d2488d8ace22326e4c04705c51dae75b875e893f) (ReplayFast.packedGroup 6 0x359493a80cd082d077635e8f19050648e406881dd092f00640a642838996133489382cd030a317209ac583009604d4661828324b21aec12081d31dde08fc11e8641004603ac07880f7072a1e3c3018ec11c7a3d84890801f092e051c7a482e109d2426c5d584b90eb2365a141c2830096491c09a428399861aec025813501ee03d406a84f50efa0e542528df707be359c15385090506139c2ff8f9c9acf153c68fcb8d1a3e1d741db90b099871df42c18c4100961af409a80eb01e2160c1ca8cc30c36495c31286210a36146424987cd1e9a3d2400f8d8b21cd330e1ca804b0d7a04d407580f10b0610dc7b0928f0152169c8d68149003d08166ed8bba826b012c3be8583033614dc08f81350d7610dc7b98f4d1ec2310474e8f49072a0f7c2a2844d1d4a49d415582048fab06b42bf846f033b1134068413580961af408f853703361df42c18f610faa08f411f8eef048201b430181d3033a1e641ce87650cb20aac87681ad05c2139c44a8134833b1904011839507be2eac546819d003d2a3605190c11eee0dfa3eac04b0b063d8435e811f1b4e1df43f58d670f320e743b280a91856330c3ea90f5054e06b454687ad2345359e02585831ec21af408f84f50efa0e543c781a107be11a629b864100463a9405480ad0a9e35940618103052e37dc2348b8d06fe401c2c482a7110e1fbc1028a29181f0e3c0c642058aee2a3465b86f121e9040e101820503d2362c081409d873a2e54340868701392e362b38569171930363ae85891dc6425a299c39d24ea03441b5839d0022010c5e88041217e14cc2f091ae97ef425c5fb8f0b181d027685f809c882b303480384151e2d3596009800b01a135262c6856708e22ef2644cfb9031914be29786630d793176051837e989f35c41068df29783159c2b48565178131063cc91b51ec1012e0258dba91bb23748444c1f80d23d0a60ec7ef142602b41cd827506e6342a5f9cd0b14260dcc7304be387523c0245ec0db11792ece8b38c3a97571ba41658eb50b692e1692b862c951b3a742098ed8949f1df42c18799247e4a2c20582ce8a5f0e6c35d8b950a5e1e6229bc5390a8611ba297c6b91b4e17d435d852f0a6e2e0a519c06b082d23ce3fc858a9013180c2da47e18bae3fac2048f6b1b911f360e180748e73401c75945c396fe140c5a444ed9d3a105a25ad159251201ac84d816b003e03362268e9c80eb0dcc1558ff8809701d406686b7009615fc0c0877d0b0612d4945879907ca0e6c5ca846509da0764759875705561ba424282e0896b160c7b08074813b0e6c5ca8a4f05c207642e14075819a1ae404e80750d1e1a1c0258eab0e7237dc25a923f11e5027625a80cd00960e6c35b8b950d021a1c34786b900ea1df435082b50b060f943cc928b170642fc2968049170a04440ec81d705aa073475990ed1f5a0f841b68275019602745f984bb0f9a20248028df31c26386c71085e90fc112d6066804b07361adc5ca86b90afe06042c1844508ca368c51983fb1d661d5c15586e9096928ce06686b90b061df403a804b0d6e1a1c340844508ca368c205839b0afe0604519878f077a0f847c580d30ac63522519c39b172a1e6485f8baa943f38946b9821d1c0d01260248402886316d4126903e819b01d4025877d0b0610c40668a1f07ff1e649458f60819b10c403a804b07361df42c180cd25161e641de83e507fd13b61cd926c819b01d4519878f077a0f94025843109da0f847958111151a3aac0668be2951b01ac1cd91590afe1aec469846f02d2113400f928d1f3d2a162b383ab15070e14438452f8cc60e6c2fa846f172a14bc2258b8294f746441f04a33809615fc2c1877d0f3201d4237844b0cc614bc517866307361af45ca85f5217d10c603a857f00960e6c0c0877d0b061034237852f0a86112c226840f08621e3c1de83e51d4a28cc7b084370d7a29ec83b82ab0dd20b7a519c5830efa01d4025857f081a11bc29785430896113421883bd07ca0e6c0c08ea507c23cac3c7840f08162a0c51986bb14f611148a583fd003d2a0e2a7839b24a64a34167820322d627c46fb86bb04e609d40eb83731f8228342b38c1f0b12221c6858a8d0e0a2a0a218c39b0f32198c5ca8b82809701d402584310b06369450fc3bd07c213a428c404b80ea15fc0258431150a1df42c18799077a0f945d986b90d1e0f847d68111047e37dc284854f247e287c067916a9767160c3be80750afe012c2188a850f320ef41f2839507fd29de766853d86f643ca1ffc57f07c20604237853d0a5e150c226806b24be3a948a5801f0292133453b82dd07fe1ba41538cb70f592a168da86ef0ac21adc237853d201e29da218c04b00ea160c2184a778a7a14bc26744318afe06c41ca878f077a0f94542850f08621a04343868f0d720f842bf818108ca2ecc53b86e9098212bc7598377037a0b725d9c3e10b4a3bbc7d980a90e7214243d6443188de14f4297844b089a10dc20784311b2e1af40a49272950b15fc1de83e107ca1e3c1ca8a8508de28cc22586bb24b52a1635c868f0d0e1a0422283fb081629dc3748fef1d663c4c284801d0f5929de53b9257047e16d44618bb294ef02a487582a70f5928ce2bf81810d7a1034237861f086614f429785430896132c752924c8d7f10c4269404b8b063d848a4858300ea012c5198da50f1e)) (q (ReplayFast.packedGroup 6 0x8c320836704e904d610a882281530edc66340a39e1a299a04ec39b208d01d62a684868097012c3be8583013a028c1cd80a9018e031403a87990cc62e5408c81ad078629ea03ac04b0b06027405481190146160c04e80750efa06b409a86b907fe45743cc834f251607349298111047504d62c1877d013a028c2978798819b0c1c85940a38096033407a857f0b06027405480750efa1e64799839d026a0f0c28f83e101460c2c8b082530c7a2e4209ac583013a1df43cc804b019a03d42bf80a900ea0d3c09a86b90d76186c2378da70faa112c5e84135813a01d41a785830efa1e641ce804b019a03d405481350d6e1d9432f87d5007e0104172823b06d60aac3018a771d8104d604e8075069e160c799877d0f32012c0668181015202b41948fd3236a1af431e8c411d8208ec915854f1dd20b141d19233243a040e1c28c88819b160c0d6809d87ca01d203bc18323d101d603b86b7009601d42c180cd0f1e4a2c05480c7020600540a6809c820703343c7807500ee1ae475586870d1e080c6fb8a4f00ea01dc35c868f1d561a1c1018df7019a1e3c2a786730efa07b456540cd8efa160c3cc8075009601dc35c8eab07361adc5ca86810d0e1a3c339877d0342040c2a780cd07be05e46fb8135081e48fa09acb8d026a16242848885110e1bf47318c1d0ee630520bcc6b91d561a3c25240cd818a031c0d08eab0736080c6fb8179019a48fc205906d22420b3c1fd8f750b6905e63398eab040637dc2a780c5018e0e6c1ef906d224204d42849177047a05ac391410388da047a03bc04b00ea01dc2c1877d0f1e14bc08c80a880ef1df42c180770f3102a692c811e80ef012c03a807701521aec08181192275040e02580770232012c03b80f1015203dc86e807507361aec5ca828301d603540d0877d04e609d41ef81d706e6153c2fa801f086218b424e823d0816040c0bc8f49059d08f628491770d8a2f12081c49d0736040c17090ed0272051c6244103893a0b6c09b815504c62aac55790bd153502a602580770a9e046405440cd89ea111491f40a9809601d435e86611d5603ac07880f701aa0e6c62f80a9094a012c03a8df707be1af43308eab03420e6c3be9121003e040c0668445081a10247ba9076819b48fc0668d1e8207160c27a8f611a3e051c066850905c2102c2068f9c8153012c03a8eab03420e6c3be858303ae09bc1b990f105ba05240238f611d7e48dc22282031bee3f6c91f810280ef012c03a839b0a6e047c79583df018e031405486bd172a17d414187cd086201dc3128def20d61ba425a8ec080ef012c03a8537023e0f7c06380c501521af42fa839b172a0a0c2188f871e56066c6d382550b06129411e82690c5a1064207840b087e493c16780768507173c8ba426989961bc43748430847b3d8421b90ce81530e6c320865b0cc209a4011841480eb02a43c7804b0b064964054878f073a1d4c03a86810d0e1a3c35c86b700961df42c1811f035a18f428f8c411d8208fc6fb91b5073a0ad4299800d0032006c0a690bf196a0b8c155880b0e4a111419e41ed83da0772054c07508da02a2102cd17211102a603a804b023e02a435c824103a63bbc11e877d0b061e64347863d072a0f7c06881850e7102a62c1877d01521e620f6c3ab076a2f820eec567143616220cec4e9146502a603a846d033a0f7c02581a1072a01d434786b90d6e19cc3be811f0c7a1294207840b1bee153c05484450086202c0688019003606148038eb31fe6176c94340a99782160c27a8f610b1202a444281771cce398c8bb8bf70eb906761ef804b034201d434786b90ce61df42528df7019a48fc2a78135971a303456540cd8a123eb48bb407580ea012c2c180cd035a15fc07a811f08de1f54225801121ea42fc3b285f50d7903362c1807501871df43cc407580ea1aec02580cd01d603c407b80d503421e3c1ca81350efa0f7c32080230186153c0ce81dd088a4a443f041dd882e077428484f122ed0676252819d1dde4a4a0eecec121a237dc91f8d1e833b030c320802304063b5477782a71d6a19ba03ac04b0d7a17d406680d503421e3c1ca877d00ea189430f840b0a161f348758fdf072a0f7c18f819d2436077455584fb154907760ee8b7f0bde1fec3f78d0b1bb632ca0eec4fb163a466c5b6419d8a9e2f046d48589171e081444341938a063eaa03ac04b0d7a17d406680f1082e11ac23380eb01ee03540d0878f072a04d43be85830232000c0ce92570c4201d40ee81d31dd2007c24d81930ac638fc7d741938936051c7a484d102aa05ac36981ed0b86159c0c98bcb1a1639ec47088d90f762a546ed8bad20322ee20c9c5670a9e064c69587fb0fda342c93e8ae3018232442818cb283db153c0f68263171e08144438d490b1108163f78d0b0409077616f82dd099207742b18cec83bb49dc92e419d8a9e17d41ca862d24e246b42e9922f02720a9c08192350b8617bc93f8f7a820749046b340cd819a190401186bb00960f7c08f85370336369c0d0878f072a04d43be80c31aca067420584450fc2449c0818a8d047d040e2a78d65018614dc32080231d4a02b40548469020605dc6fb917714520e3c0c691ed109906766b280c30a6e066c6d38f8d082e0a0c74e92390339033602583df023e14dc0cd8da70f1e0e5409a86bd0bea077431286210f9a) (ReplayFast.packedGroup 6 0xdf653b83f11a3a332c1be8d2108731d643ab81bd0bb228842da437d9a2210942f28d150d4e16f421c837d0c1e227475e8c4d00c2000432a87eb19b50df63ab81bd0b360df439d87351aba357c33b87030bfe41da1bec7590a860df429c8531037a35446aa85d90e5e3c0c6ab443980c200ec000843887e320246658d1d1a2200ec0008813037a0fc42cb85dd1a5206f41f885970bba14fc29884cb1a2a115c354864110921af439b8d52909321242518d1890930004252868f19450fc668a803b084a00043ac8757037a34942fd85b50bba340c03085e91a520fc421c8d1887e30fc439d8ebd113a3662409c061087310e404b48099996345421288130bba1a9433986410a6214fc68886bd1a52115c646843910123462409cd150d4a19cc32084250eb21d5c0de85b51a221af422b840d1919202626587378946328a396c73b0e8234d2028c05119e51c0e3ac8753244119de3ac87530ced1b8e1da854d1ea919567c98cde8b3717742cd42139a06084c68645e38eae1d54300830d0e49171e3978d288b3700043ab87531fea414437944258832109466580011ea510960908a771a390fd62cb8d0285ab1d5c3aa85ff0e6d02be7cb90db11bd000600080af044e0fd43018a1b0b360b5453d8cd685ab109416a459b999e35042158d3a80a3014451443f59a2a02bc0de83f50bba165a1faca71015e089c10481bd07ea166c3018597143616dc68e86a90c26227475e8d110b3b00a46e9459b9b0202bc0de85978eb21d5c40443f594e202bc111822700021d643ab81bd0bc6286c1fa85971ab217642da4597815e089c1118a710bc6286c00081bd07ea179c3ac854306fa14e429881bd1a5a34842ec8f0287eb0fd43548d1c87eb178c10487590eae34441fa8eef0b690fd62cb859b0052115c1fa884f10a23af445388b9113a195468e85e70c2e167469a8d5f0b761d042738d548b3b1b6436d859d0b2e14c43aa853f0dc631c46378c670e06132c28785bb1ab61cf469b44eb89d6171a2e5c6a71a49171e3ab87550c020c6c39645bb8eae1d543008722815f02bc68142318eae1d5411845378eae1d545d740af800202bc66542d799a6109c66a42d5883a334a118c5ff09ce1c8a0a8c5bd084a3e02057c0af1cea226c11885e90a6e082416b815114360b542dd8d2885ab34542158a230c25054629b82d7015e39d444d88130f8e203475e8231041223e40a8842b084a34ea0a8cd110bd2184c0298029109201ec23d8d14815f08c4057812188563452057c2090a6e08c459f85e900a63ed417487a1036e1d5468885bd05ae34a4057861503d61cec69685cb1a3102be2de802907ce22744508ebd0f8e21247c085c700f61284675804505aa054409087a301ae02bc67287e319b50b5e3ab875305ae483a59fca1b081a3ba2546c3e51e6508c629b82311a3929ee20f8d4a94ef06f42e98a6694e300046654a678eb21d5c8eb4a638bea08fa25ec4bd0de528a62128f5e8e6f139c3964537800208fc2fa85368bbf311c6218705189514de0de8001047e174c3ac916880b31d4c3aa85950f2900ce3878d371a120bb467a40078eae1d548c44001800200cc0038fc90bfe286c463402f89821bca003c0070002106401d85390a7e018401784f31ea23e8c29b402f800e00cc000822f044a018420c803b06f6150c1bb853f037a3e44049811b0156007c09081370bbe34441f3841d19e234146988cdd19ce01646c881b7005e027c7de45df8bbe2cfa003c001083208bc112837106ee01747d6831f0e6e13a40038f510a6d231e4638d3d083a351a463c421084e34ea39bcd19000200cc2138d1484671cd43a08d36806708cc68e400184663474019822f044a082400045f9811e2ca216dc11b1155020639b87351a65000673a837106ee340c68685e91b2233bc2fc889d1d7a28a418f8d2d05de020402b8ce50002001e21c84e9118d00066868d2d0e6e34640008d11086a31e2000c00100763eec0038f6919d6128469482db1e7128a668685f9113a3af43ac854306fa14e429881bd1f9234642ff8f03143617642ee8d111a2a34841f88d288bf306f45148d2d0bf23f2468c4033845e089411982090ea606f4425889b1a3a340c68685e91dee34a42ee8a291a5a17e468c8f051a223afc2de84a107ee13040198cea8bf317a477b8d290eb2388c3a08d110c2e3d942fc8a4f9a4a28ce3538d14945317a439b86170c2a16f46888a1b1a2a288e3538a218bf6349250dc7590eae06f42ef85b487e31704251845707e123e62de85bb1a85025602f803b044a0252426c4770c9601d2411c5e90c29021e2f4808690170dcc8e547e18cf2393a3eac3a90ad221c23e6c3910c9a01d23b9c39711611d7619891b88e7308948d2468780ba3e92340d0ff1cb119be27b8ccc8cbf0eac2b590a504b5196e2b38a2320e914ce2b4858b1dc6343a297c7ef223d142e2858a6908e229c2285c47f08f2323225ac5671441061e23e848314c5005600a8186893b15742868e6e890f0e6c0e68fce88d7451c39983d488d323148a3446785562f0c66c443f870e193441d8f2c882b485c42243ff9dc616321bcc3b7209d0d9e2b284fb0b110cf61c5818a860f463447c42c5876a3d52134c347239d098e2ac916c83930f1c76340318062072211ec0fd1fad080e15891ee83db1a5489a417986f2))) (q (q (ReplayFast.packedGroup 6 0x54403e8031045625a41188d03010e00043aa8027113a208c383807a804f08d409a81b502a2340c2f481b71006009c44942358062249a09ac151006206d4115896904621d54380870d193d009e0a8807d005200c40da822b12d208c4681808700021d54013807b84762ffa013c5e900021d2c38386151136228473a87c70f4219ec1238d4d19f6009c0e587e500f60e2409a423180fa05440148d25045606d4018800104620544681423180a633e42f28fb51cea226c51982d48457332c043c1b5006201f40a88029045600046818d1519f2349467285cb0b7e083c1408057010d08ae08d805b0002340c68a8cf90bd2172c10782d50126227401e80371d7a34446268cda836b01f468e403180fa347401881b5042b34542138d18836b345420e82311a2234b40da85c68063054403e8030836b1d5c3a985db097900c601480011a06345467c85e9041e172c2158427083a16fc3088ccb1a32344444e889b04623c144018e751a5a34a40188f5b19d633bc27485168053347468a81b5084e00a20dacd1d036a2d12014c0291a3106d60008cf91a06083c2f4875906f61d5c1b8875508da17ec1498ce50d3e015c350802905aa346444d87351cea34b42f38fb482fb0b5c215842d1a8d054603e81511a3a00a43ab87591e2616dc2368d151a3233940be8427000233e410482291996009c03d87c71142101c2f18d2c82a301f40a88a4f1a39054603e800119f206d46928d1d0bca16fc68a8235037e1d4c2cb817d041208a416a8ccb113a200c0a88027039634442ed85d71a52348435e8633193226e436b4151800233e416a889d10063af42df8753006a379422b8d2102a2072c2ea84a11a52324c10a8c9c82fb01b446f85390a7e05f47c1822a846b08d468e8d15083a344211acd1d1a2a10ac2138ccb1a3200f41148812845700a4279410f8b2a13ca03ec7590eae01f40df85f70456178c2da862f07e63d5c2db85d10d72000468a8cf91a4a34846888d291a5a06d401a863308ae0f9c2f586c110f6214c61a83f5083e33ac0878cca80fb1d641bd83710eaa01f42fa846d0d720a4c34f407d8bea14c429f802900fa3c641f98f570996346468a8d211a2234a422b841b0946322a03ec0290ea61d546488235041200043aa8d191a06345467c8d25199634842f680530852009c31985c50d4a3ac4672806711a6135c03e8fad1a5a1c4c37f880d0e621c1c69489bf0b9e299a406c9bb1966325a37fc1b71f6a267c63d8c79101a1bfc4494713846a332c02982090eae1d4c17483451f6a1fc44088d2910fa1c4a03ec00119f2009c02985390a7e13cc00382e91e1e01f2659c62114cd328e0008d0319f208346654c918d760f943cb4215806a3af440182150dbe072a017c0010eae0da43a983770b9e00bc3f84c8da1fe0632644c4930a1a132a643c28d1cd2400a050c27504e202847654c71878209241538e87222606140bc8d8b003e36bc8e64c6f877e321a12fc37306ca0b720e3c1c704bd317e55c8ac7066e2ad262ec5d90059313e3e180029897003c75d4c498d8a47da623c3291001310619d83d8983b0e143ae4c158e0a41d2285c3ab0ace153428541538a9e33840a98c08981b03cc1e38ec498130e142754bc587722f125fcc3430a112fde2b38c0097c3120c3f0c3b50fc12f461dd8ea89797140485e472f8ace1cba381c703202d2f161a18ef097731c142994b3f87ca0902105ce89167e082c87e4baf90fe13ec81a4bab84b238725c8c0b71b092e3e2b390b88f6b1ed43b04a7186f629c25c6cc4f1bb92cfe6f8820f1c112a360798cc8805f00bc16e4a7b8762393a53bc119000529c6000827094530edc0ee4a23827202b40c44a21871e348a50dc00106f60da413848f987520582479c0f30361142e1c387fc830f142c23b818691730f2445c48dd82a60f52435d255110d12b68dd886b095922e6346829890ab198c72b484f9d024362425c3ab10951f261ca87c890970e0482d91dc90930e1c831480997a637ba3f5ce9b03151f26153834305c11d46153834307720c7239bc3b503b91cbe23c858a8e073b8c2c2467787763c22145c3c50515195608e82728c1f15a41d788f28bcf0ba439245bd91ba376a2dcc46122cd16760dc81bb0f51166e2ad845f0b31118605b846089d70eac1ea44a9872610e63f78e6d22ae284a212c6d3027203fa1fcc6d30c8202b43b143f589520fe21f8c6370c720a621bec5a10b5219aa18cc319019e006412a814d09421d42087c05f1f4901ee027810f085601ea16ac5bf0c2508ce1c8864d0a9a1d8210ac03507ed07ae39e872d1aa9020604082331aad01461c98e990b3100a62ca8a8c80032cfc53b8d1d037a01442cb85dd0b6e00047cb802914ee0df40378d15084a1aa468884570b3a3af444e8d2903d635841868d2d0bce1cbc30741eb97f207ac22282311a5901466888d15005210941be8a771a3a1aa42ce8ebd113a16e468140299a4200a468a80010fd6344422c8cda8053344453b8d1d06fa00a40378a771a2a0fc4222842500021d542de8efd1096215475e8e750f92227410a8c0900a219dc21c86a1247501462de821506fa10940288d070bd2014c4118fb505d21c1c16a8e3880a308541be8425037a165c2ee8d5d03d638e4275805087e310940008bf9042b29dc1be81bd1a3a348410a85d907e9) (ReplayFast.packedGroup 6 0x3a1c88981ab2002338a052c249077604b43f182930b9a199402e864100463a1c01f911301461adc2ca814d1f2e3aac08e91df035602943ca8581090904b61dd805d0c82008c74283951d4a00fc233405d872a0ddc3a9875700020b7c02e8a710baa1bcc1ca837700020b741dd837b00ba09bc6c582df14e2175409c86d30eb21d5c3a98755028e028c25e8f130f2a06940e580ff12be39944f5405d89460e541bb800105ba04e416f86d30eb20dec3ab87530eaa0eec09681a50f26424c14886f30292051c02e802f01fe30ec51a8b97185a1f9c3f6826285231d641bb839500020b7c3a9812d0f26424c16e81390da61bc424b802f095904b625180cf0ea61d543ca839506ee000416e813905be1d5c3a9812d00720524379922f0baa358412084ec825b0eec1ca84a306ee000416e813905be1d5c29c875309a6051c09681ab0de6067c91785d5005e138c14886bc89c708e410584e289a70eec251837b0a0a06ac07c86b7005e134a07cc2991e1a03e2282c39506ee000416e82df0de20532276c02f09c72f645ed902f17a9134e00087590eae3c4c34186b90472082c4b1405d80ba028c265cf13052512f6000837b14e209bc35b80a28947069c25144ad81fe2b8a251c5430a721d4c3aa90850f29125e93a8d8b092d11a6009800b019510f60af832d0e120ebc73e414f89f2053a216c53b032910ae2ac80b7020510a63a685531069109e1d3908a883f0e1472e441d8ca60bba20dd1dd1a5620f2204c5cf1d7d101e24d816909e50fde38d87150b690fd68278e5b18110dc62b488bc85df0e1c41d83d685af092416b42db84923b1416bc2931d46317413742d5870a1fac60442bd827214ba038c4cf00e2132a14ac7ef1cda447c746875e84d71b6c19b8468846b15540a184ac84631a5c34885b484570c2c7d3421984ce09ac1bf421785e20bb46ff42159b960bbc6e042138dde40248da41eba06e42ba0e5c6370bf616d20dac38724dd05462a48588826b065c090d11f087a284a057c48b0aca138a03dc5690ff2161a01ac57d08961a4423740318e5236fc391402780863efc20485db0edd001e018807b004e001c01a8605000208e46f48121199500c601a8031000e1814013800106f60dc411c8293015e04d4681875719ca0a0469284e71f6504d637e8027000e00d4109803109ea00041b487530eaa0ddc5f58be917ce054409a82df17be1b6c0da4151804e001c01a82130ea62fa43aa8beb0dfa01ec01884f502a21cf40dac17d0b2a2f920bec54d0ace3d542c483530ed50546697841d1a6102be1b880010c0a08e41098377063e340c6868c051a5901ee01a80070c0a009c0008239004e001c01a807a80fb15342b387b480bb00fc7e64059823606648c34035804e001c01880350c06237c036837706e2067405784e706423b043028059037e165c02e85d700020dec298853f04820a6407b8f9909a616547b0405d80020dec1b885e104820a6401e80f7012501660df85970baa00d435e8058806b0ddc46f84e706e2180c0ce83211d821a3c02c403381ce0c840ff4031800e009c01a8033037e165c2ed807d00020ddc1b482df00ba31ac0df85970bb600c201acd19000233e40138d0d000e08643a08033037e165c2db805d004e00041bd83690ea61d540a88d11006a05f40e58803113a185c3508d290baa09c461487970f2a00bc0d380ce82fb001c02e8027006606fc2cb81511a22237c15a8d29006a08643a084d70b6e1d4c3aa866d09420fdc4288ebd1dc2227428286170b061a843ca415180020da41bb86d3057a0b7c581405d842a001a019c007006605f402e413589920b747a2407d83d61cb4699407b84262aea02ec027000e084c30280011ee200ce0138001000e181411c82130066017404b803d118e2aea019c027000e0dc41bb831d0002181411c82130a721d5429f8537010213cc0198c1317ea302c3878d57084e353a019c75517fe0dc41bb831d17e214e429f84f300662fea029c7570a621d4c29f86f50cda176c26640079a3a009c3ac87570ea6001c03d87f100a6016404380011a1a33e40188ccb1a2a085c03e4087a4ae445203ecbed083e3c646884053804e14fc3a9875700f61fc429880530ba2132c68c8d291a2a00c46888ccb094610a4634407b86d20ddc917805394ce16b45c240318002343467c82bd1a5100be0008cf919b6096469040079a3a009c3ac837b0eae0da41b8853106ee14fc0038155005e00c40df85f7045a16d4883809922e21a1c2e8922f0236133414c867311be05c40298d191a2a106c68840538ea6014c37b87530eaa328463691e3192900c6013800706e20ddc0188fad063d014e5da8ba723c62ec2018c37b0a8614e41b887530eaa00c43ca86b9052a0b6c23740318eb21d5c3a98755006200447a581a3034a026465987968063017404b8093034e068c3cb81750c361884933402f80020da429883770a7e1654017851b05be34e426980390ce1001e01385430a6214fc003859500b200bc28d86b91a72134c2fa80611f32046c2764007804e150c29c837106ee00c4003831d045a129404c90850c5d00c629f853909e63f72014c6bb0cd1009e00081b5004e16fc67c40278456054403e8029006206d44b482311a06014c1748001004e01ec45087c70a6e3f6467e407b8bd2293c3094027836a)) (q (ReplayFast.packedGroup 6 0x16cc3b487830b2a0c64066834502ea1c9427985411d4a0f341c283d5107a399c731895312060cfe2f79195212d03360618029042a006c0d685950f1a1da42b8855f0ea6169c0df80110382005c00e85b3037a1be41a5814b092613347c2823b0a2e000c75280cd0a8d030e014892106d212b44858911084e24aa00dc01b0a32030c47781a31275030e06187530a32060421d839d1d4a0e8c0e181bd05ca04e40648215068a251c0178329067e0e0c1ea8d9f107d10ee10a8029069600bc21d89470b06146410a8329005206c425685870a9e165c07a8cc88b2f0d9c49a458791221ef41ea83a712210e861e181bf038605c440240c38b0614640c0802901860e840648798818700a42c180c30f39054628081508a870ea41d289568a3300bc10a83291216240c1d48518860b15342c440cd860a033229dd11f0a0b04e424e44e3850237ca256c1bf03820f1c271443b87020e0c4b843d98ace1de21b4c01b11dd0cfe4b98983074a0e1438383d505aa20f428e833e80370854194802f07b220fc736801b12162534844892a80370424256875300360e7475283a3005e242c845892a81931d541e58ea48037006c10a8029069500be0148920803708541a28109095a00a40e081c306d20f0c00d875506fe06c43c183a0803708541a2890b06d200bc1e18109095a00a42d381bf0022070400e81c3037a006c3cd87970b2a1d4c064814b06fe1da43b6843b092e134486b8404892f125c497443b9b6235fc12c8db4805f0da41e18109095a00a42d38011003a16cc0d8878d0b2a164c0a586f507423a9429f802f1a52133c25e4369805204240d44215842a495c8f0843b12490be62a183d4842b495c20c91e10c0a00a4490894712160e0c17c83691276140c28282150dfa14ec48d83310eba150e46487468a771bf40df81c3063a1c7c1d189531f52273a282c53b09e2141229dc91b074a0cc428ccbd7125514160aa81bf038605c418f89030746489c2c74369a4ae004400b80930b5a47842d38627037e00740e181a312060ea41b4815502ea13c418f83c512a6489c8db43698752251c10a86fd06d20cc448d871f12a63ea468743698dfa0da438f8953188a30221b4c5ad0b661e1c3924215837e0c8c10a42f9928e004400b8419012616b400e85b3126a0be40d18177120607a448d872906621c240af8dcc85f3251c49a84fd0832146449d8e1908e224aa10ac2151235085e2b48391109908561b48217042a370a10bc2f9042e37c21b4ce11042e372a014c3df0051020628190bc805314140148753025a00a42d385b30a0a1d4c37a8d28805f1d4c4a64029810214141b487530b62169c0e181bd0a760d2492b82df05ba00a436981390a2e00bc07f897e8a77020428283690ea60f9429d84c18b5a169c31681bf0876328a040c50506d21d4c29784c10a760d0c040453b92da14e60e181bd0a6f0b7c298c42505b913061a491e0810325ac3aa896f06d21d4c2d685b3038606f439289650e0e0f946ad82df05ba456426080808a5f06fc0de8d1d19f2083c68145058a0a0f8c0e0801703860dfc00185178022006c08e80c88a0b07040e183e306fe0f940de81bf102a495c48344ed897a27944cc86dd13a912f625e898f0db22652106cde71bfa08346bc44e381e60a4a269cdd91ada08346f844cb8672251a25ec6db0dbe274a256c011002e006c0648002894707040e18397172a309c1bf44978286245a233c397002207040de801b234d0dee0df8017003a070c0bb8c5702f50dde19583d886eb063c0d4431987520eac4b042cd8ad641d41ae88e08593068c47742918ab621220f4c5ad037e16cc0e1831d06460f14391412d928e245c36d894c81fb1c7c72840a5839e08da051c68d0efd01b60c18185003e29dc864405d87760e5412480a500ba0dd40bc82dd00da1f0a02ec05d077609241ca8ea51d0a03f40f483bb072a029407e826d05c6092480385d5014635dc08281191b75028e07e80a5014604b4136912e825b0eec1ca80fd00ba3a1c74282491d4a444c72f8bd3008204b4036906c814703f41dd805d1d0a0e547528249014607a672f81d90082119a096cf2108d2423a051c0a501fa09b417185d50da6190409680ad077601747428e8704920e5480391130cce16a431b83f103d2028c06a8119231e010c7558e790de60a4405a81a50b261e2c8618763155a2c945c0817f230a1c1c65f4291859206942c9878b21861d8c5488a5f05222862164c763150d04b607e80ad077609241ca900700ba3a94889878f0f263a4434180b51e56028c08c90f517122a1c36986410ec503f602e8e8707763a1412483951d2e09bc0eb812d224203f4847429182fe46143838a80825b0e54124826f077601746ce85d9200e3a945e18f2b00ca2f42052c24900ba0e541dd80a5059205e41bf406d80ce01b414940a5877609240528e5f072a01740e68b9518e21f8c7cb8292814b00fc02e83bb2226092405183950c8218dc0119007014a175c3f184ca814b017432080231d0e0eec12487e305263e5c052824907760e5409687e3052617342d0805d0c82008c74282cd1d0e401c136803f2226082475581f1023a024c0a68419052206942c9878b19121c940ba80e30632371470b8e031fe23852148c12d0b9a0eec755811d04921f8c14981f1007e024c02e86410046) (q (ReplayFast.packedGroup 6 0xc0d683c31d4a00a40e1801b04121ca43ce40e381c60af2169c64122350af6014801b0412070c1a881bd037e086c00b8f93121609660e081bd1d29038e00d81bd037e086c01481c3023606b400d81bd037e086c00b8029041214bc0e183511f261a84008809708320dec17481c10a3e3324169839d01c60af43cc87250ee21dec35b82d104b236243888d8e86f700a40e1801b04120d3a168c01b037e06f47178de3041e37e2014c1bf003606f410585ad0412169c31486bb0382251c168833b0996245c014892085a3004400b801b0412134c0488109037e06f410585ad0b4e18b422084190c521ae435d8dd91c16381470684571c0500a672f80288387006c10485ad00520e5c0e18b9507e614ba15ec01b037e06f46f38dfd041e38ca0e1c3dd06f5052e07a81b08187006c0df81bd003b386c6ee820f1be5006e1d18907003606fc0e081c3037a00741cb8b950c82008c25e83df07ca12b411c86bb0f2900761d181ad0362004400e82bd0f3a1e641d0846701860b440a542bd83020e8c483801b0382070c15e90ad09590e861d181ad0362241c00d85a7002216cc3ce87990e7a030c202839b0dea119c1a583a11ee6134424b84ed1b6d119e483801b037e06f411c82370d7619521e6c381180d0e8e23381bd120e070400d839f04de3b3c15e83cd06521e440e18b950c82008c25683a3015a248421d892a88cf241c00d84670e011cf60df81bd0c4a4352233c1a708cd1ce63de825a8e5b09146194729873a0d42392c79921a60d3a389c55705dd1c361e78da48e0304b449046ff8db63d3a338ce631cce15bc33881948dbf0e6c6df46d7a03e0de2343c54d05dd1a0680b8e5b183919c68308d0e8c67124c28684f28c330f1c25644d3837e06f4269461783a2395a18bc31706220dfa30ac12300aa1e7a04fc055013e1e9a160c7650581184e156909e88af115c61a86a50c3118462a686db118a21fa2f6c00f001605ea178c12305e2058a2f4c03b1b35060e0c1906d02f1179e1d5856723d5179623b88c08bc7464467142db8782092414981fb0ea60e7c16d906d0306472216dc39f0ea60f04124817910ea0b6a2f0c3850ff913de19b851684332eac6c240af89ee02ba000c0010431084e2b082128baf159c60a45d18302456a2e5c6010f55171e1b5880a880f017c39c43c98af6101a051c3c9014517161dc8bf88b7f157464445a9807e19c229ec36d0a7907960db81e486070f0418141e3875a078a17ac74f05e9165e2bb8cb68093492402444319d6610c22c3c3812195150e1c090cc8a830f148fd41e78b9a079a29dc39122310a0e2e682828a730abc368451988fe120c5fe451791ba162225ec1c103861d541df837e895b1d4c90144a38782484a21dc55902050fd62d685a70c510f362d685a723c2495c047862686f7128c01443699ce6426218cc54f15090b361cf885485930e1434042bd873e198c5ca41eb809602d20f4c3ab085506ce1c5882a82ef0e142ac818a826b11b47c4412d825a06cc4a6813503d206fc0e181bd02ee0b3429c81eb06c20c7c38f895283d706f416681eb12e626bc1e68787134907ae1c283a523720af4017417782ee251c198891a82ef06fc0e181bd0a720d848bb831f0e3e0b240bb41e9929a04b42d38011003a16cc0f44135929a04b42d38011003a16cc0f4894d026a06ce09685a7002200742d981b30dea052c24e837b129906ce0968329070a07ac4a68903128e0ea486c922d005e20fc49786d3036507ae194894d0ab6068c47781eb12160e6c1b480c312a50b261d283ab063205c44d742158da614120f4c6f5029612741bd41b38fde14ea0bbc55b070a0f5c15e8f4e826b0e6c29c412d929a085409a80c3128e04b419b89170736242c3c389411da20b22096c94d042a04d4061855b02ee04b41cd890b034607ac477417794ca39ea09ac01d002e05dc1c281b3128e23ac49a8903075215b40f483f521b248b421682b5107a20fc0ac815d1cce1fbc09a41e9928e0ca419881e912350fd62ad838507ea236c096875e87eb0e143de90d912050f36532888086f712f424b80fe857b1b4c41f82bd05c50b361d583850ab60b321b4c3ab070a070c0de855b005e437c16a42cd805e40e416a4215842a251c2d985ad0e4606fc166832906f60c8a166c95307560b341fa89da859b254c1d585b30b5a1c8c1c281bf038606f42ad82cd005e0b5436986db0272264417283610736482c4bd81eb034623f2166c3ab07e908561c281c3037a08544f589dd135e27a41e683a5183a00bc41e883f0da61b6c73387ef13363c2c88f896102720b941cd89831dda068c4804215870a070c0de83ab042a302441e883f1cc61fbc7368369209e276c017911f14263a7c369813913220b941cd89c3018225ea10ac947065206f4198833b1356268c4b28705059a08521e6c9af066227a21b4c9d919ee26a2179c3871eba1d7a0bac54d029f0e1c19b884f10fd033675b8366819313ec5af401b8036251a017c2f307a9006e00d86d3042a0ca401485a70b6600bc37a83451242253448d838505e646e2061c181019100be0178215029e0d1406680c3005206b449a891710961e0c4a9414f819a00bc061801b042a00a42a1834b0dde240c48d8935125e057c0a740cd8052030c10a801b035a15c40178753065216b40df8017003a) (ReplayFast.packedGroup 6 0x221c0c6858b22ae273239ec6cb12a916fe2df85108e73063c36582bf035a1cbe3c289548bc7178c288472989ea17a2392c393129d1b2e288854f07d60fa43a78567068225242818927218a221c1b386ca8e2f124c90444dd87d60fa426e4713977e0dea388c38502be15b42164701878a1c5c3bf46f5893243b2161c2a1065a0b0a36ec44b0cba2262341c71f014519661d391328aa315f42a846558af6038c0cf4135826a203a2f4d0b31d39178e27d89368b7f24c428089488b7325543c489428aab190434345538da61f222a8c77f0d161e72288c2bf1279117e23b845e8a0b0fac1f48569068103b62c68857111103a607680e9002d03362a680cd10fd11d62098092857f11d415f892289c30f9c1f485b889bb447c2ad8d7c88eb1e44341894e842b39b43f7911f042a39ea15fc2bf125911862b8863288531374687402f8ab600ba20dc7ef027205da15fc42912861e1c21484e1057e1e344f142bf89c211d42ca8429057e0eac2308511137225744ef850513ae124c2a891b5132615c41c0841a8aa31d942df900d093914463c684e088c313843c684608a0b13f42a944e189c225544a785050ade2412282c5570a21118615f84291372068c23088fe88eb13844aa8475126224142b783850aa21d3c21483eb07d2218c3f688cf02ee129c32c875f129d11d649889490aaa10a432c894e88c311d423044e1834623c423082bf08ea249a22fc3e707d2117a214c4e1031e10a2270c9050dba068c4784429885224b4270894f0ade178a270c4e10f06253a270c4e10e9e2552270c559070a0ea41f583e9106e21141eb4429857e10a42ad84e10c9614142f489cc8a0b14141d484e10c960e1c3a686a107d60fa41468f4f107a20fc36988630fde39b42b6818b138a04e424e86548a0b0ea421f84e10c9625e41c3874d0d420fac1f4898520e223ec4e488f91e9e20f441f86d30db2218c3f786f50ada062c28289c489c30ea4177442987ce0fa44ac895b08e6138215fc429120a068c15f445f870e155c22f46b19d3e0cdc53242bf91e20afc3c686b112861b7449646f593821b744e842bf857e253a36ec47b08c108d636e82348aa70fac2b587051ffe413a22fc64b08be3bca15fc8f1057e255449687870aa6250a15fc55b0d620afc365c40b126d0afe1d587d9070e1d341f583e90ad6218c41a87ed107a233c470911f14260f54146875f240a413c05682bf130e19044be8d9d132d00be1d5838705aa085401746b19246069421489048aa70f9c1f4847b09c110a621487830aa511861f383e9225a1564230455392aa154c49646598f1a250a2a9c40b0ade0edc3a783eb07d2156441a88e11292413c49b44ab870e4362214c94f0d620f3c2a98931095615b421489368957253c25586b11292156c32c45538e9a0fac1f485530d96218c4678a4d12911b2e1d4856f0ada255449b8949149a48b446d83310f7a247407e828d12251ac649186838f26069c4a1866991e246cc4964659870e1d341f583e910c620f446790d90e7e451a32ac387240a195436c89c10c96274232ac9df1de627222f4c56f0a21166e325859889c3192c2cd44ab89c224dc4a789490956248c2aa8429126115561f383eb0db2154c7838a4c8853248c4a785710852124c2aa89550f0e250c2ad83a905de192c4964555929e248c695883d04b512ae2b8894908521e2c3c98955128615bc2558931092634ac3f681a711e24594776891323822432288c74d07d60fa439c852889c325244a7855b0ada1d341f583e9106a20dc41f886f11b2138438289550f16248c235c387075211aa214c4f50a22144c49b8949126215b4214894f0957154c25544298ada0fac2f484e110de155421445e98e0a178a255c3e707d60fa43a686d909562192214c3e907d610a44a784ed0e9e178e3c189548b6b0e5478a45b38afa450a2d8c1d10c4209022d6d21f0435169e6088cae866b0cd462f4597897a150675c81b28a5f155c39744ed87d20fac41a4075872601d2269c6b1115a425a265c331065a2c02195cb0f06562cd2262c55f0edd130601f91e7029912f62a5872e892f0a9c821449581e60a5a233c64b0e25115e24190b685b72c0c0a18b3c844b08942f4401180220b6a0c1c0110305110600885e2839700440e54231802208c21fbc01107ed10c60088c708143004405043f5802210c21f9c01117050f7600886ca8747004424a43a1802247fa1bdc01123210c0e008854085a3004426242bd802235a212cc0110b2d086e00891a28387004487d41c180223df20dfc011205506f60089076825b004434140e38022431a061c0110cb1024600890be80530044836401f80223be200dc0110b69005e00f8011803608240de81bf0022005c061809104360fd412c8029038606c4061c37b0052070c00d82090382030c1fa86b906a2130407181ad0a3e0e7407a872481c7030c014801b04120fd43c6812c8187038c06182598f1a00a4096c1c30e01030e00d852f005208240e180e306a20dec0e0812d002e06f40df821b018616c42d6811b1f26000c6df83030d3e096416882bd1281096601481c3003608241a882590b62169c33542bd8d4a1aa4718412d8052006c10481c306a216c42d3839b073a04b43348975136626d432682d081c7005c00d8209037a06fc10d852f06f600a40e180e31f26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41641008c6e859729cc23b8a8884db13fc8d541ff8e6a171c3c88b6514061cd42e387850f1e07fc56d826d090632f47458b8e84db42dc132c56716d907fe39a83e503fe01742e387850f22280c5b28b6d1612165c5a641ff8e6a171c3c8878f0f0a280c0ff8b650c8a153c3608b6d0b2e2c220ffca030e6a171c3c887850f1e1f8c0ff832503560f941ef83990ea60a9c2da824b24d609b437e8265178909b615381ed1b1e0c1c18e826586f6075c83e8bbe83ff171c39a878f0f0a1e4450181ff16ca19142a786c104ca12f45b64265910a221c73187ef03661ed463a41ff9406171c39a85df08d21e443c28727064a0f941ef83990ea61db4334826d039a1f3c13291b503fe0dfc28a87d91bea0b2c7158e071c5a36cc4478d728edb1cd42e3879108d206ac1ef84c1007e051c0bd821a8cd3097c82282e28bbf1e3c3c287910cd22d943f186450a9e1c9c6c791db0f4e177c3f0876c8fc7329c322854f016e1b02334c7910f1e19143c28727016a153c33486ef236a190436080b71b1e476c6c687a70bbe1ccc4578cc08d8332a465687e118a519a639385150fb2361c71680b70d8107b60e68e9704e61d94878412f83da007a00cc019025e3f82322c6450cd232e23ecc2cf16c91f2e5108ada8f871d2c2cf47359406171c0d88b2f0f860eac39a47c784ce0b923e1c78316d9144628882928f7f0e1464647b598e6405c63243ed8fde44b2173c85b07d9058e0b1800985ce00223d8c54f0fb11d16332865d00350af636982bd22521d1239ad13316991ace37e87351ef23e22304c6090c921aca3d5cc4518391e9e65e8cbb190118562e086148a5f459c75c852e8f4b0eac899472f87160632392c3ab0e49195e1d3872e8c2b185432b47a39e8e225a3d0c54d0b163adc844479f8fde2fca3b6ccc119060cb463a4747872213b22efcc5b18b21c1c2ef46c1995a32ac3838c7c86e315a43df83708c8b120c89c45c796d6280c2a985c7169a1d1c55283a9126619642338b670f0e2db42b783a908ce155c1c382ef1e9e0f5c3288645107a398c83a90970bd619fe360867e8e8f22cc56d865915e646cc8ae8b668cff19fc45487468eaf1d5c43a476b839a397a30ac8a70e8d03b60768614813f03b404f412181da04823b1c0ed0f491d2e07687b083cb03b40f2400981da00223a3c0ed10f1167e076859e8e7b03b43d145c78aa6280c59785c70f262d9c39e81a5154a47043a3473d9da22b6a2e3cb2f0aa6171c5018af3169a1cf48b387ed1cce1e248018b6c8b8f280c2a98b2f034a2a942e387478f162db239ec1a515491ce61cd8efb039a0524791472f874a310a392c3a718b51b2e755901b068a12da2a9c1b116ca2dac2a9878914062d9c8d98b4c8063401c018455396da2dac501856716d215342a9852f1699154e44288871cc61fbc7369019223e21fc73d8b1d0272154c5844669890611e46544611871a21322f1c2a71a150a2e0f7828b01aa42a22e3caf322ca2d9a2dfcbc5183e17121f6c51d0a461bbc8da84d10c820fb212bd08b0c9e03046ed83591e36095a2dcc83f183915461d58e5d180114a60e6835c8a2304cc22f42d38a9a01f416981dc89db408c75b815089c30e9c43844dd826619dc2e3845f80d205ea219c0dd0fde39b41f54305907a221446783d5060a1cfc6c943eb81da0e4c2ad911f031a3bcc091802b0f950bde1db874f1cce398c17b883087d30a9c1a2912487cf0e1c80c8e5b0eb90f4e12483c11d0e39948038a1b03fa06f21adc86b1a4d0afe2ac83b7087633a462840ff81da1b6c02a8e9f01fe2364091813f0f76058c5098e770fd109ae3fd88e11a1e46dc37e8155178903b607689490bc603b428889490a0616e2086c465119903b64a484330e7a0f2c2768511057e0d6c2a886fd07ce159408689b713621c7c4ce80ed0efa262c1968610821b14441f38565126e14442a782bf0e7a0d6c27684330796154437e83e904d61c7c086858d11221ef460e89a11312117c3be89a6821b14442a782bf0e7a0d6c27684330796154437e83e904d60f4c27080ed0efa043407a88f487a70afc39e835b09da10cc1e585510e3e14442a786fd07d209ac1c289a1131a0cc41d2877d07a60be435489c687d30d6c4a743e786b614442a783eb07d213741a0435b8e7a1e04076c94307ce03b4288852906b503b607685b98816249a0a5c14b19910d6e1c285110a9e0fac1f4834106b61ff2294c565126d14163f68885119e284c8ab858a87cf13b449140ed8a220f9c305847d01da10ba219c43312091386288854f08f21382276c4ed129e10cc36585b9120a068433444ed8d961cba219c5110a9e1ce421984dd0a0910ce21985be89bb1d344a7443388661d34276443387d20fac288854f0ad220dc46c84dd08661b4c73d84ed8e72253a26ec5110ad21ce409c84dd129d10ce39c872507d20fac288854f0ad220dc46c8739086619042cc89cb07d20fac288854f0ad220dc46c86410b3213b444385290fee1ef43a387391bb6349c4c089e1037e1e244d689b7183a279a219c5110a9e15a41f483eb09ea134427688870b1620dc46c87470e721d2c2cc89cb08e2349c4de89e10d1610cc35e474b8a22153c2b483e907d614a43fb818d09da221c2c5845b12591d1e39c85110ad21b2c2a783eb07d227b43a683930a5220dc27687f711b2) (ReplayFast.packedGroup 6 0x11fc77a84b90bea077c252862d0b4e319c64785cf0db6083225cc3e51bee223c760431d9b4a0f94009831d093712941084443830e004c3178da507ca386c702831d043b08746b8431d802621246d283df07c248fc2748e18822b073c8bc40218e8a1e52009c5830356004c0108da507be45240cc8115063a102c083c05b0126073c01b82730cc2041a18ec1150026008402d914908160c4e04981cf006e09cc35d8ec11125045600981991b4a160c010805b07be45241cb8115026a0c1a0f3c721064504d60e7803704de09cc1b99041063a1e540fb8665106d045601091490026102c053c05b012600dc76084110a71018e2d88325000e018c08340218b0606ac205802080cb2e045898e9f16fd008600981991b4a45242c1802100ca16c41ef80a7020f2314190841110a9029e0098da52292160c0108065117a3c843c7854f0f12475400381990b620c941ef8397020207ac10d80a10dfa22fc11f86bb0c3604dc09c80a70ace162c44288871cc61fbc3bb83530315029e5c08b131d062dfa050c325092621947d784110972080c1fa4065835600b62058199064a0f7c1cb800702220194050811500590286003871f101a1e52032c19907be0e5c59f823f039e07440fb8f21106e1d5c13a83130e8a00b609a8794801f05c42bd83df072e003c0e78b3f046e1874311883701421d5c3a2802d228a1e52010c40b000e004c8a48da50b060c9428d802100ca06ac2d8839700c6029c3c7810683871aec30d883704e9029e0e78b3f118e186c3fe406380c606640538f37062e1aec11f40659b4a00843c785830a360c94003801307be45241cb88ab117a0194083c563093501962d8920d03d6041c416853f0c36019405341078aee13cc2098fa1235100862c180132292369426b818702220ba443e8dc7000a06ac79088110f2a07b404d86130385001610482550042073c0838b3f046e37740c785f70c4e16dc0028efe812b124c45484428027004c6648dba8027160c6d29149012a079c205801280a7014c7fd401387be215c049801310f1215e0e78037035609cc35d885689933b9c264876e915300f401c84cc83cf02546d2914903cd229601b800b039e2294139903d10e9079e31283df00c2104420588a903cd02562c1888f0129231e2bb84f3118b104438c83f4901b158438c87210e8a20343b78313049a007a04ac40b012922b65d18b9b21462e8243dcba921462f3204acda50b0621ec6d29149115a22f42d88405012a160c08581eb118a369c76085d2918b16a424984e9099922f600581cf167e4a0c11b48ada2920442453c00b039e0ac459f85f7046d227e2bc8fc710a708fc6f0880c801b00340528f4a8c57002c0e7862a906f0dcc12683210e32006a315cb3f046e187476a40a5814a195225bc1cd0cd104467608110822b0c8c19085f70c560dcc157874504e1025604a85831ec1029625b80a4812b160c44788531b4a02543c7878922920454312c037106d0c1e2058092822b02b4183862502290c1e65291d51c32177c2b383070b16465c4434855855e0fd2429c40b1b4a042c04a878f194a0f7c8a491d51c32214c1b8923510ae1aec42a454582d6184a09bc27304ea07340e883731e3a20b409b4539839e224c788827285633b54406411194c6203204ac40b022215dc6d283df22920e5c2c184110826229c6d3819b113e079c8a2879503da025416087450e3214e204ac2730ede074404a8c490df1079e20984111d8221542bb846f089a15140f3862704b208e444980010562005a42ac41310a9229e2098411022236948a488a91992061c4538e189153199c44f88548ccf079c31b86670f0a1a7a42ac85504e504462059149030e38642088111101b08fc406823682230444453c853246a036c6d545d3847e08dc2e98876900720944018270841f377c6fa820f1c4922868e382748847386470984231ae1227670c84218842386a44dc5d510e922669039140912f13a4671406580ca016c11f4893839e08e2447ccc9035521f60cc81aa9093153c424487b83560f7c60b487983560f7c32a4875a02209ca437c1cd21e23a5a432c1ab0332470a42bc57b033e05bc088823f047221560e7809290a72bc427f8aec90a316ac12c484f952e1f84554484995660dc4549483b84ea176413746cf8ace2aba29fc53f0d9e0dfa41bc40b08e920b624c86cf223a006a411c16b1e3a0c5a310c6212401205623b87e090270b845df80d28bb70e6c0e6834522763744290c39b1e3d012620085db009101ae0358f6682a314840a846d98db23d3a341c5790d05204638f8134901b174c313480b89ce04d230cc2490c31201631086bc9007010479047fd89320fd238dcf850c62134238ac39f0ac2124c2bb87150e361dec3a286dd0ff3007c3b747f194fe29e43f08a408fd728f453687e114d112fe25f8a0089c30e0427042ed9c020bb472047e986e60282022c27504e6011478e47e583ae44ec76147e38ad220b2210c4211c251ed6241847916a10cae3da832b16460cdc57f47dd89621e9a3ecc27504e6092c0eb8f1d00ce19523dac32b1629132e50a8d3f141d0cae265832a8f4f0a9c19345498a9a152453e476d82de038c78e80aa8937070c24d8fae8d8316343ee81168c8b126436845df96fe14045b142cd839a0b32183cca516c22c945e58b7c8403)) (q (ReplayFast.packedGroup 6 0xb2c1ea8ad106622b8216dc2db0302146438a84651f110b6e07a8cc9074e0e14204813905060cac1ea884510be16340c9840b05b510261d382c8801b003457544038a960f262b3810790d6162a006c00d1b4a03d46648b2b1672152c1da8106801b0034575428385060f2c07a844303ae0f22006c78116562ccc00683f794422b4a006c3cb0af6369414180f5101e33242218fc7162a0fdc195834b001a43dc55c400d811200321fbc283079603d4221839f03ae09bc139824d0cca0fdc3b28f890dea08c21e4c39f04de09cc1b9876505c90d362b387a0864b194c3434313959a16f457d430795f6166c57b42cb874e3cb2163cddb15990ace2138ae485070f2c06380c50232195211cc08f0d95084e32786ae82fb00a413a41158ace1c0a083c4b5162a1c1c59a40fb95c2405c56840e391662e02053c33115d102865058a0d13e622344ff405b8aee146481440219e82072a009c09907760e5c12487570041001600980050b0645740d540138026369400283bb0492160c02d805d06860d2489887950ea63e3c32080231d1e0b1c109409980461ecc0bc405b800a160c6d280130356124c1dd8249072e060444c810521d2338c0e483e50d361a543ca8519003e1584226876f00e21954332850f039e045431382408027369400282490026026402e8343069212ec898913714de016c0508a0c8133160c04c81aa814302a40714099802612ec04c8005240e07242a782830ce6016c2c68a7b110e292c8f28a5a81333694002824900261a4c83980fd0f0a12ec50480d514a6281c04c847713fd02662a4858d110e39b415987e306a60ebc3af8a5e80c7282485e89f8800b018c6d280050096102c04c81cd06920b2c23a409b9cda0c92031cdbb0816160c6d28397000a0ef404d83e500c605c4009878f0f1228342a7923d094a0c8c37e82c502fa291452386db1471018e2058cc902e2041c031409b881636941de809b047200141a680130f12153c91e809914ae08444f8409ba2920c1c0098da5000a1e2450680a70a9e3d5437e840b1b4a0014009809b0a9e1e242c18a571c323b0400383bd0c420f2408080fb0626028445e8016879315ec274819e860f004c161c40b24790a0e5478a7f14aa0b0c53040a78762029a11cd09d060d04d61c984ec81c7285c85e8a108137160c0d58da5077a026c11c80050f1e004c1cb83e513e204d435d8283080648dc2048bdd0de618b424c8437143606041bf824b0af60f2427987d91b16038a201cda5000a08e404d83e5077a15ec106804a826b36941f283bd000a012c8c9857b033e0c1c09a420da2e60832159c4cb1431026e6d280050f1e004c04d417d858a05f45234239800a160c7b08238813719b450484bf0136294c6db42399b4a1e3c00983e505660734025823900be102c04982cb8072097c8c74239802636943c782b3009608e435d862522750ace25d82b2847312ec1f28239039a0ace3368a09097e026c5298db8846f09343fc405b859608dc85e805b08ee2962002c005094a0aca192d0490f3d0ace6d283e5000a004c1598403064a37dc10580610f9d100e5138a1d144a28ac18ec54b10290ace2bb8da507be0f9418e83251bee01841594325881618ba18ec01313e10c1e664916f06390ace3e78f9305da082a09ac8b70415029e1da8a3a814b19e439b405b94ba2a2c85e8a88806f1d64662402d8af2214a007cee91a3609c2002c583035600dc002805b000a004c6d280a50a9e05c41a380370b0600b420584bb0a36100c0c38e4b10221fac3f883ef13fd001605281711b4a0d1c1748037077a0604009839709ae160c0058135001e00b491e81870a3600146e740a5806e36948a480a500b6029a11bca8b08ee29d202dc05b060d029e8a4840b0221029611b808d014d00de6d28583006e15ec66483e5064a21e41de819f02d206041cb80a50f0a12b4221844d1d3a14647b784c1096e0aca192c397022a08da052c3bd0af6067c1f28cc9072e1e5405284430c4a102c44f40a5822a003201bcda5077a15ec0cf816f02d20f9466483970b063c740528785006d08de31588a6806f073c7608893046e00dc13982e3039e224c11b8325011a214431340a58af6067c0b4816f1e3a092c6648795114a029229fc2e30c4d0c9631b85f10d6a1a7a0f3c5d505c900861f28cc902e20c940f381bd0041079e0fe81e6864b09241cb88028027160c0d5840b0026338c0b492071b4a0f9402e83bb0492160c192853f22ba1e5425682b30b4a1b240e4818710ee225c3398e4d08ca14642a78e190bbe29ec591453f802609242c18693035514663a985188a731c7c2e245198ac2233225ccabd158a46cc56442ed9bc20bb2258cb7f15f21f845bb449b9592408455f444387c205a432a844d0ed90bb631482e38b9a46fa106c4d50f9e0b8a0efc5792289004e2058da5041a1e3c0c38da5041a077c00980990f1e0f9424d923f0b1a22147318ac515662fdc565420da3aa3694009809903be0f9424d820c83bf004c04c801303be110c6d287890c5e0bb428c83e51bed0bb600981df088636941f282ed04222122221c4b124c10bb61f2819902020bb410884b124a10bb691f880b10223b044088dcf05da2ada18eccc922aa19520efc0130132077a106cac9159614bc55e41df8b06110c0f58da50f1e004c085831d08f2) (ReplayFast.packedGroup 6 0x11b47b3921f0682047404b8fa5000600ec93243418b1a221c736811f00522ac48448ac8863f160c3ca877b0ce616344438e6d077e0d0418384a507ca16344438e6d0a960c8c7ed831f02aa05cc0b58363250212c4109802904de08448e2827486830efc1a042b18bfa441a109cb8b0b362e1a105cac7156a21fc56441db8b0600243ca800d077e15e43bf84e71c310676378814903b504de1f2820b1bee044601d8413012d02ae00683e50b0600243ca800d0b1a221c73682b1000e012470c84ff0d2e0674236841308ca1dec339888b0f720efc2bc83e3022204740448003090a02ac3338137042502ae190854506e602aa088c41311161ee44438e6d0222047c19082ad0052084e225821309222b3a158c00d0092160c00487950af2001c70c84ff0ef61a5c15844af839a00a489d889b10dd0ac61a4839508ca104c0ce8bc5243e0ac408e80890006005c24284af222e41fa27fc3bf0af2139c3bf44c186920e541df802d023e044431e83168963163444587b9110e1fbc3308213152912465708e9f15c511d62cd8ae288972b7c8448b7887df192c3278ae2868314e41a18ef10d2e441a178c58d110e39b41834009801a1e3c004421b82e2151410d418795da140c57c410b90d6162204acb4909fe2d8a004c40b0a921d4c2a5800d001213d40c985610926177c0c382f10302001491e80951f5e033c08542f18342061e0c38b490a0612c20c3c19309ea159c2c588850e2e213a004c2f1081600240c3862085e3102c004818705e2163444387ef000a033c5c8868685e3102c00481870b1a221c3f780050a961a52024c5830a363862004c40b0bbe01242a58009001a068420582f115ee2aa41da81dd0ce60b142b38589110a399c443874f0aee1c5c8db85ef0822067406a834108de04ac756434181aa10442b084a10aee0e643ad84d708de11d4223844b07720f941a0801f1c0a1b2c361876f1c4220cc3358733117616dc37042f18a9606841cc87e1152e152c3f085670b122214733874f0212135c5148533236e17bc208805501aa0fbc22382f102560d021f7c6731d390bc62b084a10a961624443885b088e112c1a0801f0d861dbc24886410fae3f442314049881600242a4804915ee152c2b385891116216457684b10d5e2bc2024c0090816160c28d85490a961f842b38589110e1fbc5ae8b431bb646ec1f784c1161a012470a40098a922bf45bd854908161b2435a800d03420e6426b800880f7376c61240098d92163444487b711161ee444387ef0ac2152c5a484b1155e254430583b321c201ec06f80dd178e19043b791b50da62c4c3a187490e5e0cf405e82f102760022365c4930ac215dc36e84750822139c00f83210ede0abc3a246c988e211dc64d46b58a922dec2c6888b10b2102c2a4854b169212c45b186af8c160fbc21746958fc20b1a291d0af216e1fcc291885d08c6193c5bd46939bb62e62343cddb1461188600285490c4219b60678d848cc3376c5c9463788ee2dea316c09121d9188605b80c1146d158e1da8a968a931e14006419383262d142808b3c894f11dc23c8a06864b102c8ea400d8a92003419283850a9e2d54577856316ae188455086fb0af6345c27a87ef0ebe062c36984a702722d2c268871708163ba441e82cb06ba2b5a310c00d064a36942b18b570ace15245aa80f519922c641f38b528ac718842c18563035913262c1879c808f011c264462b875e1c42010cf6f004118963308804866b0f3c19a45b5877216d2311c3111da508ae00281fe845308a4115443182123aba216c3a9085901b61b7806c81f30f1c07c4153873610c2006c32516a600342a4832508162cec55085030a9e0e1437d400d8c42102c1928549001a1e0459d8b5316ae11fc28189ff01ea332458c833102a51886006832508fb102c59d847d16a1184e254857a8bbf11dc2388b42864b375c006847908e215242ef86130ac618842b3832501ea102c6648b45168e0f9c58b4325800a282c4f9832513e918865c08b7f141a03d46648b27095216e2309c5df001a11e423885490f02102c4fe8b45169203d46648681162d17c672d90168bbf00342eac4770b9b11c42d8c40b168502ae05580168b4f0e9c1d58c548a2f153c1c285168b4b12a441f457b8ad223843fd88871a1e425c8db85ef0b121bf4339815501aa1ca22b1c0531b4910e61c98439110d1526595800d08e2143e2058b288997376c57244c195be1f8457244bb8ce611d676084e31c3d1136091809e864b0e9c19244378c961a1a129c39b06ba094c04d400d801a375a1a6ca2d147e0d34524400d801a3692129c1cd069d0036129800d0813160c3cc42db8f42422432985232025094e00685830f3a014e345840b19a100360068052806f2be4574854f0e0e12d2006cda5001a00dc129831905670acc5ab425381ea332401b800d073e0e9c2a7838505b6198c6038b57164e2dfc19882530206158494580ad0ede0d2c08f88cb11450b6e2c1879a84a7307441e88451cc6217c80b85df0b1900de01b80539b4a003407a8cc915f22ba460e884510be1634281840b15d900de6d2800d05b603d440781691992060423a85610a3200dc22682530ac2124c1e58181070a102421b8139108a217c2c684f5099e1bbc3b4805288eb0e1421b884510be16340c9840b15aa109c59d4437874e))) (q (q (ReplayFast.packedGroup 6 0x376c06082fc8007000c577854f003a0014001800d13fe2b5c0438b5117c22d5c050ced100bd021e001801d000a27fc006878916ae2b5c2b38325216d00760018aef0a9e00340d080031542000c5a9801d0103140c01bc40b16750076006803700062d5c00e805f8f0a2d5200ec5690b12221c73687ef2446037c06e9281000600745a88929021208cc1f540378a9e00740018b5108fa1f8200ec00d0f12000c5ab801d001a000c3c78b54803b0034001854d03422d4c550857b0fde39b48518b050a9a447c73d81390da61f242058b1901022cea004c3950686178a001c01d006e000c23c800900bd01ae2a583912112194c736807d0af600b201bc00308f200dc00ec01d0baa000a00ec00d0012000c238801d08162d1a00ec06b034200743c48064803b1e24557854b0ad20072035c06b034200b42a5861280d7159c2a5801d88721622001c009003a01ac00180b915f601ce2a582da800701ac00e8003001216f4523406b803a000c0028acc803b0024001801d00d601cc8508a2116f101ce035800515c646cc56f406b806e017e2de8a0a806f00144f9401d806e003400e80370006001400487710ace017c03587a115f501ae2978c1880bf0d3452340599bb627ca01bc003000a00240068789006e0164161805f00cb102c2e1405f8a960ed425e84b5110a221c44586fd1cc61fbc3ed806b215e03ea02cc037001a1e24001800900bd00de001854b006e0b0c1b8802d881600b201bc00d0f12000c00280090a9600dc1b880591529017e2c688870fde00142a5805f00ca42bc5d940658b1a222c3ed88870fde152c16286fd00d642bc032406b82e233245e280d51ec601ac2cb8c2080d71fbc8b340658a9614bc61190bd186d017e00280a080b3428455640378006001400480a080671b3c2c540038816000a00ec78915f9001e55690891529000e001854b001a1e2400385c30ace162c442801d034200b200ec5c3032613d438b4007800e0034001878900120074019803703422e9201bc54b03422e7408a8ba0806700340048003000e00cc00e803703420e542c688870fde1e245e7869307ca026a01bc58d110e39b43c48064806700742a583b503ba19cc019804b02363b0405540338066068455640338a960ed40ee8673058a1bf42c688871cda42240d083e307ca39ec1c98a950da601f416984130c8200cc312861b07ea3b5410186450fd202aa019c20b1d8202ac08d8210803b1e2400e8afd003a0edc01b401d8b1a221c7368789003a0f8c1f28065170239b4844809b15c900762a583b30fc612ec0ee4007801a000c3c4854b0342001c27a8193030e170c24985670b16221400e802d9556140c54f401d876a34ac89e83e50ce1001e00e858d110e1fbc00681a100061e240048007005a00cc1ca8343026e0d0c1dc854b058a0ed40ee86fd0ce6171477891070b561684025811b04b100ce2c688871cda06843c4854b155a422454a887b07260e5c16283b50dfa104c1f282d30d76228486e8fda805b001c00e858d110e39b400680030f1200242a5928102aa00b4032858d07660f940398884805b0ee41a182a722ee00cc02f804a800f00742c688871cda00340d083b900061e24004854b068e00b40888aad211239ec3698a95072e21ec00382c5076a077437e806b02e605ac0c1802900b2188c4118645223a02240e78087048101667ed82750d76012402c823e80d70c841918373055a0abc0fb81f500d504461a387ef03421e241ca8111026f1a4c04d8bce82230ee41a3854b058a0ed40ee86fd0ce6171477881f502d615dc025808902363f0c00b402d801a0024001801d0a964a040aa802d0b1a221c736878900ca00341f18009000600742a5928102aa00b41d987e30b1a22141a38e6310be221c1dc874f212e32c4338867304fe0a7c15682af03ee07d41af81110c4a06f401481c30d7904463f78ddb07260e2c610402d868e0ee42c18395054e45dc025822505ba0b7c7ca8e18803b00340d080030f12002400e800d07ca16344438e6d0012003457e802d0b1a22141db8073894a19c200ec3470b1a221c736801d005b22b45d183950bc500761a3858d110e22141dc878907c600741db8cb10ce20dcc15682af03ee07d4016806b837a05f2016c58d110e1fbc163401d9cda318c63090892146306c04d8c3e8007002400685830f2a000c27a8193005a18bc91f801d040204da00ec5790e3e01ac25283e5003a3684108402d801a068400181930926061c27a858300121e542bc80070a960034088877b09e6055401680730a062a7c3078b1680e72aac3078b22805b160c3ca857909ea064c006818702221dec035849309e605ac0168623001a160c3ca877b0af213d40c9806b092613cc0b5802d068e0f8c0c281db01120894116811d0e56208c6ee80730b46086457041db87c611b408f85a9005218f438d8317189e2cfa0c2c465095e061404482250e560b7416f84c71199061623684c1023e061493a402d868e0efc0168fdb0112005c08e907e82231e541df81df1d820f94016811b0157387c024c4e31b55000e00681a103b602ac31780490b1a221c736858300121e542a5800d063e08041f280030222082a001c5830f2a0c7c10082f10b061e543bd862f0af2000c088c01d02220842001c58d110e39b4003854b04264a040aa841308ca) (ReplayFast.packedGroup 6 0x3a1c407845f052505a62e590ee82b70e5c04a834304f104ae1cb809506863f92083c3531055040e1df828a81ff03dc0f7829a81cb02540724089854e0f141a2808881770a9c37780bb05c903c673687ef22a102560e6809481cb1d541cd851f04960f141538181223a02ec17286e90de239140e086851f1102ee0a4814706f603a440740958eaa0e6c28f824b078a0a9c0c0911d03b2075c0e0837b1f121f7440740899bde024438e81f70a11020633287650cba0e84103830280d719042ed405f978a171462580691e86300a029c10509ba338a01bc73d0fa100b60788085023d002638282c48007153c0168009165600dc0028ad7070627fc035800300a62d4424187d500bd014e0168009165601ac00186830f022d4c58c8b55074a1bfc3be8b04806f153c0298037005a00245958003070a2d4c3ea8aa101e6332458c8c1d108a217c040858c80a7000c035802d00122cac49486830f02014c5a98b1916aa2a840448331070e15a40ba842d245a12ac182815702b620fc73387ef0242065a035c02d00122cac5ab83ab00d600144ff87b115ad01ae0168b57005a2d4c0048b2b070a01ac04a8b1880d7000c546806a81430eac1d48bbc812b17c43ae4089874a0ea45d640738c16390a035c0091bad017e1448aa0801300b402f800515ae27fc0358b57001202845a8405f801200dc016807315ae01ac0d08aa10ad22d5c0048b510f9a017a039c02d00d6000c8388b5680d700b40048b510ace01ac00289ff08ae2b5a035c02d0006068455083b70212159c004892904f6153c01b80a90b161f8c56b8885110e0e3c73387ef031606348db802b089900de016847c80130024016806b1542068401b406b805a0024035803793fe11fc01b406b805a2d4c01680030f122d5c08483b712520eec13d854f01ee15dc3479085081615ec762844716761fbc56b90c50a06303c8708b5f017604ac04f40439d3e233c73391b701fe17ba004c789005a2d5c2b38009000a00b456b90b713fd00260d0878f0f1200b45ab8b53005a2a841db856916aa153c001858b096a221c3838e6d1632428c5828887110a0d0c4008009177500fe1e380f3182e05bc0b48cc9049200a4221839f1d9244da016c03f005a11c423c840b13f900b60168003051201ac01f804300e602e42a5852300d600fc02180730ace42da039ca0704262832035c02d0006481c01f80050a962b4457283b1096a1c1c5704043800600b401f804300d602e4039858303621e3c072810680d7152c1e48a0c8087481c00289f315ca12f44428e6301f500fe01f847108ee16c4001802d01e633241e38c1702d205bc01f847108ee010c0d0854b00a642ac205806b0386090c5948b170706376c060874f07561fb40818e6310620bac4e7404381e60f1c8ae8b43049200a4116908e807f00b400183c701e6305c0b7816902aa0684664854b007e010c04484f11ca102262a58089012a21ac2c5856704ae2dea04acad115ca0e141d28a7b0e9e159c32d86730b160a64443889104861ef43d482eb1811022659c8ad304262cca021d0711d8a0b0c3398b3914f62c5201fc02d00060f1c0798c171992014c8ae868f030e102c6d3819b218213a432a8089023e00fc02184cd04da3864201809484db01ac1368ad8858709247628029211e0a4c3398e9703c223045898543164d0a2634e81051af509662da82890ea1090635b83f2845b023c08f40658706422c1ac800c805b00b46eb40339bb62a52016c58303560194019802d04231e14556402d80ca00cc3c48aa904222a5423b823311b2217c016858c8423000c838803380ca2abc2b38033000a27bc54a820188f242da019c065155e000c10882010066019454a80651552084e2b3835a80672abc5558033110a398c80b816b153508463c78201800601941008aaf0ace2ab42a5858b0f42221c3b98a94840311c42058a9e80cb36ec03282110402175400182130a9615a42c588910f7a221c3f788851cce076c105835b15a6163c6208be315623074914815506522b4406a91008427084c032421996662ddc60e8b20840317542b482130f0a152c2c588871cda0802109d0710005084692180648417376c57041db9bb62b7a032c0651bad04fe5bc9205166501960328dbb0ad204fc5bd8d27110e1fbc265800304920e5c2b4813f16f6349c4438e6d0fde11dc1dd854b0b06166c5c0816b164e0ebc30787e302aa035479581db0932082c36286cd210212b2105c57709e6104c2328f61030614620edc6771e5617f4124839707760b5c3a280ad0e5e2c4c7c7805c827f076c4428003110e1fbc1dd87e70492398c73385ef236e04242a5827b1bb6343c37e8155121203ec5e28acf0e5e0cf409f813b013d0806225810708e9076e2b4854b0b16349c2e641c388e2102c5a4406b88162b52032cdd71b76000c3c7856900d601945c088871cda42243b98ae480d715a40e1810708e2102c0358b46820f152c08341c3810e135c5718ae112120eec2b48393026e0b647338ad1236e17bc40080ff06862b3a0dec689173d064e1e08f1482fb13548d840338a9605f4019856708ee2f220c3c0f72245061606183f282fb349c554417388ee193c825416b81ee0042032c54b00ca162209bc3930a96141208ac34300b904463f3914e810f0eec12490aa803b11dc23c8a42801b)) (q (ReplayFast.packedGroup 6 0x1ee44b380ad119e0e4c1cb874d03420f9455380fd024e2bd42be80eb158618343568bc70ce62d043bf802d01ce466458f80f11616402c36d83391c1d03c66df826704bd03ae5b883bf02722d3c5b98b6f0c9603c4585900b0db6008c5e38e0f16820aec196808f005a379c58f811f0002073c15680eb002d049e02c8b73169e2dbc8d99071140903f65b883bf0046399c1cb8b6f104a09d41398af504860ecc418857d01fa2b0c30682ed1c5d03f612683730eaa44ec0e881cf16160a8458f81c11fb60c840fa8155104606542b68b6480e716f456e4065a382019202cc04f00b201cc07e8b5115ae19340d3810d91ee27fa07ec04f00e6016407e805900e6069c32580c112cd036e484810904f6068c16d8a94818302dc06089f280e701640d3807301b6069455040db93fe2d443c58b57238245945774073834e01cc02c8a0722ce1fb473380db034a2aa206dca070f162dec8e0900315ed01ce02c81a7021a036c02c81a700e646cc03240db80b2069c06d810d834a46cc4f740db80b247040d3805900e71e2c8d98a0c80cb15bc32583930b36259c75388cf11b202f44878e670f7646dc2f7844d223d01665aa8b7900b22b8c0d38a0b08f602e433640598f162e045bc81a700b22d54505916515f60eec12487e70fda0f9402e81b3162101660d28aac809f1e5c3aa804f16aa2de459b8b7300b22df40398a0b01b62ab4032810d0cb22bea086c1811d0e2c448968337206d036e0398a0b16aa0ea4899407396f22d54032830516aa2de40398473168e0e142ac83a916fa41c457d83d7107e1fbc0c6845308b602b442187b9107a399c1e28575005a036c564860d06761ab433981df0efe49445b586fd0ada0be40cb81950502136c680883481b7023c08f80d5032e15b42058b6a80e72d542ac838507522df41eb883f0fde062c09c818d015a210c3dc883d1cce0f142ba8d130b2a164c70c807301e22c448dd8b6101b62dac2b684fd032e2d1c06a822c81b71d5408681de80e72de4564860d1d42386c33982e32341016659b8059060a2de459b8b5500e6019657183ef00c901ce59b8b25074a0e1406d83d7107a399c7858b6b16aa156459b8385164a0e945bc83d7107e1fbc0c58139031a02b45be8331024e2c441a591bb16c212742058b470c6211cc0394127966e2c945be833115f603c45648ec1069e43da078c39b039a3a5c89d887506e6079a06dcb3720e2016659283a505a62d52027c79d062e1e5c3aa805901b62d440938b5305e20ea409f83a912520e1c2ad814f160a0a9c1cd815315de0a3441e883f10861b6473387ef1a1603c440b8b4b03160ca41a281c5042a2af45a6860d0ada08840ca8197009e06d6091812082a70e6c4588153107e0ca4255412785e22c641d28127027f2b5c2ad843e824f156c58c838716a61d740a78325107d036e3cb831700b2036c093813f03690c8e19b8ae6836b068c2de8a94827f41c409f8b7715ee2aa41d381b5161a0c6e36d8337052106d61d382a7051220fc0da413f870e3bcc46d87bd051a0642093c5570752049c233841d15bd049e1d48557070e1d3418d893f16ee053c58682a7036a20f441f8e670fde39b40c5818d027e408c22a8b5d042a2d9c2b68863032a065c093815d024106d61cd838707aa31041948ac51bde073429840db8f2e0c5c02c80db05b22c841d28b7704320cc441f862b245a2d9c10a8b5c81fb16f456f40db8aae0e1c77988d911b61eec3de828d01b603f40c8c1a3152d03f60d18a9b074a46e4796832f1e7a2a54549839b039a43e477540db91b61ef40da4059870e01645a889ff06822d4c07e8aef051a0e9c41e883f1cce39b48118b4b01b62a841918b5305120d1a06dc0db221a06445a681550e3e118207ec05906822d444ff832316a61d5407e8aa103023a1c1a3c6b1160903f607e8b4d0ada39ac06a9072868301645a889ff06460e1c58c83a507ae20fc5a986b1064b094c58243239da22b5a18fc215169501663aa8059140e22cc56f831f16420f145bb832515520c8c0c08e87161a46f4896432591662b7c2ab814f161a0a9c2188e850647196457b431f96ee0e94198842a80b30e1c77988d911b61eec3de828d00b20c8c89689f480b30e1c77988d90f760c7c02c432386360c7c87489ee863f0e1c77988d90f7644b218dc3a908cd0c5e3cb8b3116562ccc8d989fb05fa2cac2ab83930b3623643dd818b11ae1ee446a87b7119e399c3258967016602f405691b313f616f456988db0aea1d348388aeb07660c5c59a831b08e6114c594831f1572023c08f80d5032e15b42058b2e863f0f141d98e67123e1834356867303be1dfc59786fd0ada06540cb886302b203b413f848b09b61f7c41c814505721d0a18dcb350766412c55c831f165e15b418d8196863f2cd40ef86730d56182c287431796562cd42cd88cf1cce2c547858b2f11ae1ee43258316863703545e385f9023d0c5e5e3850e860b068c55642fd83462a72178c1a315410bae54b890f05b746dc22685ee85b3068c55442d78e0a197a169d13314150b0e5c0918516490af619482bc85171b94375830285130a9c04a839b01e109b68da86ef0c720b7c0008eda842715843778c2a840f0d148bb41c38b02028c34680f3092a0c6c4074187879614444074175868a12da0b7c3cb03021d54124911301e6) (q (ReplayFast.packedGroup 6 0xa9c835824d1bde07dc048403d865203ac03982a70139009e007808f15fa15641c283a707ae20f441f8e670fde0634056811f0346035455781970ada102c5b6400b805a009c0058a0716661e0c5bd83ab22662d42005c03d004e00b43c1800b16562d5c55e8b530756310419d883d1cc6209c8278b4d008e0dd45504047849206041e3920719c612b458c8155053e40c201ec027005a026401e8b511666281c5bb839f0f062dec1d582490ea610ac19b8331161a064c590403d805a1e0c0058b2b16ae0eac1c283d7107a398c5a9904f169a00f455081c9240e19cc8b18b18807b47d468787071631009e01687830346009c01e8b3316f62aa45628b770676302441e8e631dba343c3838b20807b00f4013c02d03461e0c0238b7b004e2aa2023c02d034609243c1800b16562d5c5508b5309462c64020c7070f5500f60d18249005a1e0c0058b2b16ae2a84050838507ae20f407b8e671cc63b743f3833f051e448a013cb7723ea2c848fc8218801700b4027800f0abe16442ca800b004e011c12481a9078e00f48bd88d11fed00f61248181078e12b41cf80670492395c7518041044e00f2013c249035206041e384ad073e018403280270cca019e6718133020a0f1c036840b053a0c443d64027873e1dbc03380271fd609da033c75307fa46d42618dbd1fc609ca032c249014e0ff40d383c703020e7c76f80770492029c1cf87530ede3a8c00f84c3089e032a030c1a9078e0604124839f0ea61114030806509aa077c6f687cf04ee1d9410684d100fe393423d89fb141a12fc19a806680ff2cd45bf8a09066a07a2032c3c704920e7c0d3808d1dbe019403bc06d0e8a01dc07c406d878e06040e58ce3081601dc3ab87ac80cb09247518271080e00f67908292801716542c8802d009e003c2af81a3007a3e14023840d001618a2023c39f0cca173c3b7400b873e011c005840d00ca47c403687650e8a03dc207840b023e00a4393820280db09247518271023247ca005c183001601b2032c1a7073e011c20682490ea604bc03281cb01ee103c232811f1e7600a2032c39f0ede09c40e686f908ca1b1a023c11b023a023c75182e322f6375414b403d849200b41cf8753007a011c21a807f014e0ff403681df00ca03bc5638df701ee00447cb40ef81de38947188e090d4a1cfc71787651c65029e1cf903b004e20ea032c3fb00c901fe21a810904921064016839f0412069c81d84a107fa01b403291f100fe2dfc0538aaa80ff03bc7128d751c6201fc35287c51c5e3b843b285071c66135c39887271c6903be35486a71c6e38a43b2873b1c7501b6124836f03061cac07740678ab20b52023c249073e1d4c222806102360474047808b00da0044751826f209a077c7cb908f0eca0a5c1b585fb05c2069423281310a8d00f6124802d073e1d4c01e8435008e019c5638e1b1a2608740ef8e0480cf09241cf87531c3604fc3398066827f18345658ab915260e142b790870e820cd41988d4503262ada023c249005a0e7c0d3903b008e2dfc55591f5014f2c8c8c2840b16d101963a98064808f011c033cf310d45011e2fd804680cb03dc23283a2808f344c79484b30c76007a01ec249073e1d4c222806102360474047808b00da0044751826f209a077c847876506d639341708b3516fe2b1c59181390ab20cbc16a402196721964506400f80ca16540078153027e016470c8021007a182c7c28e1a807b2cd432c8a08804310842fa8066801f165403281a3039e11cc01085a1001e031c08e84050845003e2d08473034616541cf855f014e003c7748047080a10041b9836d04e600f43b2849d18963e142ff8603171a08ec1938ac115262b2c8c28ab6814f17d4239889c8043068c0e78595073e157c010811d0846003c7c682371fd9019e1cf86271cf21994262405b8bba313c02d8416804314fc0bc87530042090c1b9824d0d3e1a8c3b2874500ce047c03084170c8a1c6479780ab014d00860bc839f0ea609d413787650e8a0084033811f00c2089481980ab1c9a2be2033c0671f5e126420b41cf96522d2454f8aed012f0e142b7855080cb025c03241a7873e0882032c2490abe16440d483c71dbe0f1c04c839f0492003c3a9806508d2105c0e48ce308ca13ba09fcb2916921e944fe4065849212b41cf87531d4620ec32e8745211a0abc195834b00c9025e2ca81a30abe073c2b980f7012e1a6c09f409781ee004404b80ad023a079c0d342218cca185a0f3c39f0492003c239842283a310ec59c409781ee0e7c12487531d4609bc0bc883b023e19741608745044a00ec0e8829306d6079c0ef904d012e37ec17041e781ee047c01d823d02f2020c00b820308ca0f720efc35103260d3a0e8c11b044a0a5a0e7c39f0492003c2af80f7002204bc34d829703e6448a097c39f034a04bc3b741a796522d2454f82bf162d06963b28f6d0e89054e239847b13f904fe3018296824f17b467140fd96fe0cec56540f195d62be419d8ab280b32bac57e83ab00b103ae575832315f1029e5758a9715f22bf45748385183a0bdc41e407395d6029c57c40659c06381422c8d8280b32bac89989f4809f1e0c016c059169e2dcc039804f00b22dcc5a78b6f236628140168b75242a46cc032402d80b2013c5b883bf16e62dbc5a7859b11b21eec88f81390c9646cc502802311ae) (ReplayFast.packedGroup 6 0x4a2c5ad83c301ea052c1f08b6502aa1c142b5918310e6420a01fcb311096052c5b2403196e22cc41c38b1f0eba094c41f402d8ab20e9c19b884b02ca10ec16a883d017a02cc7338e630079007e57a84271661004e8818bd68017007c0058b4f005a2dc40188a05016a2c2c3c28b750e9e00fc0278af50776092404c84ad053e016c5538013163e0ec4196838b03660bec3f64013801600b45a7801f006228143c28b75007e013c57a809900b62a9c1dd8249095a004c029405b8776092405a8b0b0fce1fb40d9404f803e002c5b8802d006228143c28b7516de19e41da80b516162d3c23d83e5036644fc702403f803e002c5b78b71006228145a7847b016a2c2c56e864f017200fc561802d0f0a2dd41c4804f15ea0f94067855907b600346c180d504860cb45f78b1e809f02e4327804f103100fe825881d038d00c600f81a1001600b400f8b4f154e2dc45b7803115ba1e145ba803f077603dc0088b1f1e4e2c2c023c3e500b900fe5ba83b70ab22dc41cc8b6f15ea426433c88e111c6239447386f70fde20a441087b90ffe05542f780d501be037401f8b0b07320f941ef8047163e1c1c0f18ac303da288c25b4047854e1d440f0828504860d5c256818d015a05e201fc7ef0cf21d3c2ac893907160cf4397874b015a00fc32086490c86116c13a86070486167c15187a8807f2f1c3568047168100c6327838f1442376c0068af50fda090c1dd80f705321a743f38b74803f002c00f81b0804f1444256401f804e002c5a78b6f005a0184598838516e2007c5ba83ab1cba2cc41d5904f16ca00fc0a591d115e9007e1e58b31070a15645b8907115ea0e9c1eb883f10861fbc3dc8c5102ee02b409c801f05062d94018864108b646d489d8b5b158631fc27c860d1d4244ac17c4031a0e203d45b88bc7168200c433986ad0c0a183411c8ac2806300d40c0839f1f12369c206803107e602441b987c6803f0e148388af5074e0f5c41f87ef02ee04e42ac8c51015a210c3dc883d104e03d41f081550b020e7c3a98b0b23762d6c2b0801f0c821dbc37286eb04623e2437e8315110609341458b1e803f2f1c5a0803500b615840cd840d003e1afc0384061801606b202dc6730d5a011e306822d1585009e0058b3116de2b7412b8b4e801700b43c8802d00161e0c0138b3316f60eac56f908b16a1009e023802716560fdc575404f8a3a22ba013c047004e2b5c577804f048a0e0c2a88679059615bc2b5883d15422d3440f82f50e5a474c58c404f8f062d5a013c04704ae2b343c183a7070a0f5c41e8e630cb227cc57290990346009a023c04716562b4c327804f1bb60e3c3f687f3001a398c3dc83590f062ce459a904f178e143c39a404f808e068c54e8b2b0f062b4c3278ddb0fe61ee43f68e63166a2ce41bc8bc70a1e2cba023c783008e0e1456b8b5316ae0eac1eb883d107e398c3f7904f169a013c4ff90af0a3a0dd483a8aa10e0e481c58c404f8f06011c5ab83ab16a60e141eb883d1cc6413c5a68e67034603dc55091b7212e343c0aa86730dfa16542f44047809e011c1d58161018220fc3f780598ab23142027c1a3004e011c47c883d107e399c3f783850ab2376c0bb818d0056036a023c25715c9009e5578a95001f0eac845400b805a002c013800f16a21e0c5bd8af716ee2ccc5628c41107a398c1d3904f107e1fbc733833b127e196421d8177140e02f405982d9007b46dc2f78d0f0246037c3838162801f009c005802d073e00f45958aeb1572013c0078559167219e459a860d008e2a740d189fb08f6387c79f8e1a808f2ae459a860d15d62ce433c874f0abe42642b786f709a6238447188e50f6e1ee4356840b0c821144597876f106a1c1436984db0e8500f6013800b005a0e7c2af8783007a2af45a98aef16ae169c620833b0c1a0e1433c883d107e210c1b48e710aa2398c3f787b915422d3428e90670eea31440c586ad16321bf405681390c8233241e181710ede09cc080821b0b2a102c85981d70822016a01ec783001e011c02c8061007a0194033c1a3155501961d3841f074e413c20581a31549018601081a3155d01660238097008e0e9c20c895116fe2b2c07e81d10cb2310430680bd016620f441f88431cce1fbc40b87b902ee102c5b6856d032e065406f80ed0f8201e410f82810d5a116c750404795fa01640788109008e0642013c00b005a009c5a88b7716662bdc3c18b7b0cb2281c16c8385074e0f5c2b9856f074e20f47338e630bde46dc3bc9075230603540aa86730dfa2d9c0cd810e804f002c016802715de2cac1d38b53070a0f5c41e88431cc61ee43c18b570cf242648af8aa1169a068c4ff840b09022cea013c00b005a013c0138b3915d6247c104839f0abe003c20c855900c22a740d189fb08f602dc45786410ede102c0ff915f11c223943f787db04c606cc08981171602036406b80250dde2cb409e876280c32bac1cf9165213227ec47088e7011e1fbc3ff85ef01aa102c08f8b2f015a46140c4872f162a04e40ba8b00804f003c0138059004200f61c285510ad6102c39a4027801e0e7c0478027075600f40d18aab00c20cdc1c2832907ae2a6441f841b096d01860078027011e00f455583851ce2102c552403d8212011c19480970079011e0c783ab06d2156416a8c09087620f405e8e6705d500f60758073007a))))) (q (q (q (ReplayFast.packedGroup 6 0x1d844b388cf11b202f40598e671cc61eec018818a803f004c005800d003e00841d5802d005e03c401e402f807e155c32c8387075628244f8833b0db239c4500802f0e6900b601083ab0f1a00b40288afb15f227d405b831b0856259c573806b00e501461d5803f22660e1c1d58a0913de0c6c4fb839b039a0d74470883f209e1d74604873513f20ca466482a7093e01c2016c56f005a2bec57c8557029e0f9c5738ae90736073415383450a6d00b60168557070e321c68b8a0910fe29343b0875f13ee280432086d30e710086028802115f22acc4fa8c4107da20fa028c78d00422bec57c89f50aae0e1c05b912d12ce1fbc3fb8641107e236c3ae887f15d2176c57340218f0e008201ec42b13e9007e009800b001a1e3400f8059007a0c1403380510676068c549405187563024028843b107e1904056845b06ba01dc1a8882f114500f61d5874f0ade01942ab8387007a2be468b80610ec2284c12d84550ae620f47338e6310c616548db87770912137c6958b68807b155c1d5814f007a03c4573843b015a01da01ec56f07ce0e1c2ab8d1700c21d7c0bb86d3027200f4194833b066a125c55b403d870e018450980ad0aae053c1d5803d00ee2452032cafb16fa252c564833b0079016603280670f1a019418281910f1a0e9c18d806d00f202b402c843b0fee0cec07e833111b62a4c55b80e5093501e61d3831b00da01fc03bc39b06360e1c3a6922d00a20a4421d83d50c821b5405e883f04ea1fbc129824302ee0ba403b406580ca1e1c5bf40658f1a01941d48079015a01fc21d40798aae053c1c3806d00f2094c41f875d18822ada03cc39b05d201e403fc78701f901e62ab814f070e1d341d4922d00a20a4421d84ab0c821b5405e883f04ea1fbc121817700ef1ea409282a50f5e0512036c787162501963c38b80803f007c03280670f1a019418283870aae0eac18d8077015a01644b3843b0fee190419488db0ebe1b4c404806c80ef1e34032830507560c6c036913b00e21904194805080e3073474b886f084a097a036c1a3153101961d5874f0f1a00b42ab838700ca2be468b80610ebe1d8450981770c8202b489d8b0f04b623a415c883d212e20c4733827f0bdd01962ab8065015a01643f687ef0fee398c41f88db08d6343a032c56f07ce155c0a7806515d22b9c1a282a707360734298886e80cb155c0a783871a2e01843af8761149a05dc3698641027244ec58382d7093a2c22016cafb16fa252c016838516220e6c0e6803d06520cc459282a705ba04e40bb8061875643fa01ec559075610ec05e80b318120b5441e8e671cc600c68c1803c803f1e343c38afd16fe2e041d3828d063620fc2948b12801b004c005800d00c22cac3c38b5707562b5c00f89ff1e5a20fc3f78eed00610186030801f0f0e019457287a513e501963c6801f0f0e003c0718a0c803f007c56b878716ae068c550856f165602845a9878d16aa0f9c58c82d7169a15c40328b4b09261434695922480cb29349168c47119d007e00f806195a61e34027c5bd166d007e0d18787003e2b9454a85590f1a2b8c570856f0756053c1f38acf15a20fa4558833b245a12ac56c883d107e0854731904f15b5007e00787871bb61fdc46d878d21122e02006c0130016007c0068b2b15ae2bbc4ff878d0fea2d52006c787001a2bac566800f15f900360278ad3048a1e3459b83910019013e01f82050cb227ca01fc6590f1a282a00fc0130016007c3c3803f16562bbc5ab85a7051a20f441f8e6316a639b48278a4d063e2d3201fc00b0026007c0d18787007e155c0278ad315ca2a545708d17149a451c56c82d715b600bc10a873323b1013e3a683910ca60914102891f153a2cd459c83b32112233c46b8e671cc60bdc418881b236e17bc82782610252037c06e80bf02c500fe2de8acc803f004c0d180130016007c018c78d16a9007e3c68b3715c62ab41d4908a8027002c018801f22ba002c0098031003e021c0d5401f80262d3c00f8b73009e2dc40d08a05016a00fc585404f95ea2d3c00f8b730026002c018804f16e22a9c5858061163e24e43c48b7520be1c1c47088e702fe1fbc73687ff01be46dc0ab9021024101861cb83430f122dd404d826a809f2bd4553838d0aae2dc40278b1f05420cb43c48b7504fa453a027cb710db60e342ab893905d21e245ba86d700850036329800c80632b745a78031003f004c3c7800a80272d3c0058b710026281405a8b0b003e2dcc01fc55710fe23643dd81b2803f007c5988b7100162d3c0098a05016a2c2c19b803f0f022dd41d5884b02ca2d9441e8827240e2c7c150870705fd00fe0058b4f002606ba00fcb4f0016004c50280b516162cc41c08af5074e2dc419b83d1107e1fbc0d94013803e004c8ae81ac80272b7400980318b7a2dca009cb3115ba007c0d6878101e62dd41d5801316e233245b28ddb22fe413a00fcb3115ea0e9c0d6801f15ba00fc5b985570062013c3cc405ba10e2384194809a80632dc45988b1f220600c490882f2809f2dc4598838706362c2c144839b054e039404a883f16b60f548178329231500fe00f8add035a2cc457a83a716e20e7c3318559070a1e045ba803f163e440c3ae843b05aa20f405681391cc609f413a918305420db45b28b0b01ea1f94221403f96e206b400f8add0f022dd457a803f1616) (ReplayFast.packedGroup 6 0x15943ad854d0f6a162c44388890fde39b43db91671426447c73d859916a22d4c58c80ad02721b4c32084fb0e12121c25c833320b9023e037877d1b4a0e543c283e5011e281c50589f304661d341c9824511ae236446d881b0f7614ec88f81c5027209e416e89f9053e0eb441c408f9b4a01bc3c2877d011e2b8c5bc8a2116a9023e2c18393012e000c3da85530aca13ec04787cd013b213456b409b83aa49a204bcb771da22b8204ac1db16a1023e85c8ade811b13ec59a407389f601ca043c56709d9021611989f280e32c8c8108b1a80df01bc01b807080ff33dc58a407180e2000c2a781a1166a0024597407183422ce2037c037010e01fc038806f0f1e27ea037c567000601bc1158b4d04022b6a037c07f0b06021427d8b5308f202dc25e888b0fb601ba042c07f0ace153c2c182c50b121c1444587db16a611e405b806f822e01bc0f5407180fe159c00185c700e227fc50581371cc6460c5044071810a13ec038852f16a5021635083b50006153c0ee82c50cf619f4385801f0ace153c2c488870fde42e48b3808480ff0ed4001854f011a2d445038b6708f201fc25a408d97c21f8425389fe810f000c2a78a0d16ae2ce45b684790aca162c44387ef22ce2e043c78a0d16ae000c5b685650a9e11e42c588870fde098c09c91671702222c3dc87db110a21b485b8ae5077a02dc2bf8b7b12ee03540cf8155010e02bc5b14087872a46d432083e516fe412c25b8aca810b159c2a78589110e39b40ee874f072601f43af859d0c2901fe3828b7680e313ec5be4037806e2b9c03f83a7006e000c584856509f601c2004c4fb001101fe01b8b0e80af11bc26c9068806f00dc02b8181000601e45798aef199a221444388891122398c3f787b70f7a175c1638e59183a2bf41cd813915d20f2c1538289012a447457d827905ca02243c083290da62acc84a8af680f313ec579405795f200de386803700fe015c1d3838500f20e7404282a7010e023404a82c907ae04e4420827905ca1edc15e408d80060e141d383d700e220fc2b287ef01172d346ed8ada810f06041ce8dbf00060b3c0458095049602ea042c003010e02142b28b4d163a2d9c23b84151839021e001854f074e13d427d8e8b059e2d3458e8477183a0b24541883f02720b9a03fc77d00af0f3c2c1879b00fe021c9458003059e153c331839d074e02345b685650a2e0cc407e8057164d023600182c5217a1c140328b1c810f022c04382b28117000c27d921b084e2d32043c567010b0e9c038407f879e102201bc037010a0e9c3c080030a9e2d4c5bb807f16d102163be8079879e132201bc70d006e160c1e780790f35020e1d3800316ae2db45bd854b00ff11dc2b28a8280f3016c5bf928b0a9e198c1ce800316d20b3c162870f00ca2c8a02dcae1084e2d4a01bc037074e000c5ab8b8116da1594028c3850a9e0144177845b10e100de2b380370e1a0e142a88b7d00062ddc07a83850ace0e6c1d3805b074e01e408f8fdd0aaa1af203cc11d0095016e339805b07b100de3868385021203d4570857f0a9e0e9c0c78245084e0b2c164883d107e207c3f78c51005602c403c80370ce611bc0018b55169a111c5ab874d0a16197c2b284d910c500de1428287036e00da03cc12510621d3c3a68b8080ef14541678e1880e71c147aa40718a9e1782036c08b010a005a035c6ef039a0e7c74b837305ca05240a380e91e3a3ec408f4067873e07341a481ed0cd2031c03582a900cd01ae1a481ed039a37bc04e86e70dda093400d811d21ca41aa033c14d236a1bbc0f68def00520aac041874503f241aa011c39f0dde46d416f86410046000202bc6630ed609341b6928b0cc644ec0e68345018e148487880d3012207dc103403780ae00dc0704065878603d4030816d02ce00a41398275023e00ec78e406181ea0f8202cc343054e48bc314917b0be61712028c5590f7d01162b0876f05160106126863e807f0f142848ef105621dfa01ec24b20fd00c622486750c86091c31a402f837206ec418402d876e158a009c6db071a1b5a006c70f1645002e00680130f26002a010cae10e0a2b6a00fcb7d0e0a2daa006c0130016003400f8021005e00840c78b2b005a06a2017d15d153900b63c68b370aae1e1c59c81a3153a2cd40168b1520be409c4708253160100b612483c10222399458081fb0736060c1e94021a2ba06a4347915d04921e1c3c680f721560a5c0cd836b06c20f043018f970c4a0fd40108aab155a00b454d402184920084017856f1162238441f907518121bf4194832b0da201c41fc876a805f2dfc593802d916216e2010cb8116fa0104592401f8026002c00f878d16aa2bbc5a98b2b074e0a3441e883f1cc639b45268b4b0f0e2d5c82782151699007e009800b001a007c0168021153a060459a89fb0f1a2cdc2ab8aeb0f0e2ce41da80b722ce259c3f687f70c82398c46d8a1b209e21fc8108e7b0e6a2c0459686d3073615742868493119a133c430814708260112016c2fd00432bac3c68b370f0e2ce459a856f076a155c3a6891f004215cc0168b2d0aba00f43f780311426144c22a8869005d00f647087fb209e343c8db8b2f0dfa055431940318726155c3f78e6d06ba062c3af8ee902721b4c2ca84d0805f0e4c14a402d872640bc8118141119e399c73185ef01ba00c2010c3930aae)) (q (ReplayFast.packedGroup 6 0x1341098373054e44da026c2b50032068402640978dda1b9c04882d1173d02260e98c8504bd02163aa87530f29019e04d83c703021e5439387530dde0dfc1708e55028e1f4c29e817b00ce07cc2e9909080f30d241ca82a704d207bc5f78297049e3fbc3894071878e060445a809105c1019e0f9861d047d0136671801d056a006402e84d7059e160c28a8395078e0134153805920f61d9c0be8d8b143e45ac4f8404d8bda1d9c01fc3730a2100c63f7854f2176342c03c80a6803b00740d0800303fd007615a80191b4a00740018b4d00462cbc5b683ab22ba422c56d402381e616040e188b90d1a028c407837306ca0a5c44a860100d23b94172880705c1007626482b5003236940798003169a153c5978b6708ee095c56d8011181a05bc58e867314f62db200cc01d01661594012800900e20ee41538343006200643c780230a9e0ecc01f84a1009a0d9c5be8b7f16a632c409b404d910a221c7338cb10fde06547ac8951170205740ac8120807f02fc442888719620292011caab155a022455740198b061e541a182a7072a135c00c86ef236a1f2416f85d90b7e008c335837d0b5e1c8a011c343054e0ee4011401989ae0ee41a1803f01420ecc2b282cf0032221466640198ea60d0c15383b9072a135c733819502aa1d445e286011f3a1c8c3e482df177e16bc00a804d029a039c0338018807f0a9c06c803f110a038201fce67196244345064031803a1e24038801d0166159426b802500121e1404280cf0a9e00c401ac58906ce3a2c6938b52806300c41d98343054e0e542b28885110e222c4448e670f721edc0ca81550ea2487c6858343072a2de45be8b5509f6288423b8ae3006a2b24306803f209500d60fa84ae80630ecc1a182a7072a135c167854f16be43840aa80d50ea22f1490c8139002a00c407386d305be075401a81c0810b0d0c15383950aca025c44288871cce031c1d98085221a06547ac825511da281c505815d0865031e6858aac812f159426b809701b6031a04bc5890b1a15340714085910a221c7338e6d221a281c0428a0a80e3007405980250012035c072809707660b0c2a680710942032c8c2815f01922dfa04bcaab15362ab455783ad012d03963c780a10a9e039427d8b23230a2dfa072c3b30aca16245af888502be398c590915f164d02865548aab155e13ec05040e396f2120c50540e18aca135c2a78ccd0b16036e74584831b2903665548aab13de2abc24184fb07fe457a06bc01d0f12007405984d7004a00243c2854f019e0ecc03884a10196057c5af860f09f63a2c23b8b52819f15945548aad00ea2a82065c91916462c9427d854d010d01c626b82cf017e153c5af888702be39b40388b24818f1594816858b0a9a2df205fc66f0aca135c16785890a9a2d8205ecb350f022ce459580bb8a9601ca05ccb19230a2d5a059c0030012009400e80b30f122f043c78aa507662d345b58b6916da04dc7338e63032a343c82f81550dfa2f1458e40b5969a2b6c2de8b6a81670094004801d00062a942b480b3169a2d9c5b5807588ee192c03a40b3969a2d9c18e878516d902c605787cb16cd02be0018b4c80f330dc03c90bd1845029e61d8c39026a30c2052ce6d17022d8c8108b7e80d72a545568aa300d62aba050c54f0149023e12287a30465021e1c9856921c22d7c2c48eb900a901e66178501186d015602a81b5031500fe32082a70afa00fc37e87430da60b7c02081d9038100de036811e804b002457c854f004a2bf40168036804b00743c4800915f2009457e802d0a9e00de039800315e50096004801d152e15a457b8aef011e349a00ecdd7001300dc004801d03422baa00ec009010e009403c800315de2bcc4fa8afd15f2152c00e856509f6161444288871cc61fbc083904e80f327d457b8af90906000c5778af300f2152c2b28585011f221c7368785060d021e0438789010e002401b877d1879021e04381a10049021e004802515de27d457e852f0f1e2bea035c391010d0096004803715d5002600481a1004a00dc58040618a9e0182004c02513ee009401b800916021e245868b0523661e145884009804a00dc035822b011e29542a7800914a1023e115808f16260ed4050854f17c102860538c76811f08ac050808e814f153c039406b804a01ac58989f70ace2c3422b8ace80d7009401b806b01431e3c58040978a9a01ca047cb0f16262c44044c4fb0e0a1b8a037cb0d159e3b44588406b960a2c444fb852f1625018624183da804b01bc01b8025079606842a78b350efa01845998155012e2b4c0018b2f0aca02341b38885110e222c436885b1cda1ee459584770b362cdc04484e50b92149c59691b50c82412c2318ab9015a01aa044c6fd0e123e2458a86730d220224047409783421df45998a211655023e7508ab8804b023c0378da5004a1df4503854f045615940028d950b12221c73680970f0a282a04bc59b13fd0096047822b1b4a00140378395079606040128785054e0d0c36f815b025604e4369803102923f042d640318aca0b3c2a78589110e219c6858b7d1d262d82012c22b0aca1df404b87b5014213ec3c28b79164a153c5aa858b075a1c2405b8885110e222c85a86c1104e21b401887ef0f72035406b882b04c618244078355004a05542728301091e12340f240a18f0a2df204bc77d0456) (ReplayFast.packedGroup 6 0x3d45aa8b2508e20f0c0148b46806f0f0c014c3e102da059c01480368093153c0018049165e2dac3928b6d012649ea024c0f50afe01541c5854f0aca162c44288871cc61fbc0328b39166e006c0c683b51c9e41941e180ad009238141f08229023d01962a7856509c101562a7800315de2bcc5758afd15f601542b283ab0bce1d3c47481370b1219cc02b89ce801b001c0018781073e198c032834b065600345978b6d16d21a0458e400d80061e041cf866300ca1c9c0068e1080ab22443de888707162bac57e805515f5027e5798aeb15fa212c57c408381062ce2013c2490022009a04dc01900122a6204bc7ed119e3dfc72c40938716221c423889080bf15a42a784771a4e017c3f140818a9e13ec1b390e100bf221c06a87ef00be047a020c68b0afa06fc38080410d7a187c181407b874e01ea022c081073e0112048c0031549022e0018b2e80ef01dc005408983021862043c54f0015006615a8018807b031401e408588ee2ee2021d027008500ee2b4803b0b1101fe2b4854b021501ee2b284fb09ed016623c8058805f2f1c305845d085d0076733874f076e00bc00e40798fda01ae7338e63085246da02fc0ad0e5d01662a0858a80ab4194275404789060c62018d1bb0fde221c28081510469008e67b8e5b06ed008646788d91cce1eec0ca8e670e9a065c0178054803f0edc039401da36e027c2f7401782be461431b860e800f008c00382b5008e0062003c01d0efa001a00acb551bb62b8a003c003000e486c02c801509f6005a00ac0590061001e00180151782007c25082b500f2017c2a78589110a221c73187ef1cda001c010806900620de40354079802a01e200fc01d0efa000c16782b5003209ec00a801d0d42007c02fc003002a2f0400e854f0b12221c3f7807100661e3c02f83a900d201cc2658b5680d7153c5c08b3912a20ea404340218a9e0d0c15382b500320e542b48589110a221c4008d0b1701007e2a7806b1782162403d88870e9e0edc73681dd1eaa17ac00f8021072201f43af859d0c8e170433f407b96fe2e04572874716c501ae0358aaa80bf005454e8b2f017a0edc59c4059803a1e3c011404b800602e45a64023802a375a00ec0150b0606b403d854f002a01fc01a8887009615947368007110a398c3f780950046082c1bc801d1cce3c2c04285a300060ad400c83950686040c02f80590ef61a8a042cb1915a242245924007800e2a8203fc003154a2d345b38adb042e2daa01ac565000600d203dc0151bae0ad400c83bb073a000c00a807b054e0d0c3c28bc100ba153c03f8589059e03dc8da821307e2026c335407f80062f0444288870fde0254019880116ae0d6c57240798a9e000c5e080790b1101ee00180150f0a2f042a780790b123a2c6938b4d01722a8203cc885110e399c73187ef006601c400680b91e16343c03d40718006022a019c0331541017e153839500bd01762c180150355012e3f78e6d012a11dc011403ba14e221a01cc25715b5007600e8ae48063000c05a402395ae22045aa401d96ae1e845c0401b80fe2ce200bcb530b7a2df2006cf25001a2dfa00ac01b054e0ad400c803101e6005400b834519fd005615a8019003600c40d08583002a007426b80230f320e740c08f330326093c07980110aca00e4025830b06f60a5c35b91b50a2a0b3c2a785890076221c3f78066809706041e382a7073a22d4079819f0a6a14ac025830d052e1a24120404b8f4e07f4316818480770a5c35c820f00763ff201cc2b50032006c01881a10b06005400e84d700461e641ce81811e66064c12780f300220a9c93a811f236200e4220403180360a9c00e84d703020ad400c858303620f94018819904b2394c2dd8bc48063160c0d883e500360a9c00e84d7056a0064018807919fd00c600d82a7056a00642c181b107ca41ec1ca8015022a05f4025401b80ba00c400a801d09ae0ad400c8583003606c40798023037a1e6439391b514d6030a00dc05d0062005400e84d7056a00641e381a10f120f943938a6b020a0e540de801b010a0a4c14c81f10d6e04b40ea8eef033a3fcc049406984162d4a018c05d0062007426b8583002a0ad400c81b100461e64038806919c60b341ce80f3037a0f1c0c0803f1f6e034c45a80d101220b94117811e80e3005415a8019003a135c07981bd00d2338c1ce83c7007e034c0384069803a135c15a81270031017600a82b5233e0062018c2b50032041400e80150f1e02fc44382b500320f9402e878903420e542b284d7078e049c6718e6d056a006401f80d305c21b4c0188068810b0dcc04d853c80370e5435c901d052e0dcc12885f7245e006a034ce7b1415019e55e8ddb1561005e0f78bef02da0d140b3824f0112005a026cb7d16ee21345a94015809a160c042801d09ae0ad400c80670f3a1e6c479839d078e060440780a10ba222d41bf809701460d14052830905ca05ec8be801500d2424411d8f9b236902961a2809703aa088c3358297145e3f1434c82d10a5a18b2051c39d04da204a033c2b50032041415a8019009a0d240d08077072a007426b8067101e02847288169053501de25387b513fd019e2c18349072a0f1c6718079007e019c2c18076809b0ad400c8105056a0064026880f1ca23b5c14d40a186e60a9c0c3404d8b061e6c1f285830f2a1e6c15a801900ba))) (q (q (ReplayFast.packedGroup 6 0x8cc46788d711b220c440d87bb04ba0adc19e401196ee0334008401f8ad2007c5aa401b94160334504401580ba27da007c56504c90036001800d0ad2003c00a80af16d6006c03a8b66802b00540038b05001e011200ac01b000e003c0068569002a2c4403a8b0c802b00342b4801b004e003c00a801320e2007a00ac00d0ad2006c0078049002a009e3088023819a2dda00ac00d076615a400d800f010e00d44428e67032a0554785888b0f72216444387ef16fa2de400a8b2500621cbc19e84fb08ee00f45b08139005e2d1c01c80808037004c3c4801a80270034009800f00062db4001800716122dac499804316d1007e571835b16f1004e0038087001a009c00d801f0776003c0068007010e15a40118013002e09241db80730fce04dc5be401f800e021c006801f004f2c4c1db8073161d007e007800d000e021c2b4800300a2004c1d9801700e62df44a28393026e399c731806b0bde425c687807d0076037c06e867d0cf61c2c32887c2802f2e040668b7e8027021c5828b5716aa004c5a9400f80361e1400d800f005200342b48003002e02bc5b68b6716d2152c1db8d2708ee221444580a9096a399c73187b915b61c1c19f8173163a07bc56040178052003400f8d630096152c00b8026803f0034011816b001f00a400f8003001d007e00c8029001a007c2a58017005a00dc59380331645007e006854f003d00de014800d0ad2152c016803507662214443888b1cce398c3f788590f72065401b8b7f004613ec0148b7b08ee0064589800d02aa0ecc2a5803d23760cf43978b63027200bc5a4805f007341540364037a3060c745bb40338a96460c5dc88e308ee20a4586843d164100b62a58afd15f2021457b40298f1e006a011c54f003e00a45bf8ae10046082a00fcb57003e2d4a014c4fb06ce2214731837900fe2b92013cb2700e62c8a011c07900fd006e6f5800d8006001c006801b15422a9454c8565004e2aa43088aad00461e14557402380362a840018aa50aca009c5548d27110e1fbc4428e63000e2a643088aad004633dc54d816b0065009e00d80071532000c5528027155a033455540278f1e0032011c01b152e000c55285651542001c54c800d00462aa418e861104222aba011c00d0f12006c550854b00062a94557802d00e62aaa00dc1a1001900460018b67006e02ba007c05716d900362c181ad0a9e001c0018181001a008c1e380f3001e2c045868b0516120e1423b82570aca2b3c4268c0d162219cc01388c1101e2c4a007c0f3078e000c0078b2b01162ccc2b286111a4e0d6c59b888515a600440448e63007e203c00d400f800600a40078b67007202ba007c0290082003a022cb55019a2d4a020c04101e6203c0aa854f1ca21bf4022858701fe2c62020c5650082349c1ad888711221fbc3de837715a22b8462080ff00cd01062a780950fde221c01a400f8052016c2b280030082349c5bd800f15bd010644387ef1bb60152014d0e9005100de3088b6a80533034339854f000600a45b380af0bca2db2014cc0d0ce6153c2b28041005200dc4608b7b0c222e02020c3c701e60604001802719c5008e006809b004601045958ad315d6288459940418046000c02080b115e501061c080230a9e15940208aef15ee0d6c5664045800e00d419a8bb68047153c003802307960194595808b15d62ccc23b85650b1618444428887166e209c3f791bb166a2cb407a83e1008a05541958b15075a39fa032c3cb0a9e000c1c080f507c205540328af316ce02bc1d38477086e0f5c1648b6b108621140a187b910be2d645b4858d008a1acc2c38b1c80cb0e042b2806900ca01ec0264037806e11dc1bb85a516f101a62b28381006a221c44887ef0f7a46ec1bb806900f6138401b8b5280d32ba40228af080cb2bbc024caf70c222bea011c04900ae008c5958aeb063a2cca02bc00315e62d9c18e80ae804701242a780228093020c57e40238aca0e0401183cd006e2bbc2a88b50806f00f407a847708e22c8401b8b42801b001c001800d00922c045828b0922ba2b3c2de8ddb16221fb43c08e631626175c587404981e6457402b868d03861e044078495009205540f0854315a22c642de8b2480b72d5c4258b5280af457402b8b2b01162b4c6ed87ef110e023466640578a9e000c2bf9085088e015402b80711bb601a44258b5680af000c3f7888700ae2db41b38b7e80af1fbc443883f0fda398c3a7856702ca273c670886309b22da202acadb15ca212c570402996ae179c5aa400d8a9e000c04d800d00520e2c05a80490082013e1898aee80932cac0278ad2805300343c0854f0006027c014808b16720ed40398b348053153c00180290702010603d805a805302bc2138ada801b001c001800d00520f2c07a868b0b660f84668840d11860c3c0208ee5065601240288055165e2dac5b48657063501561c58055166e033459a40558a9e0e9c03d83d516fa16945a9405195e62bec0668af8809302ac7238afb0db62be2014c00d000603d42bf8055009200a45978b6b015e1c945b6856700a100a62bf80f50716153c2b2802916562ce459b84a9026e1d3c1da88e1110e0f643bb85890ce6015a014c5650a9e0e9c0148b5700a22e02014c5650afe03d43a78023005223a404985e7139e162433984d908de111c8628863107e025c1ea4029807a) (ReplayFast.packedGroup 4 0x1e3c2e340278a9e01cc5a940258026008c01080090a9e165c5f08b508037160c8a9801380460ed400880130006006c501402380420024007c54f0022004c0018b57141a003c02c4021801a36ea00fcaa10b2e2a6200bc011002d006e50480bb13fd0066012859715dd00460068da5001a00443c280190f12006c003806e8037001c4fb80198f0a0064008cdbb21d2004200cc7890032000c2e340198aca007c00d845715c6033457040118f0a00640d08011000a00643c480210046120c2a785c70aca00241c58027175e0132013c4830aca153c2c588870fde06cc5aa4023803200240088005004d008600880050b8e00640048789003f008c5bc40198b06467400c8011003e0034115401f801a006c4fb401180221e2400f802115ee2b3476881a113e9008600881a10022002400f8021005227cc8d98ad680530044004801f0042193404780c10219009e00d85c680431e2456f80210342281a010c78922161b6c5bb401f802200243c48b7915c62bec00f81a11415007e122838900c2115c85d80d50a4a15943f6880f16d640540b88b2480231e2400f8011009d007e0038aab15322ab406680908023153c00385690766007c1c98011159e2c3c586888109da0082008c01f072615a4008809d15bd00463a683b30ad2153c12280110c9a)) (q (ReplayFast.packedGroup 3 0x36941c5854f0012006400b856700fa162432088870fde39b4397887f015a282441290b915c1005e00b822b002228345bf918115c900662a780190ace162444387ef0e5e282c05b8b54803300445c04001801e159c000854f0b12221473180632172165c07d822b19ee2c62000c00f0ace36942a7838b0b12221c3f7872f067a02b4015813b0032165c2b390b90a9e16244428ad7073200241e080050492209413787e701320004029801e8033159c2c48885001209ec00e89ef003203044ff401980120014009c05301110026009802300120062009c00d13ea002600981090036008c1da8021001200940018597004e) (q (ReplayFast.packedGroup 2 0x242978001160900260008014800b153c0018567000200245868b11002a120c22b8047159e2c0400280a900262a62001c0111626000600680170002003c00180190b8d005e00680170f1e003c2b3801b0456000c03b8a03216e2b6a00dc00f0002135c00cc4fb1b2a165c5a94017801a3692000c00d0002) (ReplayFast.packedGroup 1 0xb000e00340008003000a00542978b04800b00046d280050f1e2c42002c003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31654 : (runProg 6 (evenMask 217) (s31654,get4 s31654 0) p31654).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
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
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  intro h12 h14 h24 h64 h76 h78 h80 h88 h99 h102 h103 h104 h124 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s31654 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3488,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z984,(R (R Z4744 u12 12) u76 76),Z984,Z984⟩,⟨(R (R Z1759 u97 97) u102 102),(R Z5383 u102 102),(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,⟨(R u113 Z2616 113),(R Z7605 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z167 u12 12),Z3741,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1167,(R Z4891 u124 124),Z1167,Z1167⟩,⟨Z2049,Z5694,Z2049,Z2049⟩,(R u103 Z2816 103)⟩,⟨⟨(R u103 Z344 103),Z4046,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1386,(R (R Z4980 u12 12) u76 76),Z1386,Z1386⟩,⟨Z2254,(R (R Z6403 u24 24) u88 88),Z2254,Z2254⟩,Z3003⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4363,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1501 29),(R (R Z5056 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2424 109),(R (R Z6947 u24 24) u88 88),(R u109 Z2424 109),(R u109 Z2424 109)⟩,(R u128 Z3292 128)⟩⟩,⟨⟨⟨Z35,Z3540,Z35,Z35⟩,⟨(R Z1015 u24 24),Z4788,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1832,Z5441,Z1832,Z1832⟩,⟨Z2667,(R (R (R Z7664 u24 24) u88 88) u104 104),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z221 65),Z3799,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1255 29),(R (R (R Z4928 u12 12) u76 76) u102 102),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2136,Z5788,Z2136,Z2136⟩,Z2840⟩,⟨⟨Z406,(R (R Z4078 u12 12) u76 76),Z406,Z406⟩,⟨Z1409,(R (R Z4998 u12 12) u76 76),Z1409,Z1409⟩,⟨(R u45 Z2302 45),(R (R Z6476 u24 24) u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3045⟩,⟨⟨(R u80 Z811 80),(R Z4479 u102 102),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R Z1552 u78 78),(R Z5232 u124 124),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2506 113),Z7092,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3616,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1041 u88 88),Z4819,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1860,Z5522,Z1860,Z1860⟩,⟨Z2734,(R Z7705 u104 104),Z2734,Z2734⟩⟩,⟨⟨(R u14 Z267 14),Z3855,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1327,(R (R Z4946 u12 12) u76 76),Z1327,Z1327⟩,⟨Z2178,(R Z5861 u124 124),Z2178,Z2178⟩,(R u49 Z2895 49)⟩,⟨⟨(R u14 Z477 14),(R (R Z4106 u12 12) u76 76),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R Z1439 u12 12),(R (R Z5016 u12 12) u76 76),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u109 Z2324 109),Z6548,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3072⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4595 u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1590 93),Z5302,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2527 49),(R (R Z7320 u24 24) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3351⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3691,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R Z1119 u24 24),Z4848,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1946,(R Z5585 u124 124),Z1946,Z1946⟩,Z2773⟩,⟨⟨(R Z322 u39 39),Z3882,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1356,(R (R (R Z4963 u12 12) u76 76) u124 124),Z1356,Z1356⟩,⟨(R Z2210 u35 35),Z6118,(R Z2210 u35 35),(R Z2210 u35 35)⟩,Z2967⟩,⟨⟨(R Z535 u12 12),Z4250,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u93 Z1484 93),(R (R Z5040 u12 12) u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2361 109),(R (R Z6719 u24 24) u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3182 u64 64)⟩,⟨⟨Z936,Z4715,Z936,Z936⟩,⟨(R u128 Z1645 128),Z5329,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨Z2574,(R (R Z7506 u24 24) u88 88),Z2574,Z2574⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3496,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z989,(R (R (R Z4748 u12 12) u76 76) u124 124),Z989,Z989⟩,⟨(R (R Z1763 u97 97) u102 102),(R Z5389 u102 102),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨Z2639,(R (R Z7637 u24 24) u88 88),Z2639,Z2639⟩⟩,⟨⟨Z179,Z3760,Z179,Z179⟩,⟨Z1186,(R Z4898 u124 124),Z1186,Z1186⟩,⟨Z2083,Z5701,Z2083,Z2083⟩,Z2820⟩,⟨⟨Z353,(R (R Z4061 u12 12) u76 76),Z353,Z353⟩,⟨Z1393,(R (R Z4985 u12 12) u76 76),Z1393,Z1393⟩,⟨(R Z2266 u12 12),Z6444,(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3009⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4423,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 Z1505 29),(R Z5205 u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6976 u24 24) u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R u128 Z3299 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3575,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,(R Z4796 u124 124),Z1023,Z1023⟩,⟨Z1836,(R Z5470 u124 124),Z1836,Z1836⟩,⟨(R Z2676 u124 124),(R (R Z7669 u24 24) u88 88),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u65 Z233 65),Z3821,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1286 93),(R (R Z4933 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2156,(R Z5803 u102 102),Z2156,Z2156⟩,Z2852⟩,⟨⟨(R u1 Z420 1),(R (R (R Z4085 u12 12) u76 76) u102 102),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1413,(R (R Z5002 u12 12) u76 76),Z1413,Z1413⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z6484 u24 24) u88 88),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,(R Z3049 u124 124)⟩,⟨⟨(R u80 (R (R Z824 u76 76) u78 78) 80),(R Z4502 u124 124),(R u80 (R (R Z824 u76 76) u78 78) 80),(R u80 (R (R Z824 u76 76) u78 78) 80)⟩,⟨(R u29 Z1556 29),Z5246,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2511 113),(R (R Z7108 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3620,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1070 93),Z4825,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 Z1879 45),Z5530,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2746,(R Z7710 u104 104),Z2746,Z2746⟩⟩,⟨⟨(R Z294 u78 78),Z3864,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1341,(R (R Z4950 u12 12) u76 76),Z1341,Z1341⟩,⟨Z2182,(R (R Z5982 u24 24) u88 88),Z2182,Z2182⟩,(R u113 Z2928 113)⟩,⟨⟨Z505,(R (R (R Z4111 u12 12) u76 76) u124 124),Z505,Z505⟩,⟨Z1450,(R (R Z5020 u12 12) u76 76),Z1450,Z1450⟩,⟨(R u45 Z2330 45),(R Z6606 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3078 u64 64)⟩,⟨⟨Z906,(R (R Z4611 u102 102) u124 124),Z906,Z906⟩,⟨(R u93 Z1594 93),Z5309,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2531 49),(R (R Z7336 u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3710,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1131,Z4864,Z1131,Z1131⟩,⟨(R u103 (R u99 Z2020 99) 103),Z5610,(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,Z2782⟩,⟨⟨Z328,Z3886,Z328,Z328⟩,⟨Z1360,(R (R Z4967 u12 12) u76 76),Z1360,Z1360⟩,⟨(R u99 Z2224 99),(R (R Z6186 u24 24) u88 88),(R u99 Z2224 99),(R u99 Z2224 99)⟩,Z2982⟩,⟨⟨Z551,(R Z4278 u102 102),Z551,Z551⟩,⟨(R u93 Z1488 93),(R (R (R Z5044 u12 12) u76 76) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2386 45),(R (R Z6794 u24 24) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u128 Z3197 128)⟩,⟨⟨Z958,(R Z4726 u124 124),Z958,Z958⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5338,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2579 49),(R (R Z7510 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3503,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z997,Z4772,Z997,Z997⟩,⟨(R u103 (R u99 Z1808 99) 103),(R Z5415 u124 124),(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨Z2650,(R (R Z7641 u24 24) u88 88),Z2650,Z2650⟩⟩,⟨⟨(R Z188 u76 76),Z3764,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1193,Z4903,Z1193,Z1193⟩,⟨Z2107,(R Z5759 u102 102),Z2107,Z2107⟩,(R u103 Z2827 103)⟩,⟨⟨Z366,(R (R Z4066 u12 12) u76 76),Z366,Z366⟩,⟨Z1400,(R (R Z4989 u12 12) u76 76),Z1400,Z1400⟩,⟨Z2273,(R (R Z6456 u24 24) u88 88),Z2273,Z2273⟩,Z3021⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4446,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1509 29),Z5217,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z7039,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,(R u128 Z3306 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3589,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1030,Z4809,Z1030,Z1030⟩,⟨(R u99 Z1846 99),Z5493,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R Z2680 u124 124),(R (R Z7674 u24 24) u88 88),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u14 Z255 14),Z3829,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u93 Z1299 93),(R (R Z4937 u12 12) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2166,(R Z5810 u102 102),Z2166,Z2166⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨(R u65 Z441 65),(R (R Z4095 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1420,(R (R Z5007 u12 12) u76 76),Z1420,Z1420⟩,⟨(R u109 Z2316 109),(R Z6504 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3055⟩,⟨⟨(R u80 (R (R Z829 u76 76) u78 78) 80),Z4531,(R u80 (R (R Z829 u76 76) u78 78) 80),(R u80 (R (R Z829 u76 76) u78 78) 80)⟩,⟨(R u29 Z1566 29),Z5270,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2517 113),(R (R Z7203 u24 24) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3637,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1083 93),(R Z4835 u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1927,Z5550,Z1927,Z1927⟩,⟨Z2751,(R Z7801 u104 104),Z2751,Z2751⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3874,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1345,(R (R Z4954 u12 12) u76 76),Z1345,Z1345⟩,⟨Z2186,(R Z5998 u104 104),Z2186,Z2186⟩,Z2942⟩,⟨⟨(R Z509 u76 76),(R (R Z4117 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R (R Z1465 u76 76) u124 124),(R (R (R Z5025 u12 12) u76 76) u102 102),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u45 Z2334 45),Z6636,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z922,Z4659,Z922,Z922⟩,⟨(R (R Z1627 u16 16) u24 24),Z5315,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2551 113),(R (R Z7489 u24 24) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3384⟩⟩,⟨⟨⟨Z147,Z3719,Z147,Z147⟩,⟨(R Z1143 u88 88),(R Z4872 u102 102),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2041,(R Z5624 u102 102),Z2041,Z2041⟩,(R Z2786 u102 102)⟩,⟨⟨(R u103 Z333 103),(R (R Z3975 u12 12) u76 76),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1370,(R (R Z4972 u12 12) u76 76),Z1370,Z1370⟩,⟨(R u99 Z2235 99),(R Z6264 u104 104),(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z2992⟩,⟨⟨Z557,Z4318,Z557,Z557⟩,⟨(R u93 Z1492 93),(R (R (R Z5048 u12 12) u76 76) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2409 109),(R (R (R Z6821 u24 24) u88 88) u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3211⟩,⟨⟨Z968,(R (R Z4735 u12 12) u76 76),Z968,Z968⟩,⟨Z1733,Z5353,Z1733,Z1733⟩,⟨(R u113 Z2602 113),(R (R Z7567 u24 24) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3527,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1004,Z4782,Z1004,Z1004⟩,⟨Z1818,Z5429,Z1818,Z1818⟩,⟨Z2654,(R (R (R Z7660 u24 24) u88 88) u104 104),Z2654,Z2654⟩⟩,⟨⟨(R Z192 u76 76),Z3774,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R Z1198 u88 88),(R (R Z4924 u12 12) u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2121 109),Z5784,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2831⟩,⟨⟨(R u80 Z381 80),(R (R Z4073 u12 12) u76 76),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1404,(R (R (R Z4993 u12 12) u76 76) u102 102),Z1404,Z1404⟩,⟨(R (R Z2293 u76 76) u124 124),(R (R Z6468 u24 24) u88 88),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,Z3041⟩,⟨⟨(R u80 Z755 80),Z4462,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1530 93),Z5221,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2492 49),Z7082,(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R u128 (R Z3313 u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3596,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1037 u88 88),Z4813,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u99 Z1853 99),(R Z5507 u124 124),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u113 Z2714 113),(R (R Z7680 u24 24) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z263,Z3847,Z263,Z263⟩,⟨Z1317,(R (R Z4941 u12 12) u76 76),Z1317,Z1317⟩,⟨Z2174,Z5853,Z2174,Z2174⟩,(R u128 Z2871 128)⟩,⟨⟨Z459,(R (R Z4101 u12 12) u76 76),Z459,Z459⟩,⟨Z1428,(R (R Z5011 u12 12) u76 76),Z1428,Z1428⟩,⟨(R u109 Z2320 109),(R Z6538 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3062⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4575,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1580 93),(R (R Z5282 u102 102) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2523 49),Z7275,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3656,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1114,(R Z4840 u102 102),Z1114,Z1114⟩,⟨Z1937,(R Z5574 u124 124),Z1937,Z1937⟩,Z2762⟩,⟨⟨Z306,Z3878,Z306,Z306⟩,⟨Z1349,(R (R Z4959 u12 12) u76 76),Z1349,Z1349⟩,⟨Z2192,(R (R Z6054 u24 24) u88 88),Z2192,Z2192⟩,Z2958⟩,⟨⟨Z525,Z4215,Z525,Z525⟩,⟨(R u29 Z1474 29),(R (R Z5036 u12 12) u76 76),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6656,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z927,(R Z4682 u124 124),Z927,Z927⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5324 u124 124),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2555 113),(R (R Z7501 u24 24) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3393⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3733,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1147 u88 88),Z4885,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2045,(R Z5669 u124 124),Z2045,Z2045⟩,Z2796⟩,⟨⟨Z340,(R Z4013 u102 102),Z340,Z340⟩,⟨Z1380,(R (R (R Z4976 u12 12) u76 76) u124 124),Z1380,Z1380⟩,⟨Z2245,(R (R Z6356 u24 24) u88 88),Z2245,Z2245⟩,(R Z2996 u124 124)⟩,⟨⟨(R Z561 u76 76),(R Z4335 u102 102),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1496 93),(R (R Z5052 u12 12) u76 76),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2420 109),(R (R Z6826 u24 24) u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R Z3235 u64 64)⟩,⟨⟨Z972,(R (R Z4739 u12 12) u76 76),Z972,Z972⟩,⟨Z1737,(R Z5373 u102 102),Z1737,Z1737⟩,⟨(R u113 Z2612 113),(R (R Z7573 u24 24) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3489,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z985,(R (R Z4745 u12 12) u76 76),Z985,Z985⟩,⟨(R (R Z1760 u97 97) u102 102),(R Z5385 u102 102),(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨(R u113 (R u99 Z2617 99) 113),(R (R Z7633 u24 24) u88 88),(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨Z173,Z3756,Z173,Z173⟩,⟨(R Z1169 u24 24),Z4892,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2050,Z5697,Z2050,Z2050⟩,Z2817⟩,⟨⟨(R u103 Z345 103),(R (R Z4054 u12 12) u76 76),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1388,(R (R Z4981 u12 12) u76 76),Z1388,Z1388⟩,⟨Z2259,(R (R Z6404 u24 24) u88 88),Z2259,Z2259⟩,Z3004⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4366,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1502 29),Z5193,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2435,(R (R Z6971 u24 24) u88 88),Z2435,Z2435⟩,(R u128 Z3293 128)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3560,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1017,Z4789,Z1017,Z1017⟩,⟨Z1833,Z5452,Z1833,Z1833⟩,⟨Z2670,(R (R (R Z7665 u24 24) u88 88) u104 104),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z226 65),Z3800,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1261 29),(R (R Z4930 u12 12) u76 76),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2150,(R Z5798 u102 102),Z2150,Z2150⟩,Z2841⟩,⟨⟨(R u1 Z408 1),(R (R Z4079 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1410,(R (R (R Z4999 u12 12) u76 76) u124 124),Z1410,Z1410⟩,⟨(R u45 Z2303 45),(R (R Z6478 u24 24) u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R Z3046 u124 124)⟩,⟨⟨(R u80 Z812 80),Z4490,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1553,Z5233,Z1553,Z1553⟩,⟨(R u113 Z2507 113),Z7093,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3617,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1042,Z4822,Z1042,Z1042⟩,⟨Z1864,Z5526,Z1864,Z1864⟩,⟨Z2737,(R Z7706 u104 104),Z2737,Z2737⟩⟩,⟨⟨Z270,Z3857,Z270,Z270⟩,⟨Z1330,(R (R Z4947 u12 12) u76 76),Z1330,Z1330⟩,⟨Z2179,Z5865,Z2179,Z2179⟩,(R u49 Z2907 49)⟩,⟨⟨(R u14 Z478 14),(R (R Z4107 u12 12) u76 76),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1440,(R (R Z5017 u12 12) u76 76),Z1440,Z1440⟩,⟨(R u109 Z2325 109),Z6560,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4598 u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1591 93),Z5303,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2528 49),(R (R Z7332 u24 24) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3704,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1121 u24 24),(R Z4859 u102 102),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1948,Z5586,Z1948,Z1948⟩,Z2775⟩,⟨⟨(R Z323 u39 39),Z3883,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1357,(R (R Z4964 u12 12) u76 76),Z1357,Z1357⟩,⟨(R Z2211 u35 35),(R (R Z6122 u24 24) u88 88),(R Z2211 u35 35),(R Z2211 u35 35)⟩,Z2970⟩,⟨⟨(R Z536 u12 12),Z4254,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1485 93),(R (R Z5041 u12 12) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2381 u78 78) u102 102),(R (R Z6736 u24 24) u88 88),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,Z3183⟩,⟨⟨Z941,Z4719,Z941,Z941⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5330,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨Z2575,(R (R Z7507 u24 24) u88 88),Z2575,Z2575⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3498,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z991,(R (R Z4749 u12 12) u76 76),Z991,Z991⟩,⟨(R u103 (R u99 Z1796 99) 103),(R Z5405 u124 124),(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨Z2645,(R (R Z7638 u24 24) u88 88),Z2645,Z2645⟩⟩,⟨⟨Z180,Z3761,Z180,Z180⟩,⟨Z1187,Z4900,Z1187,Z1187⟩,⟨(R u45 Z2084 45),(R Z5754 u102 102),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u103 Z2821 103)⟩,⟨⟨Z354,(R (R Z4062 u12 12) u76 76),Z354,Z354⟩,⟨Z1394,(R (R Z4986 u12 12) u76 76),Z1394,Z1394⟩,⟨(R Z2268 u12 12),(R (R Z6450 u24 24) u88 88),(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3011⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4427,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5206,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6977 u24 24) u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R u128 Z3300 128)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3581,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1024,Z4798,Z1024,Z1024⟩,⟨Z1837,(R Z5476 u102 102),Z1837,Z1837⟩,⟨Z2677,(R (R Z7670 u24 24) u88 88),Z2677,Z2677⟩⟩,⟨⟨Z244,Z3823,Z244,Z244⟩,⟨(R u93 Z1287 93),(R (R (R Z4934 u12 12) u76 76) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2157,(R (R Z5804 u102 102) u124 124),Z2157,Z2157⟩,(R Z2861 u64 64)⟩,⟨⟨(R u1 Z421 1),(R (R (R Z4086 u12 12) u76 76) u102 102),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1414,(R (R (R Z5003 u12 12) u76 76) u102 102),Z1414,Z1414⟩,⟨(R u109 Z2313 109),(R (R Z6486 u24 24) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3050 u124 124)⟩,⟨⟨(R u80 (R (R Z825 u76 76) u78 78) 80),Z4506,(R u80 (R (R Z825 u76 76) u78 78) 80),(R u80 (R (R Z825 u76 76) u78 78) 80)⟩,⟨(R u29 Z1557 29),Z5248,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2512 113),(R (R (R Z7110 u24 24) u88 88) u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3324⟩⟩,⟨⟨⟨Z87,Z3632,Z87,Z87⟩,⟨(R u93 Z1076 93),Z4826,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5531,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2748,(R Z7741 u104 104),Z2748,Z2748⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3866,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1342,(R (R Z4951 u12 12) u76 76),Z1342,Z1342⟩,⟨Z2183,(R (R Z5984 u24 24) u88 88),Z2183,Z2183⟩,(R u113 Z2933 113)⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4113 u12 12) u76 76),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R (R Z5022 u12 12) u76 76) u102 102),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2331 45),(R Z6608 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3105⟩,⟨⟨Z907,(R Z4615 u102 102),Z907,Z907⟩,⟨(R u93 Z1595 93),(R Z5310 u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2532 49),(R (R Z7341 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3372⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3715,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1139,(R Z4865 u124 124),Z1139,Z1139⟩,⟨(R u103 (R u99 Z2021 99) 103),(R Z5614 u124 124),(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,(R Z2783 u102 102)⟩,⟨⟨(R u103 Z330 103),(R (R Z3899 u12 12) u76 76),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1364,(R (R Z4968 u12 12) u76 76),Z1364,Z1364⟩,⟨Z2225,(R (R Z6188 u24 24) u88 88),Z2225,Z2225⟩,Z2989⟩,⟨⟨Z554,(R Z4302 u124 124),Z554,Z554⟩,⟨(R u93 Z1489 93),(R (R Z5045 u12 12) u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2394 45),(R (R Z6806 u24 24) u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R u128 Z3198 128)⟩,⟨⟨Z959,Z4730,Z959,Z959⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5339,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2586 49),Z7528,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3505,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z998,Z4774,Z998,Z998⟩,⟨(R u103 (R u99 Z1809 99) 103),(R Z5416 u124 124),(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨Z2651,(R (R (R Z7644 u24 24) u88 88) u104 104),Z2651,Z2651⟩⟩,⟨⟨(R Z189 u76 76),Z3767,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1195 u88 88),(R (R Z4921 u12 12) u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2110 109),Z5772,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2828⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4067 u12 12) u76 76),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1401,(R (R Z4990 u12 12) u76 76),Z1401,Z1401⟩,⟨Z2279,(R (R (R Z6462 u24 24) u88 88) u104 104),Z2279,Z2279⟩,Z3023⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4455,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5218,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R (R Z7041 u24 24) u88 88),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,(R u128 Z3310 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3591,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1031,(R Z4810 u124 124),Z1031,Z1031⟩,⟨(R u99 Z1847 99),Z5499,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u49 Z2682 49),(R (R Z7675 u24 24) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u14 Z256 14),Z3830,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1304,(R (R Z4938 u12 12) u76 76),Z1304,Z1304⟩,⟨Z2170,(R (R Z5814 u102 102) u124 124),Z2170,Z2170⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨(R u65 Z446 65),(R (R Z4097 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1422,(R (R Z5008 u12 12) u76 76),Z1422,Z1422⟩,⟨(R u109 Z2317 109),Z6508,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3056⟩,⟨⟨Z830,Z4538,Z830,Z830⟩,⟨(R u29 Z1567 29),(R Z5274 u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2519 113),(R (R Z7231 u24 24) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3639,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1091,Z4836,Z1091,Z1091⟩,⟨Z1928,(R Z5553 u102 102),Z1928,Z1928⟩,⟨Z2754,(R Z7805 u104 104),Z2754,Z2754⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z3875,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1346,(R (R Z4955 u12 12) u76 76),Z1346,Z1346⟩,⟨Z2187,(R Z6000 u104 104),Z2187,Z2187⟩,Z2946⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z4118 u12 12) u76 76),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u29 Z1468 29),(R (R (R (R Z5026 u12 12) u76 76) u102 102) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2335 45),Z6640,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z923,(R Z4662 u124 124),Z923,Z923⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5318 u102 102),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2552 113),Z7494,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3385⟩⟩,⟨⟨⟨Z148,Z3722,Z148,Z148⟩,⟨(R Z1144 u88 88),(R (R Z4873 u102 102) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2042,(R Z5640 u124 124),Z2042,Z2042⟩,Z2787⟩,⟨⟨Z334,Z3986,Z334,Z334⟩,⟨Z1374,(R (R Z4973 u12 12) u76 76),Z1374,Z1374⟩,⟨Z2238,Z6276,Z2238,Z2238⟩,(R Z2993 u124 124)⟩,⟨⟨Z558,Z4322,Z558,Z558⟩,⟨(R u93 Z1493 93),(R (R Z5049 u12 12) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6822 u24 24) u88 88),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,(R Z3232 u64 64)⟩,⟨⟨Z969,(R (R Z4736 u12 12) u76 76),Z969,Z969⟩,⟨Z1734,(R Z5354 u102 102),Z1734,Z1734⟩,⟨(R u113 Z2603 113),(R (R (R Z7570 u24 24) u88 88) u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3531,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1005,Z4784,Z1005,Z1005⟩,⟨Z1829,Z5430,Z1829,Z1829⟩,⟨Z2661,(R (R (R Z7661 u24 24) u88 88) u104 104),Z2661,Z2661⟩⟩,⟨⟨(R Z193 u76 76),Z3793,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R Z1199 u88 88),(R (R Z4925 u12 12) u76 76),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2122 109),Z5785,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u103 Z2832 103)⟩,⟨⟨(R u80 Z384 80),(R (R Z4074 u12 12) u76 76),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1406,(R (R Z4995 u12 12) u76 76),Z1406,Z1406⟩,⟨(R (R Z2294 u76 76) u124 124),(R (R Z6470 u24 24) u88 88),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,Z3042⟩,⟨⟨(R u80 Z757 80),Z4466,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1531 93),Z5222,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2495 49),(R (R Z7083 u24 24) u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R u128 (R Z3315 u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3613,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1038 u88 88),Z4814,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u99 Z1854 99),Z5508,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u113 Z2719 113),(R (R Z7682 u24 24) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u14 Z264 14),Z3848,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1321,(R (R Z4942 u12 12) u76 76),Z1321,Z1321⟩,⟨Z2175,(R Z5857 u124 124),Z2175,Z2175⟩,(R u128 Z2877 128)⟩,⟨⟨(R u14 Z465 14),(R (R Z4102 u12 12) u76 76),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1431,(R (R (R Z5012 u12 12) u76 76) u102 102),Z1431,Z1431⟩,⟨(R u109 Z2321 109),(R Z6540 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3066⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4578 u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1581 93),(R Z5283 u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2524 49),Z7307,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3672,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1116 u24 24),Z4842,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1940,Z5576,Z1940,Z1940⟩,Z2764⟩,⟨⟨Z308,Z3879,Z308,Z308⟩,⟨Z1353,(R (R Z4960 u12 12) u76 76),Z1353,Z1353⟩,⟨Z2193,(R (R Z6056 u24 24) u88 88),Z2193,Z2193⟩,Z2959⟩,⟨⟨Z529,(R Z4219 u102 102),Z529,Z529⟩,⟨(R u29 Z1476 29),(R (R Z5037 u12 12) u76 76),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6668,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3158⟩,⟨⟨Z929,Z4686,Z929,Z929⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5325,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2556 113),(R (R Z7502 u24 24) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3395⟩⟩,⟨⟨⟨Z164,Z3735,Z164,Z164⟩,⟨Z1148,(R Z4886 u124 124),Z1148,Z1148⟩,⟨Z2046,Z5671,Z2046,Z2046⟩,Z2802⟩,⟨⟨(R u103 Z341 103),(R Z4015 u102 102),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1381,(R (R Z4977 u12 12) u76 76),Z1381,Z1381⟩,⟨Z2248,Z6388,Z2248,Z2248⟩,(R Z2998 u124 124)⟩,⟨⟨(R Z562 u76 76),Z4346,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1497 93),(R (R Z5053 u12 12) u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2421 109),(R (R Z6889 u24 24) u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,(R u128 Z3242 128)⟩,⟨⟨Z979,(R (R Z4740 u12 12) u76 76),Z979,Z979⟩,⟨Z1752,Z5376,Z1752,Z1752⟩,⟨(R u113 (R u99 Z2613 99) 113),(R (R Z7574 u24 24) u88 88),(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3491,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z986,(R (R Z4746 u12 12) u76 76),Z986,Z986⟩,⟨(R (R Z1761 u97 97) u102 102),(R (R Z5387 u102 102) u124 124),(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨Z2628,(R (R (R Z7635 u24 24) u88 88) u104 104),Z2628,Z2628⟩⟩,⟨⟨Z174,Z3758,Z174,Z174⟩,⟨(R Z1170 u24 24),(R Z4895 u124 124),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z2052 u39 39),Z5698,(R Z2052 u39 39),(R Z2052 u39 39)⟩,Z2818⟩,⟨⟨(R u103 Z346 103),(R (R Z4055 u12 12) u76 76),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1390,(R (R (R Z4982 u12 12) u76 76) u102 102),Z1390,Z1390⟩,⟨Z2263,(R Z6420 u104 104),Z2263,Z2263⟩,Z3005⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4387 u102 102),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5196,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R Z2456 u64 64),(R (R (R Z6974 u24 24) u88 88) u104 104),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R u128 Z3294 128)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3566,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1018,(R Z4790 u102 102),Z1018,Z1018⟩,⟨Z1834,Z5453,Z1834,Z1834⟩,⟨Z2673,(R (R Z7667 u24 24) u88 88),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z227 65),Z3801,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1278,(R (R Z4931 u12 12) u76 76),Z1278,Z1278⟩,⟨Z2151,(R Z5800 u102 102),Z2151,Z2151⟩,Z2843⟩,⟨⟨(R u1 Z414 1),(R (R Z4082 u12 12) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1411,(R (R Z5000 u12 12) u76 76),Z1411,Z1411⟩,⟨(R u45 Z2304 45),(R (R Z6480 u24 24) u88 88),(R u45 Z2304 45),(R u45 Z2304 45)⟩,(R Z3047 u124 124)⟩,⟨⟨(R u80 Z813 80),Z4498,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1554 29),Z5234,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2508 113),(R (R Z7095 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3618,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1044 29),(R Z4823 u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1870 u104 104),Z5527,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2742,(R Z7707 u104 104),Z2742,Z2742⟩⟩,⟨⟨Z276,Z3860,Z276,Z276⟩,⟨Z1335,(R (R Z4948 u12 12) u76 76),Z1335,Z1335⟩,⟨Z2180,(R Z5867 u124 124),Z2180,Z2180⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z483 u12 12),(R (R (R Z4109 u12 12) u76 76) u124 124),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1441,(R (R (R Z5018 u12 12) u76 76) u124 124),Z1441,Z1441⟩,⟨(R u109 Z2326 109),(R Z6602 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3075 u64 64)⟩,⟨⟨Z883,(R Z4599 u102 102),Z883,Z883⟩,⟨(R u93 Z1592 93),(R Z5304 u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2529 49),(R (R Z7333 u24 24) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3706,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1127,Z4861,Z1127,Z1127⟩,⟨(R u103 (R u99 Z2015 99) 103),Z5592,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,Z2778⟩,⟨⟨(R Z324 u39 39),Z3884,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1358,(R (R Z4965 u12 12) u76 76),Z1358,Z1358⟩,⟨Z2212,(R (R Z6124 u24 24) u88 88),Z2212,Z2212⟩,Z2978⟩,⟨⟨(R Z537 u12 12),Z4266,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1486 93),(R (R Z5042 u12 12) u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2383 45),(R (R Z6752 u24 24) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u128 Z3195 128)⟩,⟨⟨Z953,(R Z4722 u124 124),Z953,Z953⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5335,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u49 Z2576 49),(R (R Z7508 u24 24) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3500,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z992,(R (R Z4750 u12 12) u76 76),Z992,Z992⟩,⟨(R u103 (R u99 Z1797 99) 103),Z5406,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨Z2646,(R (R Z7639 u24 24) u88 88),Z2646,Z2646⟩⟩,⟨⟨Z183,Z3762,Z183,Z183⟩,⟨Z1191,(R Z4901 u124 124),Z1191,Z1191⟩,⟨(R u45 Z2095 45),(R Z5757 u102 102),(R u45 Z2095 45),(R u45 Z2095 45)⟩,Z2822⟩,⟨⟨Z357,(R (R Z4063 u12 12) u76 76),Z357,Z357⟩,⟨Z1395,(R (R Z4987 u12 12) u76 76),Z1395,Z1395⟩,⟨Z2269,(R (R Z6452 u24 24) u88 88),Z2269,Z2269⟩,Z3012⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z4435 u102 102),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 Z1507 29),Z5207,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6979 u24 24) u88 88),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R u128 Z3304 128)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3585,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1025,Z4799,Z1025,Z1025⟩,⟨Z1838,(R Z5479 u102 102),Z1838,Z1838⟩,⟨(R Z2678 u124 124),(R (R Z7671 u24 24) u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z247,Z3826,Z247,Z247⟩,⟨(R u93 Z1292 93),(R (R Z4935 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2159,(R Z5806 u102 102),Z2159,Z2159⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4087 u12 12) u76 76) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1417,(R (R Z5005 u12 12) u76 76),Z1417,Z1417⟩,⟨(R u109 Z2314 109),(R (R Z6488 u24 24) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3051⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4507,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u29 Z1564 29),(R Z5249 u102 102),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2514 113),(R (R Z7111 u24 24) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3325⟩⟩,⟨⟨⟨Z88,Z3633,Z88,Z88⟩,⟨(R u93 Z1077 93),(R Z4829 u102 102),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5542 u102 102),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2749,(R Z7797 u104 104),Z2749,Z2749⟩⟩,⟨⟨(R Z296 u102 102),Z3868,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1343,(R (R Z4952 u12 12) u76 76),Z1343,Z1343⟩,⟨Z2184,Z5990,Z2184,Z2184⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z4114 u12 12) u76 76),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R (R Z1463 u76 76) u124 124),(R (R (R Z5023 u12 12) u76 76) u102 102),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u45 Z2332 45),(R Z6616 u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z920,(R Z4619 u102 102),Z920,Z920⟩,⟨Z1604,(R Z5311 u124 124),Z1604,Z1604⟩,⟨(R u113 Z2549 113),Z7351,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3716,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1140,Z4867,Z1140,Z1140⟩,⟨(R u103 (R u99 Z2022 99) 103),Z5616,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,(R Z2784 u102 102)⟩,⟨⟨Z331,(R (R Z3973 u12 12) u76 76),Z331,Z331⟩,⟨Z1368,(R (R Z4969 u12 12) u76 76),Z1368,Z1368⟩,⟨(R u99 Z2229 99),(R (R Z6246 u24 24) u88 88),(R u99 Z2229 99),(R u99 Z2229 99)⟩,Z2990⟩,⟨⟨Z555,Z4306,Z555,Z555⟩,⟨(R u93 Z1490 93),(R (R Z5046 u12 12) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2395 45),(R (R Z6818 u24 24) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R u128 Z3199 128)⟩,⟨⟨Z960,Z4731,Z960,Z960⟩,⟨Z1712,Z5342,Z1712,Z1712⟩,⟨(R u49 Z2588 49),Z7529,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3506,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z999,Z4777,Z999,Z999⟩,⟨(R u103 (R u99 Z1810 99) 103),Z5417,(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨Z2652,(R (R Z7645 u24 24) u88 88),Z2652,Z2652⟩⟩,⟨⟨Z190,Z3769,Z190,Z190⟩,⟨(R Z1196 u88 88),(R (R Z4922 u12 12) u76 76),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2115 109),Z5773,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u103 Z2829 103)⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4069 u12 12) u76 76),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1402,(R (R Z4991 u12 12) u76 76),Z1402,Z1402⟩,⟨(R (R Z2291 u76 76) u124 124),(R (R (R Z6464 u24 24) u88 88) u104 104),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,Z3037⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z4458 u124 124),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1527 93),(R Z5219 u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z7054,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,(R u128 (R Z3311 u124 124) 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3594,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1035,Z4811,Z1035,Z1035⟩,⟨(R u99 Z1848 99),Z5502,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2705,(R (R Z7676 u24 24) u88 88),Z2705,Z2705⟩⟩,⟨⟨(R u14 Z261 14),Z3832,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1307,(R (R Z4939 u12 12) u76 76),Z1307,Z1307⟩,⟨Z2171,Z5843,Z2171,Z2171⟩,Z2867⟩,⟨⟨(R u65 Z447 65),(R (R Z4098 u12 12) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1424,(R (R (R Z5009 u12 12) u76 76) u124 124),Z1424,Z1424⟩,⟨(R u109 Z2318 109),Z6524,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3060⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4546,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1568 29),Z5275,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R (R Z7233 u24 24) u88 88),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3331⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3641,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1095,Z4837,Z1095,Z1095⟩,⟨Z1934,(R Z5558 u102 102),Z1934,Z1934⟩,⟨Z2755,(R Z7806 u104 104),Z2755,Z2755⟩⟩,⟨⟨Z300,Z3876,Z300,Z300⟩,⟨Z1347,(R (R Z4956 u12 12) u76 76),Z1347,Z1347⟩,⟨Z2188,Z6004,Z2188,Z2188⟩,Z2947⟩,⟨⟨Z512,(R (R Z4119 u12 12) u76 76),Z512,Z512⟩,⟨(R u29 Z1469 29),(R (R (R Z5027 u12 12) u76 76) u102 102),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6644,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z924,Z4666,Z924,Z924⟩,⟨(R (R Z1629 u16 16) u64 64),Z5320,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2553 113),Z7498,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3388⟩⟩,⟨⟨⟨Z160,Z3729,Z160,Z160⟩,⟨(R Z1145 u88 88),(R Z4875 u102 102),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2043,Z5642,Z2043,Z2043⟩,Z2791⟩,⟨⟨(R u103 Z335 103),Z3999,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1375,(R (R Z4974 u12 12) u76 76),Z1375,Z1375⟩,⟨Z2242,Z6288,Z2242,Z2242⟩,(R Z2994 u124 124)⟩,⟨⟨(R Z559 u76 76),Z4326,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1494 93),(R (R Z5050 u12 12) u76 76),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2411 109),(R (R Z6823 u24 24) u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,(R Z3233 u64 64)⟩,⟨⟨Z970,(R (R Z4737 u12 12) u76 76),Z970,Z970⟩,⟨Z1735,(R Z5360 u124 124),Z1735,Z1735⟩,⟨(R u113 (R u99 Z2604 99) 113),(R (R Z7571 u24 24) u88 88),(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3534,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1009,Z4785,Z1009,Z1009⟩,⟨Z1830,(R Z5434 u102 102),Z1830,Z1830⟩,⟨Z2664,(R (R (R Z7662 u24 24) u88 88) u104 104),Z2664,Z2664⟩⟩,⟨⟨Z194,Z3794,Z194,Z194⟩,⟨Z1200,(R (R Z4926 u12 12) u76 76),Z1200,Z1200⟩,⟨(R u109 Z2128 109),(R Z5786 u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u103 Z2833 103)⟩,⟨⟨(R u80 Z390 80),(R (R Z4075 u12 12) u76 76),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1407,(R (R Z4996 u12 12) u76 76),Z1407,Z1407⟩,⟨(R u45 Z2297 45),(R (R Z6472 u24 24) u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3043⟩,⟨⟨(R u80 Z758 80),Z4471,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1533 93),Z5223,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2496 49),Z7085,(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R u128 (R Z3316 u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3614,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1039,Z4816,Z1039,Z1039⟩,⟨Z1858,Z5510,Z1858,Z1858⟩,⟨(R u113 Z2720 113),(R (R Z7683 u24 24) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u14 Z265 14),Z3850,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1322,(R (R (R Z4943 u12 12) u76 76) u102 102),Z1322,Z1322⟩,⟨Z2176,Z5859,Z2176,Z2176⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨(R u14 Z466 14),(R (R Z4103 u12 12) u76 76),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R Z1437 u12 12),(R (R Z5014 u12 12) u76 76),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u109 Z2322 109),Z6544,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3067⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4583,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1582 93),(R Z5284 u102 102),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2525 49),(R (R Z7308 u24 24) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3675,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1117 u24 24),Z4845,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1943,(R Z5578 u124 124),Z1943,Z1943⟩,Z2769⟩,⟨⟨Z314,Z3880,Z314,Z314⟩,⟨Z1354,(R (R Z4961 u12 12) u76 76),Z1354,Z1354⟩,⟨Z2199,(R Z6072 u104 104),Z2199,Z2199⟩,Z2962⟩,⟨⟨Z530,Z4239,Z530,Z530⟩,⟨(R u29 Z1477 29),(R (R Z5038 u12 12) u76 76),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2356 109),Z6680,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3179 u64 64)⟩,⟨⟨Z932,Z4690,Z932,Z932⟩,⟨(R u128 Z1639 128),Z5326,(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u113 Z2557 113),(R (R (R Z7504 u24 24) u88 88) u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3399⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3737,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1161,Z4887,Z1161,Z1161⟩,⟨Z2047,(R Z5674 u102 102),Z2047,Z2047⟩,Z2805⟩,⟨⟨(R u103 Z342 103),Z4026,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1382,(R (R Z4978 u12 12) u76 76),Z1382,Z1382⟩,⟨Z2250,Z6396,Z2250,Z2250⟩,Z2999⟩,⟨⟨(R Z563 u76 76),(R Z4359 u124 124),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1498 93),(R (R (R Z5054 u12 12) u76 76) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6903,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,(R u128 Z3244 128)⟩,⟨⟨Z980,(R (R Z4741 u12 12) u76 76),Z980,Z980⟩,⟨Z1753,Z5378,Z1753,Z1753⟩,⟨(R u113 Z2614 113),(R (R Z7575 u24 24) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3495,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z988,(R (R Z4747 u12 12) u76 76),Z988,Z988⟩,⟨(R Z1762 u97 97),(R Z5388 u102 102),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2633,(R (R Z7636 u24 24) u88 88),Z2633,Z2633⟩⟩,⟨⟨Z177,Z3759,Z177,Z177⟩,⟨(R Z1172 u24 24),Z4896,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z2053 u39 39),(R Z5699 u124 124),(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R u103 Z2819 103)⟩,⟨⟨Z347,(R (R Z4058 u12 12) u76 76),Z347,Z347⟩,⟨Z1392,(R (R Z4984 u12 12) u76 76),Z1392,Z1392⟩,⟨(R Z2264 u12 12),Z6432,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3006⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z4411 u124 124),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1504 29),Z5204,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R Z2457 u16 16),(R (R Z6975 u24 24) u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R u128 Z3298 128)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3572,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1019,Z4795,Z1019,Z1019⟩,⟨Z1835,(R Z5464 u102 102),Z1835,Z1835⟩,⟨(R Z2675 u124 124),(R (R Z7668 u24 24) u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u65 Z232 65),Z3813,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1281 93),(R (R Z4932 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2152,(R Z5802 u102 102),Z2152,Z2152⟩,Z2846⟩,⟨⟨(R u1 Z415 1),(R (R Z4083 u12 12) u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1412,(R (R Z5001 u12 12) u76 76),Z1412,Z1412⟩,⟨(R u45 Z2306 45),(R (R Z6482 u24 24) u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3048 u124 124)⟩,⟨⟨(R u80 Z823 80),Z4499,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u29 Z1555 29),Z5237,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2510 113),(R (R Z7107 u24 24) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3619,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1057 29),Z4824,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1871,(R Z5529 u124 124),Z1871,Z1871⟩,⟨Z2743,(R Z7709 u104 104),Z2743,Z2743⟩⟩,⟨⟨Z285,Z3861,Z285,Z285⟩,⟨Z1336,(R (R (R Z4949 u12 12) u76 76) u124 124),Z1336,Z1336⟩,⟨Z2181,(R (R Z5907 u24 24) u88 88),Z2181,Z2181⟩,(R u113 Z2927 113)⟩,⟨⟨Z495,(R (R (R Z4110 u12 12) u76 76) u124 124),Z495,Z495⟩,⟨Z1444,(R (R Z5019 u12 12) u76 76),Z1444,Z1444⟩,⟨(R u109 Z2328 109),(R Z6604 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3077 u64 64)⟩,⟨⟨Z894,(R Z4607 u102 102),Z894,Z894⟩,⟨(R u93 Z1593 93),Z5306,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2530 49),(R (R (R Z7335 u24 24) u88 88) u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3357⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3708,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1128,Z4862,Z1128,Z1128⟩,⟨(R u103 (R u99 Z2016 99) 103),(R Z5608 u102 102),(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,(R Z2781 u102 102)⟩,⟨⟨(R Z325 u39 39),Z3885,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1359,(R (R Z4966 u12 12) u76 76),Z1359,Z1359⟩,⟨(R u99 Z2223 99),(R Z6140 u104 104),(R u99 Z2223 99),(R u99 Z2223 99)⟩,Z2979⟩,⟨⟨Z550,Z4274,Z550,Z550⟩,⟨(R u93 Z1487 93),(R (R Z5043 u12 12) u76 76),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2385 45),(R (R Z6767 u24 24) u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R u128 Z3196 128)⟩,⟨⟨Z954,(R Z4723 u124 124),Z954,Z954⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5337 u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2577 49),(R (R Z7509 u24 24) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3501,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z993,Z4771,Z993,Z993⟩,⟨(R u103 (R u99 Z1798 99) 103),Z5407,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨Z2649,(R (R Z7640 u24 24) u88 88),Z2649,Z2649⟩⟩,⟨⟨Z186,Z3763,Z186,Z186⟩,⟨Z1192,(R Z4902 u124 124),Z1192,Z1192⟩,⟨(R u45 Z2096 45),(R (R Z5758 u102 102) u124 124),(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R u103 Z2823 103)⟩,⟨⟨Z360,(R (R Z4065 u12 12) u76 76),Z360,Z360⟩,⟨Z1396,(R (R (R Z4988 u12 12) u76 76) u124 124),Z1396,Z1396⟩,⟨Z2270,(R (R Z6454 u24 24) u88 88),Z2270,Z2270⟩,Z3018⟩,⟨⟨Z724,Z4442,Z724,Z724⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5210,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6980 u24 24) u88 88),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,(R u128 Z3305 128)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3586,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1029,Z4806,Z1029,Z1029⟩,⟨(R Z1839 u35 35),Z5492,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R Z2679 u124 124),(R (R Z7673 u24 24) u88 88),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z251,Z3827,Z251,Z251⟩,⟨(R u93 Z1293 93),(R (R Z4936 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2165,(R Z5809 u102 102),Z2165,Z2165⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨(R u65 Z440 65),(R (R Z4094 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1418,(R (R Z5006 u12 12) u76 76),Z1418,Z1418⟩,⟨(R u109 Z2315 109),Z6496,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3054⟩,⟨⟨(R u80 (R Z828 u76 76) 80),Z4510,(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u29 Z1565 29),Z5253,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2515 113),(R (R Z7112 u24 24) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3635,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1082 93),Z4831,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1917 109),(R Z5548 u124 124),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2750,(R Z7800 u104 104),Z2750,Z2750⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3873,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1344,(R (R Z4953 u12 12) u76 76),Z1344,Z1344⟩,⟨Z2185,Z5992,Z2185,Z2185⟩,(R u113 Z2939 113)⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z4115 u12 12) u76 76),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R (R Z1464 u76 76) u124 124),(R (R (R Z5024 u12 12) u76 76) u102 102),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6624 u104 104),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z921,Z4650,Z921,Z921⟩,⟨Z1606,Z5312,Z1606,Z1606⟩,⟨(R u113 Z2550 113),(R Z7370 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3382⟩⟩,⟨⟨⟨Z141,Z3718,Z141,Z141⟩,⟨(R Z1142 u88 88),(R Z4869 u102 102),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z5618 u102 102),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R Z2785 u102 102)⟩,⟨⟨Z332,(R (R Z3974 u12 12) u76 76),Z332,Z332⟩,⟨Z1369,(R (R (R Z4970 u12 12) u76 76) u102 102),Z1369,Z1369⟩,⟨(R u99 Z2230 99),(R (R Z6248 u24 24) u88 88),(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z2991⟩,⟨⟨Z556,Z4310,Z556,Z556⟩,⟨(R u93 Z1491 93),(R (R Z5047 u12 12) u76 76),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2398 45),(R (R Z6819 u24 24) u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3209⟩,⟨⟨Z967,(R (R Z4734 u12 12) u76 76),Z967,Z967⟩,⟨Z1723,Z5345,Z1723,Z1723⟩,⟨(R u49 Z2590 49),Z7562,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3512,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1003,(R Z4781 u124 124),Z1003,Z1003⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5426,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨Z2653,(R (R Z7650 u24 24) u88 88),Z2653,Z2653⟩⟩,⟨⟨(R Z191 u76 76),Z3773,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1197 u88 88),(R (R Z4923 u12 12) u76 76),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2116 109),(R Z5783 u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u103 Z2830 103)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4070 u12 12) u76 76),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1403,(R (R Z4992 u12 12) u76 76),Z1403,Z1403⟩,⟨(R (R Z2292 u76 76) u124 124),(R (R Z6466 u24 24) u88 88),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,Z3038⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z4459 u124 124),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1528 93),Z5220,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2490 49),(R (R Z7056 u24 24) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u128 (R Z3312 u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3595,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1036 u88 88),Z4812,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u99 Z1852 99),(R Z5506 u124 124),(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R u113 Z2708 113),(R (R Z7678 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u14 Z262 14),Z3843,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1315,(R (R Z4940 u12 12) u76 76),Z1315,Z1315⟩,⟨Z2172,Z5846,Z2172,Z2172⟩,(R u128 Z2868 128)⟩,⟨⟨Z455,(R (R Z4099 u12 12) u76 76),Z455,Z455⟩,⟨Z1426,(R (R Z5010 u12 12) u76 76),Z1426,Z1426⟩,⟨(R u109 Z2319 109),Z6528,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3061⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4547,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1569 29),Z5276,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2522,(R (R Z7235 u24 24) u88 88),Z2522,Z2522⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3654,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1102,Z4839,Z1102,Z1102⟩,⟨Z1936,Z5567,Z1936,Z1936⟩,Z2757⟩,⟨⟨Z303,Z3877,Z303,Z303⟩,⟨Z1348,(R (R (R Z4957 u12 12) u76 76) u102 102),Z1348,Z1348⟩,⟨Z2189,Z6008,Z2189,Z2189⟩,Z2953⟩,⟨⟨Z524,Z4206,Z524,Z524⟩,⟨(R u29 Z1470 29),(R (R (R Z5028 u12 12) u76 76) u102 102),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2337 45),Z6648,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z926,Z4679,Z926,Z926⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5321,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2554 113),Z7499,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3390⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3730,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1146,Z4883,Z1146,Z1146⟩,⟨Z2044,(R Z5647 u124 124),Z2044,Z2044⟩,Z2794⟩,⟨⟨(R u103 Z336 103),Z4011,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1376,(R (R Z4975 u12 12) u76 76),Z1376,Z1376⟩,⟨Z2243,(R (R Z6354 u24 24) u88 88),Z2243,Z2243⟩,(R Z2995 u124 124)⟩,⟨⟨(R Z560 u76 76),(R Z4334 u102 102),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1495 93),(R (R (R Z5051 u12 12) u76 76) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6825 u24 24) u88 88),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,(R Z3234 u64 64)⟩,⟨⟨Z971,(R (R Z4738 u12 12) u76 76),Z971,Z971⟩,⟨Z1736,Z5362,Z1736,Z1736⟩,⟨(R u113 Z2605 113),(R (R Z7572 u24 24) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3536,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z1014 u24 24),Z4787,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1831,Z5436,Z1831,Z1831⟩,⟨Z2666,(R (R (R Z7663 u24 24) u88 88) u104 104),Z2666,Z2666⟩⟩,⟨⟨(R u1 Z195 1),Z3797,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1254,(R (R Z4927 u12 12) u76 76),Z1254,Z1254⟩,⟨(R Z2133 u97 97),(R Z5787 u124 124),(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z2835⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4077 u12 12) u76 76),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1408,(R (R Z4997 u12 12) u76 76),Z1408,Z1408⟩,⟨(R u45 Z2300 45),(R (R Z6474 u24 24) u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3044⟩,⟨⟨Z776,Z4475,Z776,Z776⟩,⟨(R u93 Z1535 93),Z5230,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2505 49),Z7088,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3615,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1040 u88 88),(R Z4817 u102 102),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1859,Z5520,Z1859,Z1859⟩,⟨Z2731,(R Z7689 u104 104),Z2731,Z2731⟩⟩,⟨⟨Z266,Z3854,Z266,Z266⟩,⟨Z1323,(R (R Z4945 u12 12) u76 76),Z1323,Z1323⟩,⟨Z2177,(R Z5860 u124 124),Z2177,Z2177⟩,Z2893⟩,⟨⟨(R u14 Z476 14),(R (R Z4105 u12 12) u76 76),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R Z1438 u12 12),(R (R Z5015 u12 12) u76 76),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u109 Z2323 109),Z6546,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3068⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4586,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1583 93),Z5293,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2526 49),Z7310,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3677,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1118 u24 24),Z4847,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1945,Z5580,Z1945,Z1945⟩,Z2771⟩,⟨⟨Z317,Z3881,Z317,Z317⟩,⟨Z1355,(R (R Z4962 u12 12) u76 76),Z1355,Z1355⟩,⟨Z2205,Z6084,Z2205,Z2205⟩,Z2965⟩,⟨⟨Z531,Z4246,Z531,Z531⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R (R Z5039 u12 12) u76 76) u124 124),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2358 109),Z6704,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3181 u64 64)⟩,⟨⟨Z933,(R Z4711 u124 124),Z933,Z933⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5327,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u113 Z2558 113),(R (R Z7505 u24 24) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3412⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3739,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1164,Z4888,Z1164,Z1164⟩,⟨Z2048,(R Z5675 u102 102),Z2048,Z2048⟩,(R Z2810 u39 39)⟩,⟨⟨Z343,Z4035,Z343,Z343⟩,⟨Z1383,(R (R Z4979 u12 12) u76 76),Z1383,Z1383⟩,⟨Z2253,(R (R Z6402 u24 24) u88 88),Z2253,Z2253⟩,Z3000⟩,⟨⟨Z564,Z4362,Z564,Z564⟩,⟨(R u93 Z1499 93),(R (R (R Z5055 u12 12) u76 76) u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6905 u24 24) u88 88),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3263⟩,⟨⟨Z983,(R (R (R Z4742 u12 12) u76 76) u102 102),Z983,Z983⟩,⟨Z1758,Z5381,Z1758,Z1758⟩,⟨(R u113 (R u99 Z2615 99) 113),(R (R Z7576 u24 24) u88 88),(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,Z3465⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31654 ok31654)
