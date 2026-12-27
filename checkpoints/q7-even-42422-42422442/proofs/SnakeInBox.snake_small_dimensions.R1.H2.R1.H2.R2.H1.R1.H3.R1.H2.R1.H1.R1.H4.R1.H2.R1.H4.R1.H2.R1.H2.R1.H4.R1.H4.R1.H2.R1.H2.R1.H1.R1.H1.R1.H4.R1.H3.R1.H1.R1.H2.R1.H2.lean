import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s13794 : Store4 := (node (node (node (node (node (lf 155653) (lf 1548467) (lf 7047274567) (lf 1474612)) (node (lf 12013723795) (lf 7047028805) (lf 140204310323415) (lf 1130538756333289492)) (node (lf 119309428007061) (lf 9002984002601856041108) (lf 3244321) (lf 1130538760359821392)) (node (lf 1351139265865875468) (lf 14832738461) (lf 3219847) (lf 1044936275599491104))) (node (node (lf 11074117765) (lf 12685058205) (lf 1908841) (lf 139651399532616)) (node (lf 99516071190661) (lf 59928820162629) (lf 114852565098911132447113276) (lf 135250333057056)) (node (lf 846763051944411276) (lf 119311441764553) (lf 3522875) (lf 1153059509154873452)) (node (lf 93091568025198314593337380) (lf 17114587351) (lf 86871619387416) (lf 6789149506826970382372))) (node (node (lf 13355901063) (lf 1564857) (lf 138554371817700) (lf 139652204838996)) (node (lf 84022336846697872777953286) (lf 5436399631) (lf 2105473) (lf 1130511270958104632)) (node (lf 53328528793629) (lf 1827037) (lf 3539277) (lf 1044913185855111182)) (node (lf 9002857885867424645268) (lf 1153045214564942040) (lf 100066027552796) (lf 1044953871812460580))) (node (node (lf 13758603405) (lf 1026937276696404100) (lf 13724936101522781798452) (lf 1153059502712422412)) (node (lf 7895918115861830975622) (lf 14430150867) (lf 3326217) (lf 1130534361507938372)) (node (lf 126456052375686) (lf 8389402717) (lf 3514795) (lf 972878684514353172)) (node (lf 9076653869361651925158) (lf 7852597349) (lf 98966650126366) (lf 9076861042636729712710)))) (node (node (node (lf 1204357) (lf 2056383) (lf 6912794663) (lf 116560447045686)) (node (lf 46731190542357) (lf 128107668906183) (lf 1144050111280234678) (lf 118757658902550)) (node (lf 118759605084308) (lf 65426780905495) (lf 3522861) (lf 138004682965102)) (node (lf 166033638277134) (lf 794719) (lf 3441021) (lf 1107993268392067104))) (node (node (lf 882795696851353733) (lf 516151) (lf 15638249672) (lf 117661435084876)) (node (lf 117108525670533) (lf 100344237589254090412032012) (lf 9445872513899808129212) (lf 1130504672680280102)) (node (lf 8117414155484147122316) (lf 123709622493337) (lf 3195205) (lf 1153059509289091182)) (node (lf 134702591025331) (lf 70925010214945) (lf 112160387203096) (lf 9002758795676143108132))) (node (node (lf 1188989885655072772) (lf 140750240579768) (lf 1957999) (lf 138552827412566)) (node (lf 100615582834835) (lf 12322920488879407054918) (lf 17249050849) (lf 1130531062167699512)) (node (lf 1297089471455674392) (lf 1810587) (lf 3391829) (lf 7674584203072756809742)) (node (lf 101717107957927) (lf 942181) (lf 112160655638556) (lf 8560118003799113007142))) (node (node (lf 253967) (lf 126458200129735) (lf 139104664330421) (lf 1130531059349127182)) (node (lf 7896026205551422750854) (lf 64327135158293) (lf 3424537) (lf 1153029267149291588)) (node (lf 7046750245) (lf 6241820701) (lf 3178857) (lf 8781478923887937257494)) (node (lf 3825655861) (lf 15906709733) (lf 116558836432926) (lf 1108015265201700972)))) (node (node (node (lf 80273610948740) (lf 4094074909) (lf 15638257831) (lf 1490998)) (node (lf 86321931657363) (lf 1044949476249747652) (lf 1040507) (lf 1130533258909286422)) (node (lf 1302683) (lf 135804250415303) (lf 3457327) (lf 1130533264412213352)) (node (lf 12148170899) (lf 8523604055) (lf 3383707) (lf 1107999865461932064))) (node (node (lf 581639) (lf 1040447) (lf 15906726091) (lf 138552156323916)) (node (lf 7822230218758660702340) (lf 8707854109071898132676) (lf 115457138711704186634747998) (lf 1130517866820010022)) (node (lf 86441664369572614550798350) (lf 1008925627905638552) (lf 3211591) (lf 972855594232954892)) (node (lf 101716973625493) (lf 106390194929471084095471648) (lf 1245208) (lf 7674737337554715590692))) (node (node (lf 11476787339) (lf 11953940565910847266820) (lf 17047609578) (lf 139654889193596)) (node (lf 118208171548823) (lf 5436448841) (lf 3318163) (lf 1130538758749208632)) (node (lf 15302295717) (lf 1728715) (lf 3490135) (lf 9445561706144642564110)) (node (lf 105015777091735) (lf 1925349) (lf 117658213859356) (lf 9076861025044543668262))) (node (node (lf 1171597) (lf 126458200121478) (lf 1103514964915290292) (lf 1130494775867523092)) (node (lf 3825410071) (lf 12544308438262509879316) (lf 3473693) (lf 1130533262130511942)) (node (lf 466981) (lf 15101305045) (lf 3482023) (lf 1044925280483049504)) (node (lf 12416639157) (lf 16443613413) (lf 138549069316126) (lf 12416639157)))) (node (node (node (lf 565253) (lf 8389107741) (lf 16577781959) (lf 112163608428616)) (node (lf 117108525670547) (lf 630859) (lf 2056427) (lf 90168208162848)) (node (lf 18143888187405) (lf 9076798002144061571270) (lf 3424567) (lf 1153059508886437992)) (node (lf 1482805) (lf 8523603999) (lf 3506559) (lf 135254426697760))) (node (node (lf 10134610055) (lf 2089151) (lf 1941613) (lf 1736788)) (node (lf 47830836387863) (lf 8707854107422429315212) (lf 9445881521099734106302) (lf 1130534359494672422)) (node (lf 999903581552459926) (lf 761939) (lf 3375437) (lf 1107962482066194444)) (node (lf 6936804533563976614036) (lf 123709890961617) (lf 86871887822876) (lf 8781587017975575740452))) (node (node (lf 10537246859) (lf 117111747289221) (lf 16443662515) (lf 1130517865075179532)) (node (lf 118208171532435) (lf 15101206733) (lf 3547567) (lf 138003206406212)) (node (lf 450599) (lf 9224371956932425629850) (lf 3318163) (lf 8781713106670514438158)) (node (lf 135802102669463) (lf 1990891) (lf 139648446742556) (lf 8560226106682844512324))) (node (node (lf 1204243) (lf 5436416071) (lf 69826975260759) (lf 138003206012948)) (node (lf 10330428900450345598996) (lf 134704738771093) (lf 3408159) (lf 1130531063778312272)) (node (lf 15704875146) (lf 14832804045) (lf 3252619) (lf 1044926379994693664)) (node (lf 101717040857240) (lf 15369543845) (lf 109963242962996) (lf 101717040857240))))) (node (node (node (node (lf 1161938600137375748) (lf 1548459) (lf 7449927751) (lf 138550545711156)) (node (lf 7748434236364146507923) (lf 7047094345) (lf 140204310192311) (lf 1153059503249293332)) (node (lf 101165338640532) (lf 9003002017000365523092) (lf 3375405) (lf 138004280311912)) (node (lf 7449403407) (lf 16980353181) (lf 3375485) (lf 1107986671322202144))) (node (node (lf 11074183301) (lf 16980091061) (lf 1621353597059760200) (lf 116561923440716)) (node (lf 117108257235077) (lf 44535388872717) (lf 141304224719085) (lf 138005219033120)) (node (lf 990878240020267148) (lf 119311441764505) (lf 3350935) (lf 1130537662861443182)) (node (lf 93091568025198314593337364) (lf 14967038111) (lf 98966247473176) (lf 7674593222366639472676))) (node (node (lf 13356032135) (lf 1548473) (lf 130307833233612) (lf 1753174)) (node (lf 84023517438318590189256710) (lf 7449747471) (lf 70927023841377) (lf 1130512370469748792)) (node (lf 53328528793625) (lf 1810643) (lf 3359055) (lf 1107963581577822222)) (node (lf 1499191) (lf 1153045214564942032) (lf 109961632350236) (lf 9003056033251550101540))) (node (node (lf 112710479093893) (lf 1630279) (lf 13724904574675183108148) (lf 1130494775464869902)) (node (lf 7896026205551489900690) (lf 14295916691) (lf 3195157) (lf 1130537660042870852)) (node (lf 126456052375686) (lf 6510321693) (lf 3162467) (lf 8781713109969049321492)) (node (lf 9076653869361651925142) (lf 7047258181) (lf 100066161770526) (lf 9076870049835984470086)))) (node (node (node (lf 1138823) (lf 2056371) (lf 16040927463) (lf 116560447045686)) (node (lf 46732801155093) (lf 128107668906181) (lf 1112522164304265398) (lf 118757323137046)) (node (lf 237595) (lf 12618104422856248672326) (lf 3359023) (lf 138005085618292)) (node (lf 1466419) (lf 8523620447) (lf 3473789) (lf 1044943972181000224))) (node (node (lf 1105927) (lf 4228309023) (lf 15638233288) (lf 1671244)) (node (lf 117110136348821) (lf 100344827885064449117683724) (lf 9335178535360133824700) (lf 882796796832153638)) (node (lf 1302559) (lf 119311307448473) (lf 3293509) (lf 1130538762775740532)) (node (lf 134702322573477) (lf 12987084341976450695248) (lf 9298077831044803428376) (lf 7674674287159932289060))) (node (node (lf 1138699) (lf 1613893) (lf 1040495) (lf 1835104)) (node (lf 118207768879251) (lf 12322920488879407054862) (lf 141304291885280) (lf 1130533261190987832)) (node (lf 434213) (lf 1827027) (lf 3424597) (lf 8560027918612425900046)) (node (lf 101717107957911) (lf 942183) (lf 116558702215196) (lf 8781587019075087368230))) (node (node (lf 10671480971) (lf 117661167575174) (lf 1135041812513980628) (lf 1130533258372415502)) (node (lf 1253401) (lf 64327135043605) (lf 3375389) (lf 1153059506470518852)) (node (lf 466983) (lf 8389369933) (lf 3211625) (lf 747687700647411744)) (node (lf 31339772813337) (lf 16443580645) (lf 117658348077086) (lf 9076861061328427384936)))) (node (node (node (lf 1089541) (lf 8389107765) (lf 16577847527) (lf 138550679928886)) (node (lf 99516071190675) (lf 1044953874296258756) (lf 2072827) (lf 1130537656955863062)) (node (lf 1269907) (lf 119311441649815) (lf 3506479) (lf 1130534363923857512)) (node (lf 16308936883) (lf 6376054815) (lf 3408255) (lf 1153035862406725664))) (node (node (lf 1543626759) (lf 8523341855) (lf 15906726059) (lf 139651667968076)) (node (lf 7822230220957683957892) (lf 8117504253868195217548) (lf 115457138711704186634616894) (lf 138003206160422)) (node (lf 86441664369572064459407374) (lf 977398781112287384) (lf 3260743) (lf 8559928838321111941132)) (node (lf 134702591025317) (lf 12987084341976450596896) (lf 138548666662936) (lf 972891879727824932))) (node (node (lf 7453250302387237781643) (lf 117111747322053) (lf 17047609574) (lf 139654889193596)) (node (lf 100615582834823) (lf 6510223437) (lf 3449251) (lf 1153059505665212472)) (node (lf 15302172804) (lf 2056403) (lf 3359067) (lf 8707908115977032499214)) (node (lf 135802505339063) (lf 1990885) (lf 117658213859356) (lf 9076870032243798425638))) (node (node (lf 1712271) (lf 1646665) (lf 9298262528114529304756) (lf 1130504671472320532)) (node (lf 2214797333) (lf 12544308434414017740820) (lf 3490077) (lf 1130534361642156102)) (node (lf 7046897701) (lf 15101305037) (lf 3195253) (lf 1107975676205760544)) (node (lf 101717107974297) (lf 15906676901) (lf 139648580960286) (lf 101717107974297)))) (node (node (node (lf 4630618117) (lf 1548469) (lf 16577781927) (lf 117661166649416)) (node (lf 86321931657349) (lf 15772262603) (lf 70926889558125) (lf 14495776795)) (node (lf 85837127663781805736280084) (lf 8191327264458147414166) (lf 3359035) (lf 1071986461069115419)) (node (lf 31339638579221) (lf 15101321431) (lf 3539327) (lf 140751984918560))) (node (node (lf 11208351879) (lf 12819292319) (lf 8389501005) (lf 138552693194836)) (node (lf 47832447000599) (lf 8707854109071898083468) (lf 9445881521099733975230) (lf 1130537658029604902)) (node (lf 999903581552459918) (lf 761931) (lf 3440973) (lf 7674584201973245181964)) (node (lf 9002857885867424759972) (lf 141302345474257) (lf 86871887822876) (lf 9002947946860493013028))) (node (node (lf 13758472331) (lf 1026937276964864197) (lf 16577880243) (lf 138003205947404)) (node (lf 100615985488007) (lf 15101206729) (lf 3178761) (lf 1130531062973005892)) (node (lf 12215181446) (lf 1810525) (lf 3375457) (lf 9076861011850404134926)) (node (lf 135801968418967) (lf 133056612319460) (lf 138548935098396) (lf 8781713136357328388164))) (node (node (lf 1543675923) (lf 7047028807) (lf 69826975031351) (lf 1130531059751780372)) (node (lf 101715094462613) (lf 9003002018649834406084) (lf 3440927) (lf 1130533262801600592)) (node (lf 164930770993164) (lf 16980353237) (lf 3309943) (lf 1107976775717404704)) (node (lf 516123) (lf 1892455) (lf 112162266251316) (lf 516123))))) (node (node (node (node (lf 1106053) (lf 2056381) (lf 7449927719) (lf 112162400469046)) (node (lf 1220629) (lf 119311039013063) (lf 1144050111280365782) (lf 1130494776001740822)) (node (lf 118757524684948) (lf 9003002018649834291348) (lf 3457325) (lf 129756868476955)) (node (lf 166030416855054) (lf 1826911) (lf 3391869) (lf 891820483057057824))) (node (node (lf 13221666949) (lf 16980091037) (lf 15638249700) (lf 116561923440716)) (node (lf 117110136316053) (lf 59928551661581) (lf 9445872513900345131196) (lf 936838892849070116)) (node (lf 990895282651873428) (lf 123709622509769) (lf 3547567) (lf 1108016358136594459)) (node (lf 93091568025198314593222676) (lf 17114587295) (lf 9371765728147973521432) (lf 972868789983297572))) (node (node (lf 891803995751956615) (lf 2105533) (lf 138554371817676) (lf 138552827412566)) (node (lf 84023517546404981246148614) (lf 7449698375) (lf 17249067261) (lf 1130517868027969592)) (node (lf 53328528777241) (lf 1810635) (lf 3457359) (lf 1152999578522615822)) (node (lf 93694038668630720082395158) (lf 1153045214564909264) (lf 7822338307344378200092) (lf 9003074047650059616292))) (node (node (lf 1171471) (lf 5839069255) (lf 139104664576181) (lf 1130511268139532302)) (node (lf 7896026202252887867526) (lf 14430134419) (lf 3162391) (lf 1107993270875504708)) (node (lf 3825524773) (lf 6241820749) (lf 3195235) (lf 118757322391574)) (node (lf 9076653868811560468630) (lf 7315693637) (lf 112160789856286) (lf 1071975472529522768)))) (node (node (node (lf 1204359) (lf 9224227824150015983770) (lf 16577798375) (lf 117659958689846)) (node (lf 46732801187861) (lf 128107668971721) (lf 1144050110474928310) (lf 138003206029334)) (node (lf 253979) (lf 12618104422856248672278) (lf 3408175) (lf 138005219836022)) (node (lf 3691421747) (lf 6510338079) (lf 3506557) (lf 1107994367903711264))) (node (node (lf 188423) (lf 8523341879) (lf 7449976939) (lf 138552156323916)) (node (lf 117110136283269) (lf 100344827939109294114947084) (lf 2089087) (lf 1130511269750145062)) (node (lf 18144022421519) (lf 123709622395033) (lf 3342661) (lf 1153059509691744372)) (node (lf 134702322573461) (lf 12986944728738600452128) (lf 117657945423896) (lf 8560118002699601379364))) (node (node (lf 9597722763) (lf 46734412161093) (lf 139654017663206) (lf 2064508)) (node (lf 87421443301511) (lf 12322920488879407022094) (lf 3187075) (lf 1130534360702631992)) (node (lf 125906229436549) (lf 1827019) (lf 3359063) (lf 6789149494732342476814)) (node (lf 135802102669491) (lf 1594336947366314084) (lf 116558702215196) (lf 1044953871946678310))) (node (node (lf 10671480967) (lf 126457260597382) (lf 1135041812513980596) (lf 1130534357884059662)) (node (lf 1677910037) (lf 12544308438262509879364) (lf 3391773) (lf 1130517868967493702)) (node (lf 7046897703) (lf 6241755165) (lf 3309929) (lf 828752495148040224)) (node (lf 3825655833) (lf 15638241477) (lf 117658348077086) (lf 9076870070726705397868)))) (node (node (node (lf 106501) (lf 499741) (lf 16040911047) (lf 138550679928886)) (node (lf 117108257235091) (lf 1044953874766045380) (lf 2089211) (lf 1130538756467507222)) (node (lf 1269899) (lf 135804250415255) (lf 3522863) (lf 1130537662458789992)) (node (lf 12282388627) (lf 1040479) (lf 3441023) (lf 129756868476960))) (node (node (lf 4764917767) (lf 1564855) (lf 16040943819) (lf 117661971955796)) (node (lf 1237015) (lf 8707800064226900869260) (lf 115457138711704186097745982) (lf 1130531060959739942)) (node (lf 855771350710796430) (lf 1008925627905540248) (lf 3293511) (lf 8707502790911056789516)) (node (lf 134702591025301) (lf 12987084341976316379168) (lf 139648178307096) (lf 8560226089090658467876))) (node (node (lf 1155085) (lf 112713432342661) (lf 7986913395) (lf 1130494775330652172)) (node (lf 118207768879239) (lf 6510223433) (lf 3482023) (lf 1130512371275055172)) (node (lf 125356406513796) (lf 2056395) (lf 3391835) (lf 9003056021156922195982)) (node (lf 101717107859607) (lf 1925351) (lf 1277980) (lf 7674737355146901635140))) (node (node (lf 1712269) (lf 57729259987013) (lf 1135041811574325428) (lf 1130512368053829652)) (node (lf 3825410069) (lf 12544308438262509764628) (lf 3522845) (lf 1130537660177088582)) (node (lf 860197) (lf 16980386013) (lf 3309941) (lf 828753594659684384)) (node (lf 12416639129) (lf 16443547845) (lf 138549069316126) (lf 12416639129)))) (node (node (node (lf 4630683653) (lf 1548445) (lf 15503777959) (lf 1638472)) (node (lf 99516339658901) (lf 13758980235) (lf 114852675792889672658288700) (lf 14496522272)) (node (lf 85837127663781805736280076) (lf 9076798002144061571222) (lf 3391803) (lf 1130534364192292972)) (node (lf 29140480991253) (lf 17114603743) (lf 85772107743256) (lf 1108013059601661984))) (node (node (lf 13355835527) (lf 17114325175) (lf 139104127639757) (lf 139652204838996)) (node (lf 47830836371475) (lf 5436432455) (lf 9445881521099197104318) (lf 1130538757541249062)) (node (lf 8191210140077751713934) (lf 778323) (lf 3457357) (lf 8781713105571002810380)) (node (lf 9002857885867424759956) (lf 141302345441489) (lf 9371657643955939688476) (lf 9076734923155465437220))) (node (node (lf 10537246853) (lf 954875284611965060) (lf 2007157) (lf 1130533258238197772)) (node (lf 118208171532423) (lf 1728595) (lf 3211529) (lf 1130533261996294212)) (node (lf 15436529831) (lf 6510321749) (lf 3408225) (lf 118757188173844)) (node (lf 135801968320663) (lf 1876069) (lf 139648446742556) (lf 9076870048736472842308))) (node (node (lf 10134659219) (lf 57729796874309) (lf 13798700558169410289718) (lf 1130533258775068692)) (node (lf 119307280507029) (lf 8117540287063797563540) (lf 3473695) (lf 1130534362313244752)) (node (lf 164933992415268) (lf 14832803997) (lf 3449251) (lf 936849882931986464)) (node (lf 11585104751533025017882) (lf 7449944167) (lf 117659824472116) (lf 11585104751533025017882))))) (node (node (node (node (lf 1138821) (lf 1564843) (lf 7986798663) (lf 112162400469046)) (node (lf 29139004497941) (lf 128107132035271) (lf 1144050111280365750) (lf 1130504671606538262)) (node (lf 118759605084310) (lf 1761367) (lf 3506477) (lf 138004548747372)) (node (lf 166033638277158) (lf 6510338135) (lf 3416479) (lf 1044942872669356064))) (node (node (lf 13221798021) (lf 1564735) (lf 128108541542600) (lf 117661435084876)) (node (lf 99516339626117) (lf 100344827939109294114947140) (lf 9445872513900345000124) (lf 1130517866685792292)) (node (lf 990895282651873420) (lf 123709622509721) (lf 3178821) (lf 1130538762373087342)) (node (lf 101716973740197) (lf 1843297) (lf 112160387203096) (lf 8560036937906308562980))) (node (node (lf 598041) (lf 2105529) (lf 138554371768524) (lf 139652339056726)) (node (lf 87421443301523) (lf 7449665551) (lf 17249067233) (lf 138003206307896)) (node (lf 10625756950164884652056) (lf 2056413) (lf 3539279) (lf 6789140487533087719438)) (node (lf 93696104730989123407855654) (lf 1153045214430691536) (lf 112160655638556) (lf 9076861023945032040484))) (node (node (lf 2080497675) (lf 12027736550504451858438) (lf 139104664461493) (lf 1130517865209397262)) (node (lf 7896026205551489900678) (lf 1744981) (lf 3277079) (lf 1130538759554515012)) (node (lf 319525) (lf 8389369941) (lf 3309923) (lf 7674584207470803320854)) (node (lf 1515577) (lf 7852564549) (lf 112160789856286) (lf 9076861048134287851600)))) (node (node (node (lf 1204363) (lf 499765) (lf 15638257863) (lf 117659958689846)) (node (lf 83418980732527781374738436) (lf 972891882211819716) (lf 1024123) (lf 1130531059885998102)) (node (lf 1286299) (lf 135804250415315) (lf 3440943) (lf 140754334449792)) (node (lf 12282405043) (lf 778327) (lf 3359103) (lf 1071971067906097184))) (node (node (lf 319495) (lf 516127) (lf 16040960235) (lf 139651667968076)) (node (lf 7822122132367603810436) (lf 100344827939109294114897932) (lf 70927023792239) (lf 1130512369261789222)) (node (lf 86441664369572614550798358) (lf 1008925627905638600) (lf 3162439) (lf 1153059509825962102)) (node (lf 103916265447589) (lf 12987084341976450695200) (lf 123155503644696) (lf 7674728330355460833316))) (node (node (lf 11476770955) (lf 11953940561512800755716) (lf 16040935654) (lf 2080894)) (node (lf 100615985504407) (lf 1712209) (lf 3195139) (lf 1130537659237564472)) (node (lf 12080947332) (lf 2056415) (lf 3424599) (lf 8560117990604973473806)) (node (lf 105015777091751) (lf 1892581) (lf 9298113862040845713436) (lf 9003056034351061729318))) (node (node (lf 86871016292486) (lf 1035945575462789254) (lf 1135041812513849524) (lf 1130537656418992142)) (node (lf 2214797335) (lf 12544200348022960848916) (lf 3440925) (lf 1130531063107223622)) (node (lf 860199) (lf 8389369885) (lf 3285391) (lf 936838887815544864)) (node (lf 3825639449) (lf 15638241445) (lf 1294366) (lf 9445840982098098176110)))) (node (node (node (lf 172037) (lf 1024061) (lf 16040911015) (lf 139650191573046)) (node (lf 99516339626131) (lf 1663051) (lf 2056435) (lf 1153059503383511062)) (node (lf 1286173) (lf 135804116066455) (lf 3424565) (lf 1130538761970434152)) (node (lf 1089971177462849682) (lf 778271) (lf 3473791) (lf 134154915053600))) (node (node (lf 4765048839) (lf 1564831) (lf 16040943787) (lf 117661971955796)) (node (lf 30238650343447) (lf 8707854109071898132620) (lf 115457101795695841518534718) (lf 1130533259983028262)) (node (lf 999886538786652302) (lf 778333) (lf 3342663) (lf 9445372553860781031436)) (node (lf 134702322458773) (lf 123710025179345) (lf 139648178307096) (lf 8707800041680603316260))) (node (node (lf 5167620109) (lf 125908377247941) (lf 16577896691) (lf 1130512367516958732)) (node (lf 100615985488019) (lf 14027432137) (lf 3514795) (lf 1130517868833275972)) (node (lf 125356406513796) (lf 1663131) (lf 3440987) (lf 9445777878926756741134)) (node (lf 135802102669479) (lf 1990887) (lf 138548935098396) (lf 8560181070686570725444))) (node (node (lf 13959807116) (lf 4899528773) (lf 2023543) (lf 1130517865612050452)) (node (lf 3825475609) (lf 119311307415701) (lf 3359007) (lf 1130538759688732742)) (node (lf 860217) (lf 15101304989) (lf 3162487) (lf 936839987327189024)) (node (lf 12416622745) (lf 16443547813) (lf 139648580960286) (lf 12416622745)))) (node (node (node (lf 10000375941) (lf 2072765) (lf 9076870068535266164902) (lf 138551887888456)) (node (lf 117108525703317) (lf 1679437) (lf 114852675792889672121417788) (lf 138004682096672)) (node (lf 85837127663780156267462668) (lf 123709622509781) (lf 3440955) (lf 1130537662727225452)) (node (lf 93089501971846011145191444) (lf 15101321375) (lf 85772107743256) (lf 1108016358136594464))) (node (node (lf 11208417415) (lf 17114325151) (lf 1135037413930598604) (lf 138552693194836)) (node (lf 47832447049751) (lf 7449747527) (lf 9408965512754617893054) (lf 1153059504457252902)) (node (lf 18144022470681) (lf 104576584825608356753915930) (lf 3490125) (lf 8559955861018387841038)) (node (lf 9002839869819446395028) (lf 1013431976714764496) (lf 98966515908636) (lf 9445669804630327558180))) (node (node (lf 13758472325) (lf 1026932878649892996) (lf 68727329169461) (lf 1130534357749841932)) (node (lf 118209782210711) (lf 5839167571) (lf 3227913) (lf 1071964473856475204)) (node (lf 15436406918) (lf 6510321741) (lf 3490145) (lf 7674584206371291693076)) (node (lf 7010591510958326464662) (lf 7315726437) (lf 98966650126366) (lf 8560226107782356140102))) (node (node (lf 12013707411) (lf 5436416069) (lf 113039213249465437307715638) (lf 1130534358286712852)) (node (lf 119309428007063) (lf 9003002018649834406036) (lf 3490079) (lf 1130537660848177232)) (node (lf 164933992415244) (lf 16980353229) (lf 3187075) (lf 118759604289568)) (node (lf 1564861) (lf 7986815079) (lf 117659824472116) (lf 1564861))))))
set_option maxRecDepth 524288 in
private def p13794 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xac02484e10a4614dc09687bd03ae0572001c01700f6000c024406782c2218a001c4db0afe139426e8581099e030c033800286870f6422742f78f621eac0b587a300761d2420882c705ed0cce1f382eb04a10c1603485ee86030c041a1830485f30df409142f78f720a2e212824187a2113a0b0c2f705f205843d741d188b60832060c2eb0f75012e3da804b07ba030423f84610f461ec4268833307aa102c3d987b902d61eac21487bd005e0f2414587af07ce1eec12387bf095e07440ac87b90f7a1efc25786a7079a1d9c07f81f9036a09043af876f097203cc2d241d18792070c1e687670396074435386a503061d2426f82430419137e028817889a31edc1f287af017a1eca23fc3dd10c111861ee8411084e11843d783e506661eda230c28b0f6505861f387ba8097012c3da40c1881e1092025c04b02c20ccc208840b0f4605ac3d580c102b21ee43de86a7048e09043df84b9095e185a1e6c407025a0c2429a847f0ab215ea199c3e9084905861f48860828f134429540798afe15da025c7b310ca1ec443687ab0096102c2068079028e03ac3de87b90f6e1a9c0fc8243048e09043b787bf097203cc257875f036a1eec25281498936194a0a3c40b081a03063dc87bd048e1efc4188828817b0a2c21440798f661ef40188261009213842918537025a1d9c07f85b080971ecc3db81610f461024018804b01d601e40fc8199048e1dbc3df80ef01e61d9c3af81b500fa1eec072849b060e0c5413387bd0a6211542c0857308c101e63db804b04c205843d1840900f21ef421283d107da0fac3d787bb08aa02f429585590ace0f3421680c0817b1e8c3db824f054a1cec05e80c1889e1ee205ec18300e21d2203cc1d9103a1d9a025c26102c21e8c20480310092137427084db09be1604291857f0af2159429484cf0a6e13942808267060e012c03c848b0f7a04b43b380ff01c6030409583a702921dba03cc3d30849012e0e1804b0ece07643de842507a20fac22787bb0f72115421683cc80970c1c025807900f602f43af810110c6030419983a705161ebc12782a50e76007c0578117028e1dba0b0c031082220cc0b0876703ae1ef4096852f0afe136c3d9803104c22074024486d82d620bc3d1486b83ae0582434c01904a11ffe217844e81f703ec3ff486789da13e2432c40f051209b2060c331066a0b9c14580c090c70b9c17b80c184a21eba025c0c1000604ac025806700de1d22130c0130032005c3af87af05ee0fb4145826090c31034212485f847e21761d2813890b7207c2984859878e122c20982ae904f010c413481d81de1dba096c4070612099a019c033025a030a3fdc46b0326111a070c00501c1070601d815e837f070410081be8eff0e6c1df475d8086207207ac77f01cf03d43ae40e381ce0034071447588ea1dc40b8878088eb05d40bb876c88df00840a7444788ea0f4c2374445888e0f44222459b8b1614162b885048a13149428441d387f2055a0e6c1d3039a0832290c07d01c112360c484910ff5122622d8196878f12241eb848c878b0f1c1a083c48a33166c0fe85250a410c6e2be851883bb121c24281dd0635215e0ec831a824f043c0934855873e0efa01bc03704cd214e0c7820c90a30094057484f8b12152e2be854a909b102c212484b8afe14ba1abc34906ae0aca424c1a9041909f61f1827d049d211e23484a6908b01f40574843827208fc2284841874a08fc25e44538476114a41fc37904a60aca41ec4950742120c25d483b821a08ac05b812e8953043411780690261127e10b843b093d04e6088813888af125411c839d098e12ec209821f06ea12a419dc42f08ad0abe1ce883a85570aac19d82ae907712542638839847212f241bc30d09a613ea09dc349068204ea22bc493094e12a422b83f107b50976012825c862f010418b483589e6156a274c57d09d10c5e18b841904e120ce0ea8160906308f4408482f8822057a27bc1dd09ed20b61bc82b69057063c0f04829895e193a3ffc07d01c912fe24a84be8aeb0b841ac44d189a215d212fc3f9004e097a27bc45709150c4e189828504d50a1e1438115881e09b2029c11500a502a605484f689ab135427e45458ffe15120b1c49502c6105c20d84be904f107413640a98b22156a04cc0a901320042051c09501460042092c37d024920961bc82fc902f043c40b4815821e20522a1c5910a85208e22b846a9043124c254481f8b0214a240ec41d02c115362c8854c903713b42ae44d589aa151240cc5850ab915462b085508a9f131432644d389a6153a407c10f101d205e1c08815843a049a409c5170afa13ba407c383101d204624a84b8901f0894093480d885e1102215c5170afa1622214c429079e10aa405c3d707b21132404c3cf07a21132403c4d70b191456247851489db161c276480585be0c32401c10b06de046a400c221013a0ed22b1c12702460884058451586de1272229c111019e04e2228c45107aa114a26cc4d90a291336266856307991fee3fd84b48fff15c42cb47fd83121fee2cb85118ae21442285c5910a151fe603e80108fef044409d47f585c20bfa2c2c5870b091fce2c884f68b1f166427fc56109fd13ce2c8858e89af135c2794125821e027c09247f187b20f54088813901a2033c24543b5821e04921d9c2d30c550cde1da83370765) (ReplayFast.packedGroup 6 0xb3c39982a9055612842c584bb063f0ab402b85d485570a6422e85d5042e10ec1b58057055a150425d84db0b16047c24f8087098218e42d8837106520f041a582aa85ff0e6c18f42ab85f60bfc12580850a8e0aaa154c365041e0aa421d845f0942162c2c684bb09ae0a9c39b824d0b850aa61b2861f0bae093402b87370e620aa239bc20f06ca015c39ac08d023d1cce1bb821d00ea049a2a3c731023d0c7e18f83c089b313642a34731897613c22a8c5510b311a9e1fb81508d4b204c0d245cb887619322d7c023029d16b616c862a8b4b02d423b81e28aff015c2dc457b88760dac24f858b09760ab41538057049a172a08cc23500e6138c2f780750b0e01cc16c8119077a01a431585d500ae1cc208cc07500e60b6408c85a50b0e01a43a287570e6e175409f80570b4e05dc0fa8750823301d42c3807305b20b6c2bd857f0b4a01a43a081190e65169616d84288aff01a4214857e8b230fbc0a8458786ee20522bfc5c30b8e011c2ce8573043e11142eb843b0ea5046608c813f0e7e015c2d3857303ea087c3a784450c5a05c43a9849b0e9605543aa457b846a15ec124821b00d215fa2c0c05708761cd22bfc17702ea05bc3a3874d0afb05440a783cf000a057a2bdc1f5048615dc2bc822f08fe01a427e851102de06122bcc5b1027e17522bbc377024d15ce11a81f5049115c601c87f88adf01fc0cb450d894e14340c4456d807613822b3c3d908e115961eb8342848300840a9400380061fac120816f0fa1000e12087d10006059c3e3400380060fbc42645598046156222cc3a30fed06de22c819682ab008c1fb81b702a9158e16985ae8abf10dc0bc42418006105c1208003082e057c002855f0fd605d40a987c68abf213400140b180fa06c4058455987de0a1e0d88154822b063c0f140038fda0a1c00187eb000a04543f08559057e1f9a2acc1150ab21f82213c28d08510a262078289084d04562b1811480070014001855f0fc10a1e14387ec8ac3057c1e78152850f157c3f085610eb60a1c3f5816f002e1f42143c5490f8e059c3e8804305860a1a2b0c5610fd609143e881670f8e0fbc20784270ac70a243f44561807a000e0b780030fa1157e15f87e70ab30b1c039875a8aaf06bc0a7433f8a960cfa2aac3f702a9154e05287f48a930fbc0a94287850e1f9a1fcc3f902a50aee04e822107020ed215ac2b5068a0aea27bc41b09ed14fe219804e8a7b0ebc254855c8a6f106c0af404f809e05e2272c41309c909f6150827c8a6b08f410642038406049a299c3df084514c60e580e48a5f15ac211452b882a09c2294c23f0a4b0e943fb4523843a0ed228fc237026914760c880828a37216c133451786f20bf428ac351056514062b4842289eb0e9409e44e780b20042272c80b0909138e1cf87f689c3105c0af41dd88360772073c0f701cd127e247849e89bb124c423445788ae0aba08dc10b023504c608681308943123c250411d8216047208fc10b023d04ce0868132825f043409744b7892212da259c491096512c624884b0893b123c24e44b5892212d226dc52509e913462b0855e899f158429f44bd8a46138225dc5710a7912e62be85168953161c25444a78b0e129a255c59109550cfe2ab833e8957154c19f44a98aaa0cfa0fec51f03f9129e28e81fc894b0f6422042f9821e0be223fc397095104ee11b813a8627125441c411380820c4a041c1130105118e24a84ba88c3125425e4121821e0482091c10f024504a6087812887db124c25343e78926129209bc111026d04f6088813c826b044409a4309892612aa130c2190a29091601d882e839308f441e4161892a2102076c0c7002103160358010815f0724106402d8a5615642b68422805709141064001805605dc3d58001006200b43d84001805605bc3d18001002f010c001c41d02bd0006015816f0f4605dc3d5800104c21d9a000c81d00561ec4200827b00060c1c13385330ade139c297857f09b605bc3d180af00761d240248001002d02be01587b1080209ec001830704ce14cc2b784e702de1e8c0578001018a070c0ad40af8f6200ac200827b00060c1c019c3e704cd005e019876e800700ac0b787a302ee1eac13087b30ece2074015876700061d7c0bb87ab02021ec40b787a302c21ef418485ac80071ec400b8003015e1ef2001c02b02de1e8c01d874901da09ec1848002815f00ac0b787a302ee05843d5401781da005c01587b104f605bc3d181770f5602bc3de812d07cf14bc2bf84db00910f362c385488793107413742f78866137a130c1d5007e056a0b0c1d708360572061c4130ffd00be020826a805b00bc01687a30ece03060ea875c815f106c435408f89361932015c7b5005601ee139842880cf0f9c175846280970e741e140458b22146c0fe402b8f6a00ac3d98289085100ae3da804b005600e43a487b1058e1ee4205828a80571d9c40e87b30ede098406180450ece023c3d887a3081200ac002800d0d4a012426e84e10b02148c29484e30a6e04b413387bd060e01ec3af8067015e0cc41bb80710ac5023e17b808f01fe1eca047c7b101860bdc01580450f6603ac130804902021d7c3b7876701d6137427085810a46138c29b812d0f7a01ee206807b04c201c439d8119011e10941f683eb01821eba061c7b3007e1d9c40e82f704c200fc3b384110f62)) (q (ReplayFast.packedGroup 6 0x114a3dec50b09d5149604b80a70021058e06e81388077058c01d852480cf019c19947bb837606f401181528f730644008435186f2094c1a882fa8a4711fc1178522853b0a6c14e81788a9300842a4419383260832007c00f01c9069e0d3820c86fb0e9411f84be81330df404c40ab844202aa283c0bf072604ba1a8c3510561133e26785068f6710d43d942a7842a0a9a3dbc38710091ed61fe85328ea705143a942a984220aa2298c0810a610db610a836c8f630e643d842ab845a0aaa109c367042515ee10f857a8667007419944a1842e1282055c37d015513de18a84f6825b00d409644e3846e138a0d6c21d024901fe0d6807e87f3009c1fc453b843e14ea392c3830e490f2602183c883a7009c0e947b3874a05843b184530826122a21ac2370e8d0db61b6843481330ed4093804d01311ec611984b28f5f0d9c044821902350aae1c882aa8f570e1c1b183ae8f4720dc097476f844204923b3c393017204ba3b1c3a5047e118a27ac0cf0476077a0dbc23f09e901fe03f81b6882b1054226475f877a132a037c03900dd1d6e1f1824e8eb300842b34147804e159a033c14700cd113e209844e8eaf1044212475588161132137c32304dd1cfe1528281049d1cc61c6873e89bb0dec11184dc886b015c08e42a785a60d7c02b811d0e620a9a1acc499086a0d623a9c36305511d46407801f0d55037606c80dd00211d3e1c5849102160d8c25442a786be0a9a238c23b0746037c09c43d787ae0f3c238474d852a0a3c20782708e9708ec06781348e930e8c06881368e8f0e8c06881388e8b08c4225848c8e8308ec06d81348e7f04c439dc0a9075d1cce3ec82770fbd1c9611283ec85e30b7c17844bb870612ea355c3830d551c6e3fd81b88e0b02740df46e587061b9217cc3a108c5027e04f82f88adf08842b7449f86be0d0c24f46e985be12aa372c09d0d551b7e030880e8d5708941da462180d2112c0c4461f80c2048a1dfc39b064e0efa302c239098e16b229dc3750a7517e622587fd096d172e10f84c90ae5170e10f882082670e64119847b026516b610d81f70491160601d815a8aff015c0bf418782b2061a218c4310b11068625c81a08af708e426282488af30e84189456f813a04822b3c3f302a513660c484d90595151e26483ed104215061f88567088514ee26488208a730ddc399804a88b7116c2b74133817e12dc2c781328097131c025417d808a140c0be45238a12062228cc3f302a1142627f8512830b05640c2419d833a047a26dc3f707e60c2226ac061102d128621d836b094112ee1128820893b0894092446787360f0a218c54b05e1084e109845f0939068e10981a3093910ae18d84fa85c713cc25a408385c6020a1ddc39700d204ca0e3c159038d0ee608c83c4876f02940de43438b1a13441d5431f89aa0b2a17fc49108f6063428c4269872a0a6413442e9889612d2166c47b0c850aa6043811a834710ac0d14269896a1514165411985b20b6c16782a90232130426483bb0c9a18ac10d836b04d202ac24f858b097610ec1b58299063d09a6134812700aa0dac21d849f0b1612ec153c299055909a609d858b09760dac14c843b0af60ab402b85c282770dac24f41198552086c08c82d905b60b3c09d837109ba0bfc15380ab05d20abc16682690c2619442f8844b0c8a0a641ca822b00d211ec1658545096d0b3631786050c32189c2f2822b072a112c132847b00d212dc2a282cc85d30dc417f845104720e74231885908260d0a055c0ab076909a613482a7846e01cc271426980e60abc16c813b06e20aa410d84dd088a09a403a83b684d30b6409d83710552086c26e8075088a119a09dc2cf05b60b64154826907720ddc1ba85ad027601cc03a844504360a9c124823905d210c2233c5cb08cd10c61db8650854f07dc22285cb0bde15e43ca413b80e604ea134c2d90c560b3c16d82d902320aa4134864d08620b6416782db02320aa41348445054d119e22587590e7a01a42bf43b78be617640348580854f0dac24782cf0c3a184431c86430b960a6412682df071e099415385390a86153425582c909b61c14224864f076e0c4a218c2cf05b60b6408c82a904d20ba42d6843106d6187431c85cb042e0a641268733054e17542a080570a1205fa218c39b0782187c309863b0ca2093424a82af0472118c240830f089e0f4421a815d04b60d640ac86aa85d318ac2e5861d095a114424884450c9a18e410b836b072a0a64225824d054e1c6c3ed853909760974255858b0ec60ba425042698436124c1f6882108ca119c22e84390886096c1ea8431085e115c243826907360f0419385230c3a18e4315829906ca0934153853b0a960bb416e83590dca1b7c25786e88a471884317863d0b6a0a641b2824d054e14ec2a582f5010a02241da85d884d309a432786110c3a190c23d85228553046430882a908ae193c15484c9043e0b641ba83ed10420fc422183d908e20aa4264837505fe0aa410f84c906ea0fb441083f105b2110c1ea82db04d2190c08c82a9043e13241ba83ed10420fc416c844307aa0f6422b8487045a124421782db072211ec29185f90896083c0c687250a33146425b4523889609943f142a985b20aa431544db872a099423d82df06150d2e1bb852285530aa432642ab88f612ca154c601042e10ec1b5829905b6) (q (ReplayFast.packedGroup 6 0x12542428487060e075c01b86b483ab06c42d741498026098c03d8497069e0d1c24a83530db21c340ed82fb0e16052433c81d5079e121442b84868293098c24b8353092a0d3c0ee86b306660bac293884b006e0c1c2728709025b112c31e403980f6108a00ac70b07ee0522009c3bd00260ac408982630525004e01c81130926004c00a87130f9a1c44102812d03b6023c38a412d8d6a05ac3644015807204b4370881307c6101c03d84230ad6207c00a80750cbd081624c8495061104b624a845081f70f8c1ef881480fb00b400a40138072044c38c87290dd61f343908495101201ec00982410cc20a943ad8527109604b434b816f0fbe1afa009c01302a500e60898039079e01f407d8495040a076c32784af0da50816203811300f612541f0864f084612bc2b586d3103e075439686eb04ea1a0a0eac023050d03ee03e84770892044c1318039083e101c03d834f06a60ac436c831907c60814211856b0ad2207c425812d0d1a00fc0ea80fb0cf20ccc0ed870a840b1f34158807d0db20f8c203807b0e0e10b43da8569040a1c2c17ec45509990816158807b00fa1c1c3da856b103e1b641f18039079e125c10284930416055433c82fd003a11cc12782a51016196a07ec1770d9501f6089870305621c64257869280730a34089850107ee0fcc1ee840700f608141a3866f0e221b7438f84230ad615a440f884b04ea04b4163867d0d2219ac01180fd00fa00e4008804d0cba006c12882e7024e2112337c3f707ba1404089807b092612543378693095e1d7c38c4693892a193a337c42d080e108c2b4884b025a0b1c26684550d2619bc01c815f0dc705bc35d4501880e044c03d87030db20f8c14683f307ee1c1c385842d08aa1402146c499092e0f6a089c3bd051a0fbc3e6884d084a1d5c206870902921c1c38686b30e16044c387824702d61b1a0a4c497092605540a443bd80f618720a4c2fd08d5044e2578493092a052203dc07b02250ac61de8493092a132a139c355068e0acc3ac82b0822709cc08983f90dc509ce08983f90f91044e08987e104e60fe436d4273822609cc0b783f9104e1ab2089c28102261f861f787e0822709fc13986f90e06044c414875d082a01cc33486b503061c4a414c3110412082c41381e4904b05ac35a481d852a09b213ec01904f9205e24b849508361212058c02301610c4624b8495062109d613a833286231064188848483b7125c24981b303b51f8624c84970fc120563e686dc90271f3438e473f8f9a1bc200ac01507be1cfa3fcc2a5049d1f3624c84931025105624c849508291f2613d82810da91b8e37782770db50f861f183e10dc51f0610e81208a2b0de428a83028f5b06c423747a7873208c423f844b09fe1fe22aac39f046e04e2204c1b30aa900de20480368c4710ec3114753843e0f9a10cc21910ce04ba2a3c2a910ce1d9a1dbc18f03e60eda218c21308be10c204ac21d0fd5020e04a808285d308c4174452184221d4a17fc3750a8d08b611682fe84bf0e2c12f83ae823b085408e42e3807e148212fc2e30ab5097604e810884b7097c12d825d07ea06fa2e2c36306be0d742e2405f80be00420b4c1690ed9173e1b0836306ba173a3d0c0a1005102a6054812e8e770e3439d812e834f06bc0d34535892a063c29a417182e21e9c0ba87a08f4f05dc0b847a182de1e820b8c7a702e2059c3e447a78f5a05ac3d347a58f8205d40b787a48f831f040b387cc8ff7088408787b904191c163fd8704900f0ec405481308feb08bc39841c78452071a007c00b001d14661fc851908de0ad2244c18d087d11b623785af0241076e1fb846c810308340ed808083b31d8c10e87eb047e0e9409c81d90a52058408784950102014410640818102122239ac21106d21cd2031c3810136018a0b1c3a302c512de11684b682471a9c28c83e680c7018c091443f841e129a0d1c3f3087d067e1088087033e0aa2045c45f06ce022c0d144b7872212da0fec781100e084a0d0c1a103f91f6611e87d88fc3103c1ed423b84761fd207cc0f909dd1eee0b087630fe2113a27ac74b019e1f8427a478184220da4046811a8a0f08ac283419f89de12e40cf4555804215520b4c1690f01105e11181b504910c2620b844c837b088c3dd8308837706f401181ba9007088c234837b0611166e04e880b0add10ae1f783eb037d0f661ec83d509150c8619082e104a620920e2c42b038906e60dc880302a506062cd818090270fcc22044b788f612da2bac2e106420de412982fa81b7036c06b80108327125c0c9455f86f215d20dac1b50e490146028855e89d313ec07cc4e901f1202e4018241037116961cc82330fe613cc2d2480383720fdc0de47bb83760fcc3dd45f9872a17e23fcc599096d0a7614e820c8feb0e8c06f813c8fdb135c2cc47e18382078a17ec353068e0bf23d1c40b0fc106d60da86aa87270e4c3d1477586d2022408d416982d21dd23f5c23704911fa6005815a8433086440147e7827200e43fb47e3909a10943f0c40d097d1b4e36981770e31070620d81c082e705cc3b547df807e1382280c4cd0a011f6e002815a80770e9411f803a8fb3120c25f47b1889211dc1be42e9872a0ba207fc0ff027116963d885a5025d1f4605a81e28f8f0d6c40040ed819a03b2041c0c7010509861b782190236201c13047bf874a) (ReplayFast.packedGroup 6 0x82e262820b034509b642e826d0a510a8619283c4852713b4290408b831a022a146c38d107504ce1c584b4811f0e0c04740f3889601a409940e781ce03cc3b0428788d2154a142c3a70ac6169a13ec237073e1f9c2aa84e30222124c10f853b0992092417b815484eb0e7c102426184c213aa139c0b90e75082e105846284db01ac2b84265843a0ddc2bb8265076902663fb87e70131099e24882bd057e12a42c984b084cb155400f84e2809b0bc4026876684c713a409742618fe611fa128c2db078901362a584fa803f013400f8570849f1fdc120c1ff024d082e209833b104108261ae83ae840b0dcc16c83c281530e3405483ac83f7122c29a848483db0b7c0f1c3670861077629b81e302b5076e2c184f305d1017e225864680b7016c02f41d780ba139a070c00901c10756174858f08fd00761c8849105be0d741d5855b09e6153425984b1061607ec00e41cf89ba0cc20d9c0ff0fd506c61d281a2830708d40c141a3898a0c4a0cfc2150ee9060e0f8811482ab14c4106414984722042096c2bf0f3d01260a280490a4104a6193857310b103f61b180fc82270994164410185a60ec207ec145075a206c29040fb845e151a078c1f1049103060f6814b031a067a058c47f053201a4169831e815f01a4291408f844a04a203dc23f0e8d01e61c0861e80cf0e24169849e8093206c19b404388760a9a01cc835075500de11b8458806b11740428260806705042ce4031839e02ba016c3cf07aa110a00dc469076d00663f682e880270fe40098017005a004c3f0801b00f600c436d86b500320f94150824f0a4e05ac36481db0e2a10543898035080a00ca01ac66905861c4a019c6db07ca0b3c01e84150e2610b426684550e2e1064188881c806303c400d802d002601ec13e881f0ad605bc29983ff0d7a0c44359402d805a004c01880170d6d00c601680130fc205bc388401380360b3c13980130062023c378403180261b5401886ef003601ec24c849504fa207c0b7856b0d5e0c243da86f28063004c36a801b005a1bc4150801900f60f94127852707de126424b859107b6104401c86af0dea05ac0d986c2805b006c1678030803700b400d8037002601ec01986d50dde0f941f780350ab2076c33a86f50666149c212803987f6102c20686f30dee10b417e403580261b0c01a841102d61aba01ac3ef051900ce00d87e1005a00e4381402d805a004c01986f302de08143574033805a006c01b807b0066076c20a872307be00d40b786b8806b1d740e181d70e4e0ffc22a84230ad21c2403c828508fa0c1c1e44033805a10540bb86cc805b006c01a8033003600b401cc285077900d601683fd007215ac02181db103e00dc1ef807b0092060c35686bb006a0ccc32a87ad0ce1012601b881f07be01ec0b786ad0cc600d40388654807300dc1ef8038805b0ff401b83df002601ec36a8049005a01ec01a8657081211bc37a81b1066619d2024c1770d85010e1a78353083a1d7402180c103ae09b41388285063900de009873f0f9a01ec30e82850e0d006e139801b0cb2023c37d86d7054a18aa00dc0130dda1f8437c86d700f60084237815303320fdc37f80370362006c33b403780261bb43f080490df1006e1f1833300ce207c1e5852e8027004c00d80370cb200840a9849500e2199c16388090df901260bb86c4806f004c13980b1003600dc37c808f0df6100403d83e300f900de0098273011e0fbc00d80b1002609cc03d8499092e1bec02486fd080610b41ed840d08221c0435880370a92196201bc3e5092a0a9401a85271096133401b84790c65012624c840b092a113200dc499092a006c3aa80b100920a84151801304e6023c32e8071058219aa024c01304e6098c03d80fa806309cc047401b857e004c058827301fa1c4c1f7808f0e3a0f9403d82410cbe006c01a852d097a00c402482c10cda091435c816b0d9a156433f80f30d3d03f605882bf002609cc047871d0542098c03d842101f70a4430c40b180261b5c05880fb0db60fbc24c849708160f6a07dc0130dae0afc16086e10cca15b4078c16f0d5902c615f86e0811f126424981a2806b006c3fc401585be0cfc17840138162004c00a803382ee1b1a00ac2b1002a004c058811309261b4c3e6808f01f9007616284aa8027004c08987170e061b6c058849704121254105801d079e12142438307062a1a3c0ef8033040a1c4a019c6c901e2006401a807b080600ca00ec01302261c5c05886c90932125c1ed841b1049005605880130226005436487150e2e20941fb8497093204b200ac0fb002a02c4080815507ee1004058801300f6125c24981770da21b04339801d08d60b9c12885271096052427b88170d0e0c1c01a8266829305bc354412d88360f6a080c1770d9d02c6009811303b602c438a872b03aa1b8a058c14903b6004c089807b025a1c5c373840107c2108c2b5881f04ea21a434082e7020202c434a86a301de077424987cd0006126c2d941dd85621cba0eac497092a106c0eb8486825b05240ed811300f6125c1a3849506a60754181812d080207742428487060e0c540eb816f0d5a19c43428333006a146a0eec1d5068e0d4c0ed830308360774356867105d618e20eec1db00f6044c0ea834706a60c0c0b7812d892a1b6c33d833305d6149c42581dd082604b438941dd892e)))) (q (q (ReplayFast.packedGroup 6 0x1f0402e82210ff6030c027410f83b20b4c1c3849f0a9d03ee00f820302aa05140ad40f58406007c0aa82d306be061c1c483aa810702640a18203003e08e40d180fb026e03d41c382d3010503ee1018137005a007c0d182d3070e050c04140f5898a105a061c051049d02661018099003e030c1d384c50249030e16980fa8133030c101801f074e03d41d2820b0132111422383310d3a1e5434d8797021e0d7c1c382990a7a0b7c311863a821f090432240f5840600b407a802d06be0e1c1d7855d0b0a025c0b5402d843a08e40878495098a12ec355880f0af600b43ff853f029208340e6845a81eb007c1c4818701e9030e1af801f01860e1c1d7855d09da0db42ea4155874a08fc3f3885f0a52044424a821f036215ec02881548187070c061424f87b20df20e1c4ed0385088606d885e841301a43fa412589ba0492101c64f07160d7c0ffc2d30071068e0a185ec830f15742c2813b0c91056e03385da827b16ec04bc22f012d03ee1c481ff0c99030e2ae815a8117080c3274083893e17d200fc0c30b5204f404183a101f611c401182090982026408b80c3003e17ec303808b0c49030e04180fb022211c401b80c30c9a020c07d813d0412130403340c384720e8424a821f098a15ec0d18463018601440fc88490ea503ee11085b0816308a40c34083810602c42d4401f803e18b2058c0b1028a03ec041824f003f007c2e4424f8162051407d847101060e9c2e48023099607e404a412180d202f207dc0fb010616a207dc0830162050c2f340838b6204f405882210c9e11c400f823701f60ea426181210c261144041844b02b21f2a110c0b1040f050c2f7413d816204e42d840fb806e019407d4139828a1752019c0330b4104de0a181450b7502c60588139026e13040e4813d03f215ea09ec3a10472118c24082a306920c4c10f8493057e1ffc21b813d0ea504e609c864e816318ac09c81370982193c1d0823908c60c4c24080b10bde210c3ff8315040e1932104c02303b1081e21d8794816304dc09c864f074213041898449071a02c209cc1390c55080e261864c8273080c09c85ee840712b409083b308a2112c3c74177846212442444137826e18aa0b5c13b0be1055e23f85bc826f0b4c0ab813702d5055e0ab816b86be05aa0abc12106be055c0b5c3890762156c3f9847f0bdd056e1c480f482af00dc2388581048e05aa09ec20d035215ea09bc793024301cc01b4101828a082207dc231027903d61af810081cf039c07a40dd846a080a001c3070005029e1ca8266812f050c139408f827e03ea029c15b02e1008e1d180970046017402c80c501ba04da011c3a3012e014c0bb80dd018a008a01cc03905d1014e11080a70241008e3fb820700a6093a010c1570046008404740838b02020a078c23501e1020e11d87e901050b06225864e857f114422782f882e720841f3837b07ad05b61d087d8810708ec3ed808282d30d841b185da82cb05a40b2816d02e505963b881650ef105ae3be816b0eed0a1e1b0835f0b550826104881b0f5d0a061bd8286806b15d401a832084f70d742e6427784f609dc140878a84f71e1413d8786857b0e3440341e5831e079206ac733050209ec3ea4053868a014a065c0d50196004213ec38905a6005a045c1eb011509c632382cd0c1909b61e984a484d30fd438d42418bfe117c31b41ff86c20ec440c813a83f70ba432341d18fe611fc2f640b7816e022410c4193832607ea0e1c5fd0a4217420dbc23f0926044410f81b1098a1ecc02881d10ec500fe2c0815b007e147a0d9c069034d04f622582d304d104e61c582d3053211fc034844b063d0496198879a81a70e7c11b821f099209f40d981c28017053c353800a819b132420b409f883209c418b803d036d020e1d180dd027901e611f826c80c7049404f820103fe017402c808280c301e4030838100c60244066401f874600dc11b880f0d56007c09c409785ca036404b851c8193032406981d68107020c06280ed026905de0628240824f0bb442784a0819b049c0ff80c5026a093c066817701d9031603680c485631d2c062828980da1d02122c3a5025905de1a681768133087411b80988417217c40786ab003e14a20e1c37509920f02001c4ad03860f1c23d80028407086c42941af85e60ce417a417783ae080c029415f819e1d2c081806b00da028a096c239043e0dfc105402d8dbe00b425d40af889602ba05ec231091901f611882e908961ff2018c3b30001005e1b083430425002e1fc80230601001e192877e8007005c3ce80bd0f120a04005800300621dec00b879d0d421a8c0bb81750f06001c3b94031802e05bc3ce400b802e1e74005816f0ef5002e00b879d057a02f43c480170f3a0f8c00584e10f3e0ff42b0802100fa1ce2005c0170f3a1a84351800b000a05dc3c1855702a60f3c1e8815d02f200c2003c3f30ace05440038005035e057c1ea81790062056a00bc0170ef60afc3cc83ef05121e341f784270f2221340964017802e109c3cc40178f22091400b82b10f190afe0b38772857b05d43b940bd817a0fe43b940bd817a05d43ce42b185821d0a05ec0bd0f31090609b813506820902072c009000a0392153c521103605143d5428786460a1a00dc22300350a9610f82fe845b0e4411641a7846217e2009c013034d0a8e1d0821f0472) (q (ReplayFast.packedGroup 6 0x324344868b06c60de427682150236129c042818b0a2e07341068257056e10cc22040c981920cd2056c363015903261298379107e0d5c1a6810e80ff010c117863909aa01fa05bc00f01260c1c07180af0bde02e426083a701e902be049800f04360c1c2f7822f0172025c19c839308ee02dc11a818f03e202bc0c180e1037102de2f7809706c60d8405b80c909ba1314055822f0ece13fc2cc809706c60c1c0e585dc819302ac2ed40b7812e0d7431c40af810a08bc1c38307012e02e419c82630726079c23b811505c620aa049c0930c85029e1b182088127003c05380930bde050414f801f03ee02dc2ea40a7807e029c049814103ee02bc05b85c8815f0aec04fc1410ba9024e053803f012613042d68239043615cc057822f0c2e01a423f84fd0a220612049c0a7007e024c0ea864e812707dc2bd80b70126027a05bc09d0ade016402e80cb0205029e01f80a70282050c00f84d50b3d029e053803e80ff0e3403f85d5016e184203fc5db0c2a0a3427c84ed00fd029e053801f09aa03242d884c101ae137404540d78baa18e4130819e8193130400f84d5071a08e42bc85b1057e0a6c217847f09f21fcc276855b0baa0d8c0cf83ad0c720b3c41680ad80aa0472053c0a7003e1354034838d045e04c427f85990e620d8c17485d8814f029c03483610fe9029e00f83a1025a193204fc5cf0411025622585f2812708e42d68323014a004203cc4d50b75014616985c6807f003c2f7403b885211d2013c09d019215ba011c239098a16b200ec59508f6134c00e401382ea1462008c2470211003e3008111001e125411f83a5002605ac3a3852910be1f9c01d806b01da004410d81f7021206dc0ba8023041a00fc01381bf0f4205c41fa87e2804f0e9c0a6802703561f8c148832f0a2a0ecc06a861c807f027c295837c804714a41d2823f09be01443f8837c8027003c2d8852900d6217c1d2823f092a04440098043043604b4011818f03e2037406d81cd0376024c0bc817505ee0f440db882d1045008e294806b047e0e943f3885f01ca025403c87b90371004e294806b047e0e943f3885f092a044400f80d902c6016c10d801306f2157c17080ad04b2073418181ab0051004e00f83a5025a08fc10d80df0076008c42f8529022200fc26081610ec609240288037062a004c3d2403f8baa0e2401f407f828a067a01fc6390202193201bc7a30515003e007864f006e02d411b845102d600fc0fb821b0492130421a83a7071608c41e384cb00fe029c259859509a61edc06b860b089605643e940d7814a11a41bd8803037e051c0a48302814f11ec308407f878e114402f82710fa60564307403783ee147c035806d02b500761b1810b05be0074053830a801f071c00781cf0b3e073c2ee8043039e08dc10d83a703b60dfc22582e90b2e14440f28065006e147c3fb834d03b2063c0f8828901ae06f4124807f09460cc407341d988960ba42cb851103b10796118818883b708dc10d83a70996114412481f108960ba42cb851103b60f1c2e987ef08f617020edc44b046200dc032818883b302c42e041cf89aa010c2db84d50086008c05583a7039e203c1988451050a112c03a87e4839f0e2426a8287050a00e20e3c1c7001f022c11184930982044411b82490b6207c4021837f001d071e2d8814506c6071c32741cd86aa0a720e3c231038d05b602185b081bf08fc11d816d0906037c2b681e48397184415585d0838f112c12f419d83b604ea0c9c36304f506060c9850e812b12540888531012a0832040c111092a08fc0b087630a52020442f404586de123c1078057030204ec2c1858d008a135c0ce41c5845e0eea0c0c43b00ae060409d41c3843a11b20e0c7ff079e20320b7c18d02b2141c05f81c482cf059c3e1816f0f510026004800501d105d6039852881030144040416782ea059c3e7407780ee07040b840998132154425b41b780e214a204cc391013103ee22580fa82d71d2c067828903e605aa0c3c20f030d066e27c819b087d06a6118862081ef0cac084400f8b860fb421e81a9041a0bdc0bc8037001e147a077c0f701de1da20d8c1770b25039e02d82b910a2039a0d1c1b70a510086112838309b6008207dc4b70a8a03ea0c9c31b038d061e225822c82d701ac0adc01102050326064810282ab114c3a5838500ca1d120a4c2dd0619000603a800081430e9411f87ba812708f441581150fbe12fa008c0930142004209cc3831002127425d85410e4904de1ba84c907850496225806909b1044e1cc811282430e3c374411388960482087c46108c61594209844f09160c3c1ac40fb871e0a641688112805b131401640f9852a103c14740f5839e1d92061c1eb01ea0aa204ac0c302f101fe1bd84690379010e021862a809f13ac2a687b6808703e4088804f098208dc0218493043e03ec04a84bb0e4a1aac40783f100e2110c09a8433041a072c03f40fb8272007c1af86430baa0e1c07d404381f2013c00f80430982022c10e8237022205843b1852903b2104c0288192808704e400f8043070e0d7c2ea80fb86da13b42ae83b30759010e32280430ba100b611c8417005903e6103801f0c8617bc1d980b906be08bc05440f5810e03e204cc0bb08f62012041c14b02b21daa027c0990106080c00f80f501f60e9411f87e70a521254035810f0a4a) (ReplayFast.packedGroup 6 0x79c00081f90077004c10f84c102da16c426a837f0baa0fb41088521010e052c22e86a48027130404581c90019000600084c1002600ac0fa800d086a087c0cc81230bde175408682110c2208ac01bc18d02961a640cc808302fa057421c817280571b7c09c40018752004c0068435033217bc0a0814b00021752009c1f503ce002c308400d8006190a005c18d011608e426080a1041e17bc0868059001615e41d0844908c602c423b818080171924001c00d007e175400185b100461804045821f098205b41bf83ed08ba148427784b90016021c1088611046a09240f3814b0349003611c8003004600fc1c384c10b621754300801701fa0d8c167808f0bde0e943b181610102004c0db8037048601da005c14506c60102001c00b0982000c2b9821f0115000e005803f0baa1844006800f0bde0504001864e801b002c308803f0baa042c0c3864e8017130411c85ad0c02130401e8573043e014405085ef045e00fc2ea820103ea08e42d683870296002c2be876d0c9a010c05a81dd001a0014015803a801713042b9803f0baa08040fa85ad070e07840ef8477016a013c097863909f213b4056808501ee1874214800b02c900f626080510142130411c85ad0c0217bc01e861080a313040288141014217ba02cc14b091e08a40c681e902fa126c0d04051807e1752027c04f0f0101163e881c4807b07a401e4043845e123c085812f0336086201ec22f02dd00be135802f007a04d2020c0bb018500fe01f86df02da00fc36f84c1027100fe26a816d011613542608239035a16b422284470386193402086008073117c09340318042003c15385d4804300242d84001901e00840004029801205b2013c63b011a180a00ec0ed00dd005e07580428013002400e8029002e009c1d9814106c60e341d8855d09da0db4315402986560b5c12980ae803b187400b802702820d8c014400b88de16bc0e9814f02a2002c00e8005079e09ba013c009035a1752004c03f00620024223803909aa11140e18027008318ac31c843b0296117c3e2403f8c9a00c6004803f00720a7c300880f00120084018403f80721354315403180ea052c01840398012005c30085d5071a064c0a083af0aba13b43c086388057041c081832b016500a6117806905aa0af2013c0090c01005e00b85ee803b00a42c88276802f00743df8611003a005c03180270142003c2ea810b0452153c022862a804f005c00e823f074a1f9c294806b10be03b412c80a3018e016c01480090025007600e80170c2207d40af401d803a005c321874900da01ac05180d10646041200ec64f002e018c00782ab0b2617540858176802f005c00e885f018e08fc1d287e70a5203140eb809b0f81007600b8061003a00ac0138625033a18fa015c641003b007400b802b06ba003c1c4806103fe0ba42c98585042618c200ec02b002e0184319801d001d00ae00b80278d561d44407809100b20314076851e803b09f43294017802e007401386250346019c31f4027803a003c03d80170b8a00ac0138629034609f4324402790be14a405a8065070e009c007808d05be078c0d186308057007403d80170b8a17441c4885f016a14a403285c9004f0b4c14c83ab0ab6150c2a682cb0f621eda00ec01d004e10d431b4027803a005c2e286410c4a0e1c0ff401d802e171400e8389004e0ecc01c4027801e0e24013855d07560b4c317402789da1cdc319401d802e171402883890072177200bc1930baa007431c885f086a031c3df81a3001e02340138237074a1f9c02d8529092a003c08880090c8a117c10981e30b120cf42a58017035e0b3c12582b504da0bdc0e0819700560582013c00f0142023416f81e30a9d00762ea80270216007431e81550c7a10d402e800e803b003c21a808d003a114c1a0803f04620e2402082df00be12d42c9858504261912020c04105d100fe21a803e803b023401f83890216007430681b103f5007604682df03c60074309403f8ca207b43234027886a042c00783a7004e00fc320805d8c12061c31a403f8712042c3278231007e017c25a859302ee1832020c08d0b26166427683cd0e9e134439a82ef052e0eac02a824b059e0aca01fc01d0c21009e1bf8435046e114c3a581f5019e0d34039807109ea041c1598195065e0954158401d803a0aaa011c19900f100260cc800f0bde066403c821b004604ac0cc83a703ee024c1838009015602743e080270b360324052805d00ea064407480b704ba01042158291065d002604f80088047066403c80090dca027a00dc199012500260048199007d002603f80230ede00240b482088013066403f80230036003c0fb80088047066400785ef00fe008c10487c70b9d008e0cc800f0046029c03f86e50b75008e053807f0dca008c0c98199012608bc05f8235031e01fc0fb8387001e0ebc2ad87f30b4a055a05fc1930e7602fc2e040a78332003c05385ee819307dc08140a587f209a40df4009850202944018469020606fc0048566816f06e40a9870480ff066403f40af81f20a5421283eb07d20d42056c21506c6046a03cc00f00fe16c40218145028601e203fc5b1015e130410d80f100fd02a610d80f080ff024c00780af016e022c18380e30bde08bc3b384f9017201fc0558239092a010c276822f021a130410d83a70baa0d8c05482cf015a))) (q (ReplayFast.packedGroup 5 0x7c0358453003a10a401780210009001e0008017007a138c13a80650982001c03e85b4800f000400b864f000e000400b84e300ca09d42608391058202f2003c001002e138c032827509820dcc08c807d0c8e001c008403d8002005c01e85ef0982044c327403d8002005c1b981190077119c321864f006f17bc01b85b080730b340d9403188760dac01a84cf006100de05c81c50a1206a201ac2150afd0016002805280671ef408f403180ae10ec156402d80ae1cf2015c2d10c3900a61b2803880470e5c011402588961942006c4350019008e118812480430fe4007401f873e03fc42a400f8522003c30e401b849a187200cc1190095005e1ce84c70409005603481a9034e144c23b84ff0089004e300864d08be18e2008c0470c39003e007828301a9003e06a827f04f21f5a006c2db09c601ac036855501da0cb43a68251004a0042005c4e3073e01cc09b400984ca0002001c22307da119422e80090446034c22b800d0b6207dc2e5832d0252096c00185e90c6a002c31e40038006114431382710c36017c12687dc8007000c327400d8c72115c069800d02160da4044800f0c9e04fc044836904660134321400f8bd617942f9838f0532124400a400d88ae034c00685eb0b7217cc0668235012a02642f1400d88ae193c1cb810d0922003431585d506ca0a641a5808500290036075845701a6174406681b5046a114402f80e304e203bc3d3400b81e61842004c39b02320f0a000c0010c95000e315861d01f61842000c0010006006c0a280208007002c00b8003001e000400680190ba9000e00f80010012008c2f0800d0052004c118801f0006000404a81330b260a4c2dc401980321482014c0010012007c2d040138026007e00081d5002f000c32740138bee000e00080130006003c0048029005a008c09683a10b46177c00085fd0b7e0d8c04b40038006004c01685d48007004c0008003002e05141538521048a04b427583a103a1000e0098001000609140144003822e00040048033000200242d083630005004e00580eb00461804009801b8016005c26a85d48027002c3268013002e00040a281fd0c86007c16a80488027004c000800b002e135401840138016006c00b84d50025006e0058001002e135400d401f8c7200d430e401b854e176a009c36100020a9c09e400d80021354014400b80020082001c2090003000c00d8601000205b42d884d503de175401d8363028a030430840018016087c0008199098215cc01587eb049218442f785d5044e04340a08211024600da005c00d0026184400585b1003e13542ea8363028a0302005c0130c2207a400540018332) (q (ReplayFast.packedGroup 4 0x1400680030ca2001c0894003800a000408c84c90016000c1dc400d898e0032004c007000a18ac000843b042e04ec2c58505006a05fc02a85870ba9001e003800109820ee4002811900120034328800b0007000c194800e801b18ac22b82af0a72006422485d706b60dc402b8215001a047c27584f10a161414058817b0c26052c0548600801b115c31d85390bae009c04486050b61002600384c1000a18ac0008119091e10ec1b5864f0a72006414c85d506e200c408580350c7200ac28182a10242190a003c4c1000e0024006400f86ea00ea001c37500060a92006c0050c56000408c85ef006e190c14c82a10056008a004c005000e16c411884ad098218ac0008119073e138c004800b078601940388451088a0d6c1b8800d08761754160802c801b175c012863b00ae08540c480890065001e00084c1077204641968327065210a4003839f09c6002c11b8453005e16042d6800f0026111c1fc8166800f000426083b906520c9c19680050c5617bc321863900360b7c00380390c21001e2e580a90c9a00a43004005800204641b9801709aa001c1df8005098209d432785ef0462124408685d50c860b040798069042a1844286823503ea062c00a40058002005c3278005060a01f2002c00106e6046400383bf073e138c2aa800d046e) (ReplayFast.packedGroup 1 0x9000a00040068003000e002c2f8400780120004002800d0006194400384e300ca01f2005c0010012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13794 : (runProg 6 (evenMask 217) (s13794,get4 s13794 0) p13794).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h4 h39 h44 h56 h60 h68 h72 h80 h88 h96 h103 h120 h124
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u96 (R u88 (R u72 Z1235 72) 88) 96)
  have u86 := (R u96 (R u88 (R u72 Z1241 72) 88) 96)
  have u84 := (R u96 (R u88 (R u72 Z1244 72) 88) 96)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4709 u56 56) u60 60) u120 120) u124 124)
  have u81 := (R (R (R (R Z4710 u56 56) u60 60) u120 120) u124 124)
  have u33 := (R (R (R (R Z4711 u56 56) u60 60) u120 120) u124 124)
  have u97 := (R (R (R (R Z4712 u56 56) u60 60) u120 120) u124 124)
  have u20 := (R (R (R (R (R Z5412 u56 56) u60 60) u84 84) u120 120) u124 124)
  have u22 := (R (R (R (R (R Z5503 u56 56) u60 60) u86 86) u120 120) u124 124)
  have u23 := (R (R (R (R (R Z5581 u56 56) u60 60) u87 87) u120 120) u124 124)
  have u21 := (R u29 (R u23 (R u22 Z1044 22) 23) 29)
  have good : Claims4 f s13794 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u93 Z1485 93),(R u49 Z2578 49),(R (R (R (R Z5647 u56 56) u60 60) u120 120) u124 124)⟩,⟨(R u65 Z446 65),(R u4 Z1834 4),Z3042,Z6228⟩,⟨Z607,Z2186,Z3471,Z6624⟩,⟨(R u22 (R Z1120 u21 21) 22),(R u109 Z2364 109),Z3868,(R Z7438 u80 80)⟩⟩,⟨⟨(R u65 Z67 65),(R u93 Z1532 93),Z2628,(R (R Z5785 u56 56) u120 120)⟩,⟨Z499,Z1936,Z3183,(R Z6342 u80 80)⟩,⟨(R Z718 u80 80),Z2270,Z3596,Z6688⟩,⟨Z1329,(R u109 Z2420 109),(R (R Z4934 u60 60) u124 124),Z7490⟩⟩,⟨⟨(R u65 Z129 65),(R u96 (R u88 Z1637 88) 96),(R (R Z2782 u86 86) u120 120),(R (R Z5851 u60 60) u124 124)⟩,⟨Z533,(R u39 Z1984 39),Z3264,Z6496⟩,⟨Z781,(R u109 Z2313 109),Z3679,(R Z7076 u80 80)⟩,⟨Z1359,(R Z2484 u80 80),(R (R Z5135 u60 60) u124 124),(R Z7546 u44 44)⟩⟩,⟨⟨(R u72 Z288 72),(R Z1762 u97 97),(R Z2968 u60 60),Z6100⟩,⟨Z560,(R u109 Z2110 109),Z3359,Z6556⟩,⟨(R (R Z986 u81 81) u84 84),(R u45 Z2332 45),Z3763,(R Z7241 u44 44)⟩,⟨Z1408,(R u49 Z2524 49),(R (R Z5244 u60 60) u124 124),Z7789⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u93 Z1492 93),(R u49 Z2591 49),(R (R Z5689 u56 56) u120 120)⟩,⟨Z472,Z1852,(R Z3048 u124 124),(R Z6266 u44 44)⟩,⟨(R (R Z617 u68 68) u80 80),Z2209,Z3534,(R Z6640 u44 44)⟩,⟨(R (R u23 (R Z1172 u21 21) 23) u24 24),(R u45 (R u39 Z2384 39) 45),Z3876,(R Z7451 u80 80)⟩⟩,⟨⟨(R Z87 u68 68),(R u29 (R u23 Z1564 23) 29),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R Z5804 u60 60) u124 124)⟩,⟨Z503,Z1946,Z3208,Z6408⟩,⟨Z722,Z2281,Z3633,Z6700⟩,⟨Z1337,Z2455,(R (R Z5026 u60 60) u124 124),Z7498⟩⟩,⟨⟨(R (R u4 Z163 4) u8 8),(R u96 (R Z1655 u80 80) 96),Z2787,(R (R Z5860 u60 60) u124 124)⟩,⟨Z541,(R u39 Z1998 39),(R u96 Z3306 96),Z6512⟩,⟨(R (R Z802 u8 8) u32 32),(R u109 Z2317 109),Z3708,Z7087⟩,⟨Z1388,(R u49 Z2492 49),(R (R Z5162 u60 60) u124 124),Z7582⟩⟩,⟨⟨(R u39 (R u23 Z320 23) 39),(R (R Z1812 u97 97) u103 103),Z2991,Z6148⟩,⟨Z564,Z2146,Z3434,Z6566⟩,⟨(R u20 Z993 20),(R u45 Z2336 45),Z3793,Z7349⟩,⟨(R u20 Z1415 20),(R u113 Z2549 113),(R (R Z5294 u56 56) u120 120),(R Z7825 u44 44)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R u29 Z1506 29),(R u113 Z2605 113),(R (R (R (R Z5702 u56 56) u60 60) u120 120) u124 124)⟩,⟨Z486,(R Z1867 u68 68),(R u45 (R u29 Z3121 29) 45),Z6276⟩,⟨(R u109 (R u93 Z660 93) 109),Z2223,Z3540,Z6656⟩,⟨(R u93 Z1286 93),(R u45 Z2394 45),Z3881,(R Z7466 u80 80)⟩⟩,⟨⟨(R u4 (R u1 Z92 1) 4),(R u29 (R u23 Z1568 23) 29),(R u113 Z2713 113),(R (R Z5814 u60 60) u124 124)⟩,⟨Z509,Z1971,Z3232,Z6420⟩,⟨Z748,(R Z2291 u124 124),Z3644,(R Z6894 u44 44)⟩,⟨Z1347,Z2459,(R (R (R (R Z5051 u56 56) u60 60) u120 120) u124 124),Z7531⟩⟩,⟨⟨(R u65 Z232 65),(R Z1736 u33 33),(R (R (R Z2837 u87 87) u103 103) u120 120),(R (R Z5871 u56 56) u120 120)⟩,⟨Z545,(R u39 Z2031 39),Z3326,Z6528⟩,⟨(R (R (R Z931 u81 81) u84 84) u86 86),(R u109 Z2322 109),Z3722,Z7127⟩,⟨Z1392,(R u113 Z2507 113),(R (R Z5179 u56 56) u120 120),Z7625⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R (R Z1817 u97 97) u103 103),(R Z2996 u124 124),Z6184⟩,⟨(R u4 Z573 4),(R Z2159 u44 44),Z3455,Z6584⟩,⟨(R u20 (R u4 Z1003 4) 20),(R u109 Z2356 109),Z3830,(R Z7405 u80 80)⟩,⟨(R u96 Z1440 96),(R u113 Z2553 113),(R (R Z5308 u56 56) u120 120),(R u96 Z1440 96)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u29 Z1510 29),(R u113 Z2615 113),(R (R Z5757 u56 56) u120 120)⟩,⟨Z492,(R u45 (R u39 Z1873 39) 45),(R u109 (R u93 Z3151 93) 109),(R Z6295 u80 80)⟩,⟨Z682,Z2236,Z3575,Z6672⟩,⟨Z1307,(R u45 Z2398 45),Z3885,(R (R Z7472 u44 44) u80 80)⟩⟩,⟨⟨(R u65 Z125 65),(R u96 (R u93 Z1583 93) 96),Z2734,(R (R (R (R Z5847 u56 56) u60 60) u120 120) u124 124)⟩,⟨Z519,Z1975,Z3259,Z6436⟩,⟨(R Z773 u80 80),(R u45 Z2298 45),Z3671,(R Z6944 u80 80)⟩,⟨Z1354,Z2472,(R (R Z5069 u56 56) u120 120),Z7542⟩⟩,⟨⟨(R u72 Z275 72),Z1756,(R u113 Z2928 113),Z6072⟩,⟨Z551,(R u72 Z2071 72),Z3339,(R Z6544 u44 44)⟩,⟨(R u23 (R u20 Z941 20) 23),(R u109 Z2328 109),Z3756,Z7163⟩,⟨Z1396,(R u113 Z2515 113),(R (R Z5189 u56 56) u120 120),Z7742⟩⟩,⟨⟨Z406,(R u4 Z1825 4),Z3011,(R Z6208 u44 44)⟩,⟨(R Z588 u44 44),Z2178,Z3462,Z6608⟩,⟨(R (R (R Z1091 u81 81) u86 86) u87 87),(R u109 Z2360 109),Z3854,(R Z7417 u80 80)⟩,⟨(R (R Z1463 u84 84) u124 124),(R u113 Z2558 113),(R (R Z5613 u56 56) u120 120),(R (R Z1463 u84 84) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R u93 Z1486 93),(R u49 Z2587 49),(R (R Z5648 u56 56) u120 120)⟩,⟨Z455,(R u4 Z1837 4),Z3044,Z6232⟩,⟨(R (R Z612 u68 68) u80 80),Z2187,Z3527,(R Z6632 u44 44)⟩,⟨(R u23 Z1167 23),(R u109 Z2365 109),Z3873,(R Z7442 u80 80)⟩⟩,⟨⟨(R u65 Z69 65),(R u93 Z1533 93),(R (R Z2649 u56 56) u60 60),(R (R Z5798 u56 56) u120 120)⟩,⟨Z500,Z1937,Z3195,(R Z6344 u80 80)⟩,⟨(R Z719 u80 80),Z2272,Z3613,Z6692⟩,⟨Z1330,(R u109 Z2421 109),(R (R Z4987 u56 56) u120 120),Z7493⟩⟩,⟨⟨(R u65 Z130 65),(R u96 (R u88 Z1643 88) 96),(R (R Z2783 u86 86) u120 120),(R (R (R (R Z5857 u56 56) u60 60) u120 120) u124 124)⟩,⟨Z534,(R u39 Z1987 39),Z3267,Z6500⟩,⟨Z784,(R u109 Z2314 109),Z3680,(R Z7080 u80 80)⟩,⟨Z1360,(R Z2485 u80 80),(R (R Z5153 u56 56) u120 120),Z7554⟩⟩,⟨⟨Z291,Z1765,(R Z2970 u60 60),Z6120⟩,⟨Z561,(R u109 Z2116 109),Z3413,Z6560⟩,⟨(R (R Z988 u81 81) u87 87),(R u45 Z2333 45),Z3765,Z7283⟩,⟨Z1409,(R u49 Z2525 49),(R (R Z5254 u56 56) u120 120),Z7792⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u93 Z1495 93),(R u113 Z2602 113),(R (R Z5690 u60 60) u124 124)⟩,⟨Z475,Z1858,(R Z3049 u124 124),(R Z6267 u44 44)⟩,⟨(R u45 (R u29 Z628 29) 45),(R Z2210 u44 44),Z3536,(R Z6644 u44 44)⟩,⟨Z1254,(R u45 Z2385 45),Z3877,(R Z7455 u80 80)⟩⟩,⟨⟨Z88,(R u29 Z1565 29),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R (R Z5811 u56 56) u60 60) u120 120) u124 124)⟩,⟨Z504,Z1947,Z3209,Z6410⟩,⟨Z724,Z2283,Z3639,Z6704⟩,⟨Z1342,(R Z2456 u44 44),Z5027,Z7514⟩⟩,⟨⟨Z194,Z1712,(R u39 (R u23 Z2807 23) 39),(R (R (R (R Z5863 u56 56) u60 60) u120 120) u124 124)⟩,⟨Z542,(R u39 Z2001 39),(R (R Z3311 u120 120) u124 124),Z6516⟩,⟨(R u22 (R u20 Z894 20) 22),(R u109 Z2318 109),Z3710,Z7089⟩,⟨Z1389,(R u49 Z2496 49),(R (R Z5174 u56 56) u120 120),Z7608⟩⟩,⟨⟨(R u72 Z328 72),(R (R Z1813 u97 97) u103 103),(R Z2993 u124 124),Z6152⟩,⟨Z565,Z2156,Z3451,Z6568⟩,⟨(R u20 (R u4 Z997 4) 20),(R u45 Z2337 45),Z3794,(R Z7398 u80 80)⟩,⟨Z1416,(R u113 Z2550 113),(R (R Z5299 u56 56) u120 120),Z7835⟩⟩⟩,⟨⟨⟨Z35,(R u29 Z1507 29),(R u113 Z2612 113),(R (R Z5703 u56 56) u120 120)⟩,⟨Z488,(R Z1868 u68 68),(R u109 (R u93 Z3141 93) 109),Z6284⟩,⟨(R u109 (R u93 Z663 93) 109),Z2224,Z3542,Z6660⟩,⟨(R u93 Z1287 93),(R u45 Z2395 45),Z3882,(R Z7467 u80 80)⟩⟩,⟨⟨(R u1 Z99 1),(R u29 Z1569 29),(R u113 Z2714 113),(R (R Z5815 u60 60) u124 124)⟩,⟨Z510,Z1972,Z3234,(R Z6424 u44 44)⟩,⟨Z750,(R Z2292 u124 124),Z3647,Z6895⟩,⟨Z1348,(R Z2460 u44 44),(R (R Z5052 u56 56) u120 120),(R Z7539 u44 44)⟩⟩,⟨⟨Z244,Z1749,(R (R (R Z2838 u87 87) u103 103) u120 120),(R (R Z5872 u60 60) u124 124)⟩,⟨Z546,(R u39 Z2032 39),Z3333,Z6532⟩,⟨(R (R (R Z932 u81 81) u84 84) u86 86),(R u109 Z2323 109),Z3733,Z7158⟩,⟨Z1393,(R u113 Z2508 113),(R (R Z5180 u60 60) u124 124),Z7628⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z1818,Z2997,Z6192⟩,⟨(R u4 Z576 4),(R Z2160 u44 44),Z3456,Z6588⟩,⟨(R u20 Z1004 20),(R u109 Z2357 109),Z3843,(R Z7409 u80 80)⟩,⟨Z1442,(R u113 Z2555 113),(R (R Z5309 u56 56) u120 120),Z1442⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u96 (R u93 Z1527 93) 96),(R u113 Z2616 113),(R (R Z5775 u56 56) u120 120)⟩,⟨Z496,(R u109 Z1905 109),Z3169,(R (R Z6321 u44 44) u80 80)⟩,⟨Z694,Z2237,Z3589,Z6673⟩,⟨Z1310,(R u109 Z2409 109),Z3886,(R (R Z7473 u44 44) u80 80)⟩⟩,⟨⟨(R u65 Z126 65),(R u93 Z1591 93),(R u22 Z2754 22),(R (R Z5848 u56 56) u120 120)⟩,⟨Z522,Z1976,Z3260,Z6440⟩,⟨(R Z774 u80 80),(R u45 Z2299 45),Z3674,Z6951⟩,⟨Z1355,Z2475,(R (R Z5070 u60 60) u124 124),Z7543⟩⟩,⟨⟨(R u72 Z277 72),(R Z1759 u97 97),(R u113 Z2934 113),(R Z6076 u44 44)⟩,⟨Z555,(R u72 Z2074 72),Z3351,Z6548⟩,⟨(R (R (R Z983 u81 81) u84 84) u87 87),Z2329,Z3758,Z7165⟩,⟨Z1402,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z5190 u60 60) u124 124),Z7759⟩⟩,⟨⟨(R u1 Z408 1),(R u4 Z1828 4),Z3018,Z6212⟩,⟨Z594,Z2183,Z3463,Z6612⟩,⟨(R (R u22 (R Z1116 u21 21) 22) u24 24),(R u109 Z2361 109),Z3856,(R Z7421 u80 80)⟩,⟨(R u29 Z1475 29),Z2575,(R (R Z5622 u60 60) u124 124),(R u29 Z1475 29)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u93 Z1488 93),(R u49 Z2588 49),(R (R Z5676 u56 56) u120 120)⟩,⟨Z459,Z1849,(R Z3046 u124 124),Z6244⟩,⟨(R (R Z613 u68 68) u80 80),Z2188,Z3531,(R Z6633 u44 44)⟩,⟨(R (R u23 (R Z1169 u21 21) 23) u24 24),Z2382,Z3874,(R Z7444 u80 80)⟩⟩,⟨⟨(R u65 Z70 65),(R u93 Z1536 93),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R Z5799 u60 60) u124 124)⟩,⟨Z501,Z1943,Z3206,Z6370⟩,⟨(R Z720 u80 80),Z2273,Z3620,Z6693⟩,⟨Z1333,(R u109 Z2424 109),Z5001,(R Z7494 u44 44)⟩⟩,⟨⟨(R Z139 u68 68),(R u96 (R u88 Z1647 88) 96),(R (R Z2784 u86 86) u120 120),(R (R Z5858 u56 56) u120 120)⟩,⟨Z536,(R u39 Z1989 39),(R u96 Z3294 96),Z6504⟩,⟨Z790,(R u109 Z2315 109),Z3684,(R Z7081 u80 80)⟩,⟨Z1381,(R Z2486 u80 80),Z5158,Z7558⟩⟩,⟨⟨Z300,(R u39 Z1770 39),Z2979,Z6132⟩,⟨Z562,(R u109 Z2122 109),Z3422,Z6562⟩,⟨(R u20 Z991 20),(R u45 Z2334 45),Z3767,(R (R Z7300 u44 44) u80 80)⟩,⟨Z1412,(R u49 Z2528 49),(R (R Z5281 u56 56) u120 120),(R Z7799 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u93 Z1499 93),(R u113 Z2603 113),(R (R Z5694 u56 56) u120 120)⟩,⟨Z478,Z1861,(R Z3050 u124 124),(R Z6268 u44 44)⟩,⟨(R u45 (R u29 Z634 29) 45),(R Z2212 u44 44),Z3538,(R Z6648 u44 44)⟩,⟨(R u29 Z1255 29),(R u45 Z2386 45),Z3878,(R Z7459 u80 80)⟩⟩,⟨⟨(R u4 (R u1 Z90 1) 4),(R u29 Z1566 29),(R u49 Z2682 49),(R (R Z5812 u56 56) u120 120)⟩,⟨Z505,Z1948,Z3211,Z6412⟩,⟨Z729,Z2286,Z3641,Z6708⟩,⟨Z1343,(R Z2457 u44 44),(R (R Z5044 u60 60) u124 124),Z7516⟩⟩,⟨⟨(R u65 Z221 65),Z1723,(R (R Z2834 u103 103) u120 120),(R (R (R (R Z5869 u56 56) u60 60) u120 120) u124 124)⟩,⟨Z543,(R u39 Z2002 39),Z3318,Z6520⟩,⟨Z929,(R u109 Z2319 109),Z3716,Z7096⟩,⟨Z1390,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z5175 u60 60) u124 124),(R Z7612 u44 44)⟩⟩,⟨⟨(R u72 Z331 72),(R (R Z1814 u97 97) u103 103),(R Z2994 u124 124),Z6156⟩,⟨(R u4 Z567 4),(R Z2157 u44 44),Z3452,Z6572⟩,⟨(R u20 Z998 20),(R u45 Z2338 45),Z3799,(R Z7400 u80 80)⟩,⟨(R u20 Z1421 20),(R u113 Z2551 113),(R (R Z5300 u60 60) u124 124),Z7844⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u29 (R u22 Z1508 22) 29),(R u113 Z2613 113),(R (R Z5705 u60 60) u124 124)⟩,⟨Z489,(R Z1870 u68 68),(R u109 (R u93 Z3147 93) 109),Z6288⟩,⟨(R u109 (R u93 Z664 93) 109),Z2225,Z3543,Z6664⟩,⟨(R u93 Z1292 93),(R u45 (R u39 Z2396 39) 45),Z3883,(R (R Z7469 u44 44) u80 80)⟩⟩,⟨⟨(R u1 Z103 1),(R u96 (R u93 Z1580 93) 96),(R u113 Z2719 113),(R (R Z5839 u56 56) u120 120)⟩,⟨Z512,Z1973,Z3235,Z6428⟩,⟨(R Z771 u80 80),(R Z2293 u124 124),Z3649,Z6896⟩,⟨Z1349,(R Z2461 u44 44),(R (R Z5053 u56 56) u120 120),Z7540⟩⟩,⟨⟨Z247,Z1751,(R u49 Z2895 49),Z6052⟩,⟨Z547,(R u39 Z2035 39),Z3335,Z6536⟩,⟨(R (R Z933 u81 81) u84 84),(R u109 Z2325 109),Z3735,Z7160⟩,⟨Z1394,(R u113 Z2511 113),(R (R (R (R Z5187 u56 56) u60 60) u120 120) u124 124),Z7733⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z1821,(R Z2998 u124 124),Z6200⟩,⟨(R u4 Z579 4),(R Z2162 u44 44),Z3458,Z6592⟩,⟨(R u20 (R u4 Z1005 4) 20),(R u109 Z2358 109),Z3848,(R Z7412 u80 80)⟩,⟨(R u96 Z1445 96),(R u113 Z2556 113),(R (R Z5310 u60 60) u124 124),(R u96 Z1445 96)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u96 (R u93 Z1529 93) 96),(R u113 Z2617 113),(R (R (R (R Z5783 u56 56) u60 60) u120 120) u124 124)⟩,⟨Z497,(R u109 Z1906 109),Z3181,(R (R Z6323 u44 44) u80 80)⟩,⟨Z695,Z2238,Z3591,Z6676⟩,⟨Z1315,(R u109 Z2411 109),(R (R Z4917 u56 56) u120 120),(R Z7477 u80 80)⟩⟩,⟨⟨(R u65 Z127 65),(R u93 Z1592 93),Z2768,(R (R Z5849 u56 56) u120 120)⟩,⟨Z525,(R u39 Z1978 39),Z3261,Z6444⟩,⟨Z776,(R u45 Z2302 45),Z3675,Z7027⟩,⟨Z1356,Z2478,Z5072,Z7544⟩⟩,⟨⟨(R u72 Z284 72),(R Z1760 u97 97),Z2946,Z6084⟩,⟨Z556,Z2083,Z3352,Z6552⟩,⟨(R (R (R Z984 u81 81) u84 84) u87 87),(R u45 Z2330 45),Z3759,(R (R Z7195 u44 44) u80 80)⟩,⟨Z1406,Z2522,(R (R Z5191 u60 60) u124 124),Z7764⟩⟩,⟨⟨(R u65 Z434 65),Z1830,(R Z3023 u60 60),Z6216⟩,⟨Z595,Z2184,Z3464,Z6616⟩,⟨(R (R u22 (R Z1117 u21 21) 22) u24 24),(R u109 Z2362 109),Z3861,(R Z7436 u80 80)⟩,⟨(R u29 (R Z1483 u21 21) 29),(R u49 Z2576 49),(R (R Z5639 u56 56) u120 120),(R u29 (R Z1483 u21 21) 29)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u93 Z1490 93),(R u49 Z2589 49),(R (R Z5677 u60 60) u124 124)⟩,⟨Z471,Z1850,(R Z3047 u124 124),Z6252⟩,⟨(R (R Z616 u68 68) u80 80),Z2189,Z3533,(R Z6636 u44 44)⟩,⟨(R (R u23 (R Z1170 u21 21) 23) u24 24),(R u45 Z2383 45),Z3875,(R Z7447 u80 80)⟩⟩,⟨⟨(R u65 Z71 65),Z1553,(R (R Z2678 u84 84) u124 124),(R (R Z5803 u56 56) u120 120)⟩,⟨Z502,Z1945,Z3207,Z6372⟩,⟨(R Z721 u80 80),Z2275,Z3632,Z6696⟩,⟨Z1335,Z2435,(R (R Z5025 u56 56) u120 120),Z7495⟩⟩,⟨⟨(R u20 (R u4 Z161 4) 20),(R u96 (R u88 Z1650 88) 96),(R (R Z2786 u86 86) u120 120),(R (R Z5859 u56 56) u120 120)⟩,⟨Z539,(R u39 Z1996 39),(R u96 Z3300 96),(R Z6508 u44 44)⟩,⟨(R Z799 u8 8),(R u109 Z2316 109),Z3688,Z7084⟩,⟨Z1382,(R Z2487 u80 80),(R (R Z5161 u56 56) u120 120),Z7559⟩⟩,⟨⟨(R u39 Z315 39),(R Z1789 u33 33),Z2990,Z6140⟩,⟨Z563,Z2136,Z3427,Z6564⟩,⟨(R u20 (R u4 Z992 4) 20),(R u45 Z2335 45),Z3773,Z7312⟩,⟨Z1413,(R u49 Z2530 49),(R (R Z5282 u60 60) u124 124),Z7810⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u29 (R u22 Z1505 22) 29),(R u113 Z2604 113),(R (R Z5695 u60 60) u124 124)⟩,⟨Z481,(R Z1866 u68 68),(R u45 (R u29 Z3115 29) 45),Z6272⟩,⟨(R u109 (R u93 Z654 93) 109),Z2218,Z3539,(R Z6652 u44 44)⟩,⟨(R u93 Z1281 93),(R u45 (R u39 Z2393 39) 45),Z3880,(R Z7464 u80 80)⟩⟩,⟨⟨(R u4 (R u1 Z91 1) 4),(R u29 (R u23 Z1567 23) 29),(R u113 Z2708 113),(R (R Z5813 u56 56) u120 120)⟩,⟨Z507,Z1950,Z3216,Z6416⟩,⟨Z747,(R Z2289 u124 124),Z3642,Z6712⟩,⟨Z1344,(R Z2458 u44 44),(R (R Z5047 u56 56) u120 120),Z7523⟩⟩,⟨⟨(R u65 Z226 65),(R Z1735 u33 33),(R (R (R Z2836 u87 87) u103 103) u120 120),(R (R (R (R Z5870 u56 56) u60 60) u120 120) u124 124)⟩,⟨Z544,Z2030,Z3319,Z6524⟩,⟨(R (R (R Z930 u81 81) u84 84) u86 86),(R u109 Z2320 109),Z3719,Z7122⟩,⟨Z1391,(R u113 Z2506 113),Z5176,Z7620⟩⟩,⟨⟨(R (R Z352 u87 87) u103 103),(R Z1815 u97 97),(R Z2995 u124 124),Z6160⟩,⟨(R u4 Z570 4),(R Z2158 u44 44),Z3454,Z6580⟩,⟨(R u20 (R u4 Z999 4) 20),(R u45 Z2339 45),Z3823,(R Z7403 u80 80)⟩,⟨(R u20 Z1427 20),(R u113 Z2552 113),(R (R (R (R Z5307 u56 56) u60 60) u120 120) u124 124),Z7851⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u29 (R u22 Z1509 22) 29),(R u113 Z2614 113),(R (R Z5706 u60 60) u124 124)⟩,⟨Z491,Z1871,(R u109 (R u93 Z3150 93) 109),Z6292⟩,⟨Z671,Z2235,Z3566,Z6668⟩,⟨(R Z1304 u81 81),(R u45 (R u39 Z2397 39) 45),Z3884,(R (R Z7471 u44 44) u80 80)⟩⟩,⟨⟨(R u1 Z104 1),(R u96 (R u93 Z1582 93) 96),(R u113 Z2720 113),(R (R Z5840 u60 60) u124 124)⟩,⟨Z518,Z1974,Z3237,Z6432⟩,⟨(R Z772 u80 80),(R u45 Z2297 45),Z3651,Z6900⟩,⟨Z1353,Z2466,(R (R Z5055 u60 60) u124 124),Z7541⟩⟩,⟨⟨(R u22 Z267 22),Z1755,(R u113 Z2921 113),Z6068⟩,⟨Z550,(R u72 Z2069 72),Z3337,Z6540⟩,⟨(R (R Z934 u81 81) u86 86),(R u109 Z2326 109),Z3737,Z7162⟩,⟨Z1395,(R u113 Z2512 113),(R (R Z5188 u56 56) u120 120),Z7735⟩⟩,⟨⟨(R (R u72 (R Z401 u68 68) 72) u80 80),(R u4 Z1822 4),Z2999,Z6204⟩,⟨(R u4 Z582 4),Z2177,Z3460,Z6596⟩,⟨(R u20 (R u4 Z1009 4) 20),(R u109 Z2359 109),Z3850,(R Z7415 u80 80)⟩,⟨(R u96 Z1451 96),(R u113 Z2557 113),(R (R Z5311 u60 60) u124 124),(R u96 Z1451 96)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u96 (R u93 Z1530 93) 96),Z2626,(R (R Z5784 u56 56) u120 120)⟩,⟨Z498,Z1924,Z3182,(R Z6336 u80 80)⟩,⟨Z696,Z2269,Z3593,Z6680⟩,⟨Z1328,(R u109 Z2412 109),(R (R Z4918 u60 60) u124 124),(R Z7484 u80 80)⟩⟩,⟨⟨(R u65 Z128 65),(R u93 Z1595 93),(R Z2781 u120 120),(R (R Z5850 u60 60) u124 124)⟩,⟨Z531,(R u39 Z1983 39),Z3263,Z6448⟩,⟨Z778,(R u45 Z2312 45),Z3677,Z7047⟩,⟨Z1357,(R Z2483 u80 80),(R (R Z5123 u56 56) u120 120),Z7545⟩⟩,⟨⟨(R u72 Z286 72),(R Z1761 u97 97),Z2965,Z6088⟩,⟨Z557,(R u45 Z2084 45),Z3353,Z6554⟩,⟨(R (R (R Z985 u81 81) u84 84) u87 87),(R u45 Z2331 45),Z3762,Z7207⟩,⟨Z1407,(R u49 Z2523 49),(R (R Z5243 u56 56) u120 120),Z7770⟩⟩,⟨⟨(R u65 Z440 65),(R u4 Z1831 4),Z3025,Z6220⟩,⟨Z601,Z2185,Z3465,Z6620⟩,⟨(R (R u22 (R Z1119 u21 21) 22) u24 24),(R u109 Z2363 109),Z3866,(R (R Z7437 u44 44) u80 80)⟩,⟨(R u93 Z1484 93),(R u49 Z2577 49),(R (R Z5640 u60 60) u124 124),(R u93 Z1484 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13794 ok13794)
