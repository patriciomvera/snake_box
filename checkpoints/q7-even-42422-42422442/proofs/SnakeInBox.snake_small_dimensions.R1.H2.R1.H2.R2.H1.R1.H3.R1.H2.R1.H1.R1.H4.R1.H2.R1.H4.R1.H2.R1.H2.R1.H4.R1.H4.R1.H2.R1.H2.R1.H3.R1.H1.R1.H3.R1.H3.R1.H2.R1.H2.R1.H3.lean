import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s35963 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457325) (lf 57349) (lf 57349)) (node (lf 1400875) (lf 1335374) (lf 1400875) (lf 1400875)) (node (lf 8412634141899923931268) (lf 6715425586424339398702) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990891) (lf 8781442890692871716878) (lf 1990891) (lf 1990891))) (node (node (lf 15944059559947) (lf 3228009) (lf 15944059559947) (lf 15944059559947)) (node (lf 35737416622125) (lf 864786790262095888) (lf 35737416622125) (lf 35737416622125)) (node (lf 130306960629957) (lf 8265096208204882935862) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726059) (lf 936849888569131044) (lf 15906726059) (lf 15906726059))) (node (node (lf 99516339626117) (lf 864780749122306076) (lf 99516339626117) (lf 99516339626117)) (node (lf 34638307581975) (lf 8855247889082935050268) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003002018649834291348) (lf 16107044942) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 132507192074449) (lf 1044949475108126776) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14966579343) (lf 1135001675037114412) (lf 14966579343) (lf 14966579343)) (node (lf 12953559221) (lf 1080950779504345118) (lf 12953559221) (lf 12953559221)) (node (lf 1728715) (lf 972874286937866288) (lf 1728715) (lf 1728715)) (lf 1958079))) (node (node (node (lf 7158066364012550996100) (lf 3408193) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90671650296583557193433100) (lf 14362894422) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8486466154191170060422) (lf 7822338317239982850094) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6778560549) (lf 6493992585651732906004) (lf 6778560549) (lf 6778560549))) (node (node (lf 918820095354028164) (lf 3252619) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12953460911) (lf 918834384642424848) (lf 12953460911) (lf 12953460911)) (node (lf 100949364644899552838074382) (lf 9298077853035035983936) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057873101) (lf 936857585284857894) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 100615985488019) (lf 1134992876326379548) (lf 100615985488019) (lf 100615985488019)) (node (lf 7010591510958326464662) (lf 9298077833243826683932) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610110881943) (lf 129752774959212) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577880243) (lf 1107999870696734788) (lf 16577880243) (lf 16577880243))) (node (node (lf 1466531) (lf 864790095440904244) (lf 1466531) (lf 1466531)) (node (lf 4228309023) (lf 7822203208151649861676) (lf 4228309023) (lf 4228309023)) (node (lf 15101305037) (lf 114362498113606) (lf 15101305037) (lf 15101305037)) (lf 3293443))) (node (node (node (lf 13221666949) (lf 3391821) (lf 13221666949) (lf 13221666949)) (node (lf 8707709974640019669132) (lf 774704900767711248) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027399365) (lf 138550143057966) (lf 14027399365) (lf 14027399365)) (node (lf 7449927751) (lf 936838892513165334) (lf 7449927751) (lf 7449927751))) (node (node (lf 96217938911367) (lf 89620801110032) (lf 96217938911367) (lf 96217938911367)) (node (lf 1482805) (lf 13690830864) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 7822338331533634011208) (lf 14430134419) (lf 14430134419)) (node (lf 9298240007368016167084) (lf 7305793455477668479024) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5973155861) (lf 1008895937332641822) (lf 5973155861) (lf 5973155861)) (node (lf 105565532897460) (lf 138548935098396) (lf 105565532897460) (lf 105565532897460)) (node (lf 53332287348821) (lf 747682759824424974) (lf 53332287348821) (lf 53332287348821)) (node (lf 1135041812513980596) (lf 1071986467645800556) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10847144907794593103878) (lf 12215148598) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1441187619047702576) (lf 7527136367765052981292) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101321431) (lf 9002749775282748817420) (lf 15101321431) (lf 15101321431)) (lf 3277079))) (node (node (node (lf 11208417415) (lf 3391835) (lf 11208417415) (lf 11208417415)) (node (lf 97318524510351) (lf 86866653331472) (lf 97318524510351) (lf 97318524510351)) (node (lf 42336231399437) (lf 116560312827956) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282160193960349040712) (lf 936857584211116054) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 12013707411) (lf 123156241842192) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447573) (lf 6420241642551826022428) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311307530389) (lf 8855401037858544992332) (lf 119311307530389) (lf 119311307530389)) (node (lf 16175194287) (lf 8707836077074692112432) (lf 16175194287) (lf 16175194287))) (node (node (lf 10478164998020038606868) (lf 900814494413422636) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564827) (lf 810734799580200990) (lf 1564827) (lf 1564827)) (node (lf 761939) (lf 882795697320525860) (lf 761939) (lf 761939)) (lf 135805189939383)) (node (node (lf 12416589991) (lf 12885450816) (lf 12416589991) (lf 12416589991)) (node (lf 1630403) (lf 954857684640317484) (lf 1630403) (lf 1630403)) (node (lf 1843421) (lf 7305586271203111387150) (lf 1843421) (lf 1843421)) (lf 3490079)))) (node (node (node (node (lf 1204357) (lf 3522863) (lf 1204357) (lf 1204357)) (node (lf 15772000427) (lf 138546787237955) (lf 15772000427) (lf 15772000427)) (node (lf 47834058006599) (lf 819750794927980590) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990819) (lf 8781532962685419290638) (lf 1990819) (lf 1990819))) (node (node (lf 24740957921293) (lf 3162479) (lf 24740957921293) (lf 24740957921293)) (node (lf 62126769446959) (lf 963865983540641808) (lf 62126769446959) (lf 62126769446959)) (node (lf 8707854109071898132676) (lf 117659958689846) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1071986469458493610) (lf 972891879727890468) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 810733704834072708) (lf 918820090991370268) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 93696104730989123407855638) (lf 100066027552796) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426915254295) (lf 123159530176596) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507057856721) (lf 1107999869891428408) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 15101075615) (lf 918841538044854318) (lf 15101075615) (lf 15101075615)) (node (lf 12685058221) (lf 116558836432926) (lf 12685058221) (lf 12685058221)) (node (lf 1810525) (lf 1098975076504469552) (lf 1810525) (lf 1810525)) (lf 2072801))) (node (node (node (lf 4630618117) (lf 3522881) (lf 4630618117) (lf 4630618117)) (node (lf 97318390292621) (lf 15033983072) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729259987013) (lf 1008901980485697582) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241445) (lf 936845489448812564) (lf 15638241445) (lf 15638241445))) (node (node (lf 918828892453707908) (lf 3219847) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16174686381) (lf 12214255632) (lf 16174686381) (lf 16174686381)) (node (lf 132506252353737) (lf 1135012667535769664) (lf 132506252353737) (lf 132506252353737)) (node (lf 130307900154029) (lf 1098992669428711462) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 118208171532423) (lf 878296495940796446) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076653869361651826838) (lf 10469621788) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164807) (lf 747682759690207244) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329415221) (lf 1071971073811923014) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10773348927598900822020) (lf 963869287243235380) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953575583) (lf 9297942734051098345516) (lf 12953575583) (lf 12953575583)) (node (lf 14832803997) (lf 129756331991148) (lf 14832803997) (lf 14832803997)) (lf 3416479))) (node (node (node (lf 2617368583) (lf 3359055) (lf 2617368583) (lf 2617368583)) (node (lf 61026184060967) (lf 918820090991050768) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107668971721) (lf 8855301945472603127860) (lf 128107668971721) (lf 128107668971721)) (node (lf 6912794663) (lf 7305703369191469744150) (lf 6912794663) (lf 6912794663))) (node (node (lf 95668115988618) (lf 107213926793232) (lf 95668115988618) (lf 95668115988618)) (node (lf 64325255864357) (lf 138546787237904) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135158341) (lf 116561655005256) (lf 64327135158341) (lf 64327135158341)) (node (lf 9298240007367613317292) (lf 936857585955946544) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 153937533927446) (lf 10940039198) (lf 153937533927446) (lf 153937533927446)) (node (lf 1007677) (lf 7895981169550786134046) (lf 1007677) (lf 1007677)) (node (lf 6510288981) (lf 114359612325902) (lf 6510288981) (lf 6510288981)) (node (lf 2023543) (lf 8781713147352444665944) (lf 2023543) (lf 2023543))) (node (node (lf 11745419399) (lf 918841539252813888) (lf 11745419399) (lf 11745419399)) (node (lf 12953575601) (lf 8855301941074556616748) (lf 12953575601) (lf 12953575601)) (node (lf 14967038111) (lf 936845488911941644) (lf 14967038111) (lf 14967038111)) (lf 3473689))) (node (node (node (lf 1646725) (lf 3408225) (lf 1646725) (lf 1646725)) (node (lf 96218744414351) (lf 783720896249823248) (lf 96218744414351) (lf 96218744414351)) (node (lf 12249124504285601153036) (lf 131953475846196) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1621357445551800392) (lf 9002983967960930648086) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 14161436819) (lf 1335312) (lf 14161436819) (lf 14161436819)) (node (lf 134702322458773) (lf 7895981168451274506268) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704738771141) (lf 9298167931624653324364) (lf 134704738771141) (lf 134704738771141)) (node (lf 1974385) (lf 9003074054247129382960) (lf 1974385) (lf 1974385))) (node (node (lf 14832345237) (lf 94568939372588) (lf 14832345237) (lf 14832345237)) (node (lf 855787295240175770) (lf 9297969747952281223198) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 778323) (lf 1062939682415673380) (lf 778323) (lf 778323)) (lf 14020088513050675347548)) (node (node (lf 15637880999) (lf 13422362691) (lf 15637880999) (lf 15637880999)) (node (lf 97926681115943860034904130) (lf 1135001672419491884) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 942181) (lf 6493992582353198022670) (lf 942181) (lf 942181)) (lf 3227941)))) (node (node (node (node (lf 1204359) (lf 3424565) (lf 1204359) (lf 1204359)) (node (lf 8633859947400709554314) (lf 14228414548) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 98531217821732469624815622) (lf 9297978763947629002798) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315726437) (lf 972891878251495438) (lf 7315726437) (lf 7315726437))) (node (node (lf 95118293049483) (lf 3375473) (lf 95118293049483) (lf 95118293049483)) (node (lf 62125695672337) (lf 1135002771930857488) (lf 62125695672337) (lf 62125695672337)) (node (lf 8707854107422429315212) (lf 131953610063926) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722662957) (lf 1098992669294493732) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 954862087519248516) (lf 954852741669879836) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 135802102669463) (lf 105563585773596) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038939215151174) (lf 138552693194836) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16174948529) (lf 9002983986652628320312) (lf 16174948529) (lf 16174948529))) (node (node (lf 123158188507292) (lf 963877534318641198) (lf 123158188507292) (lf 123158188507292)) (node (lf 16980091053) (lf 9298167906335885885470) (lf 16980091053) (lf 16980091053)) (node (lf 6510321693) (lf 891820488761327684) (lf 6510321693) (lf 6510321693)) (lf 1843393))) (node (node (node (lf 1155205) (lf 3293509) (lf 1155205) (lf 1155205)) (node (lf 103915728511117) (lf 16107462768) (lf 103915728511117) (lf 103915728511117)) (node (lf 128106595147973) (lf 7896161322331974303790) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547845) (lf 7305739396888977145876) (lf 16443547845) (lf 16443547845))) (node (node (lf 25840603766799) (lf 3441021) (lf 25840603766799) (lf 25840603766799)) (node (lf 3691421747) (lf 1008911876090232848) (lf 3691421747) (lf 3691421747)) (node (lf 131956429430984) (lf 8265105220901695832128) (lf 131956429430984) (lf 131956429430984)) (node (lf 139104396091597) (lf 7305739412282139934768) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 963857191810515078) (lf 819741998096760862) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3825655861) (lf 9298113862040845713436) (lf 3825655861) (lf 3825655861)) (node (lf 135804116066455) (lf 114359612309516) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664576213) (lf 9076897071433748742214) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12148056197) (lf 13087703092) (lf 12148056197) (lf 12148056197)) (node (lf 1564855) (lf 8855247897879028072492) (lf 1564855) (lf 1564855)) (node (lf 9298167940976408625308) (lf 1071986464089030764) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3547567))) (node (node (node (lf 4765048839) (lf 3391829) (lf 4765048839) (lf 4765048839)) (node (lf 61027123585063) (lf 1080949679992307728) (lf 61027123585063) (lf 61027123585063)) (node (lf 8560262142083443769540) (lf 8265060178308352278580) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577847527) (lf 9076590800270807924758) (lf 16577847527) (lf 16577847527))) (node (node (lf 1225005488064806924) (lf 105564055535632) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 93091568025198314593337380) (lf 14362001424) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327403610133) (lf 131954818023496) (lf 64327403610133) (lf 64327403610133)) (node (lf 61030076637231) (lf 9076689893756261417008) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 253979) (lf 1134993975838007326) (lf 253979) (lf 253979)) (node (lf 1007679) (lf 6641611579735509680158) (lf 1007679) (lf 1007679)) (node (lf 123709622509781) (lf 891797948303196180) (lf 123709622509781) (lf 123709622509781)) (lf 13798700558169410289718)) (node (node (lf 100617059360903) (lf 963875879145463872) (lf 100617059360903) (lf 100617059360903)) (node (lf 1581241) (lf 7822320301741961707564) (lf 1581241) (lf 1581241)) (node (lf 1585320401457348696) (lf 9076590794773249785868) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3440925))) (node (node (node (lf 9597722763) (lf 3514795) (lf 9597722763) (lf 9597722763)) (node (lf 131404458745999) (lf 900814488306286608) (lf 131404458745999) (lf 131404458745999)) (node (lf 130305886871749) (lf 105565330604086) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175145189) (lf 6789194542823244169252) (lf 16175145189) (lf 16175145189))) (node (node (lf 3557007381) (lf 138546787147792) (lf 3557007381) (lf 3557007381)) (node (lf 9002839869819446395028) (lf 7822203199355556839452) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510330671253) (lf 1008922871206674510) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129722695729) (lf 7969876246530466807864) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1302559) (lf 1008900885470511148) (lf 1302559) (lf 1302559)) (node (lf 4362575901) (lf 105563719991326) (lf 4362575901) (lf 4362575901)) (node (lf 104576584825608356753915930) (lf 1062940781927301158) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 114852565098911132447113276)) (node (node (lf 1515685) (lf 1080976068271767619) (lf 1515685) (lf 1515685)) (node (lf 97926681115943859833552900) (lf 9298113870836938735660) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925349) (lf 8560036925811680657422) (lf 1925349) (lf 1925349)) (lf 3162407)))) (node (node (node (node (lf 1335435) (lf 3359035) (lf 1335435) (lf 1335435)) (node (lf 26941055082509) (lf 1135023667417153620) (lf 26941055082509) (lf 26941055082509)) (node (lf 127008023044231) (lf 8855301942174068244526) (lf 127008023044231) (lf 127008023044231)) (node (lf 7315693637) (lf 1098992667818098702) (lf 7315693637) (lf 7315693637))) (node (node (lf 112710479093893) (lf 3539313) (lf 112710479093893) (lf 112710479093893)) (node (lf 11216124835161333661712) (lf 1080962874132037648) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 12322920488879339946054) (lf 918839882334961728) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 68726792429645) (lf 7969786164642314584102) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 5838725143) (lf 10940022812) (lf 5838725143) (lf 5838725143)) (node (lf 105015642742935) (lf 7822338307344378200092) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215052822) (lf 131956428636256) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577896691) (lf 1044949475913433156) (lf 16577896691) (lf 16577896691))) (node (node (lf 319523) (lf 11677491246) (lf 319523) (lf 319523)) (node (lf 4362592311) (lf 6715398563727063498796) (lf 4362592311) (lf 4362592311)) (node (lf 8389369933) (lf 972885279906660420) (lf 8389369933) (lf 8389369933)) (lf 16175079617))) (node (node (node (lf 10000375941) (lf 3293511) (lf 10000375941) (lf 10000375941)) (node (lf 6936768500368374268044) (lf 16912769148) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14564270279) (lf 8855446057362144362542) (lf 14564270279) (lf 14564270279)) (node (lf 7449944167) (lf 9002893894868871446548) (lf 7449944167) (lf 7449944167))) (node (node (lf 43433863667727) (lf 3383707) (lf 43433863667727) (lf 43433863667727)) (node (lf 12282388627) (lf 963880277192015888) (lf 12282388627) (lf 12282388627)) (node (lf 14430150867) (lf 123158187999296) (lf 14430150867) (lf 14430150867)) (node (lf 139104127590573) (lf 8707691961886615994416) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7896026205551422750854) (lf 918841536971112478) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115288719541) (lf 123155772080156) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076770979996205891734) (lf 1071941932861472780) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139104664461493) (lf 1098997070293794904) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 125906229436549) (lf 954863182198366262) (lf 125906229436549) (lf 125906229436549)) (node (lf 1581121) (lf 7822239236948668891180) (lf 1581121) (lf 1581121)) (node (lf 6510338079) (lf 6493929530858903093260) (lf 6510338079) (lf 6510338079)) (lf 3408145))) (node (node (node (lf 1630343) (lf 3424599) (lf 1630343) (lf 1630343)) (node (lf 91277957880799342247591950) (lf 783713199668314128) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 13758980235) (lf 1080962874132250676) (lf 13758980235) (lf 13758980235)) (node (lf 16577781927) (lf 8560117995003019984918) (lf 16577781927) (lf 16577781927))) (node (node (lf 149536802742284) (lf 112163272884240) (lf 149536802742284) (lf 149536802742284)) (node (lf 134702591025331) (lf 1135039055815114768) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762089264516544363790356) (lf 13690847308) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16175194347) (lf 1071971072335527984) (lf 16175194347) (lf 16175194347))) (node (node (lf 1269899) (lf 810742501865848876) (lf 1269899) (lf 1269899)) (node (lf 1548459) (lf 8264925058224903012382) (lf 1548459) (lf 1548459)) (node (lf 123159866687700) (lf 1071941933398343700) (lf 123159866687700) (lf 123159866687700)) (lf 135805995245751)) (node (node (lf 11879637157) (lf 1080969474624847936) (lf 11879637157) (lf 11879637157)) (node (lf 581699) (lf 7896125292435443646508) (lf 581699) (lf 581699)) (node (lf 193520556802136) (lf 972891878117277708) (lf 193520556802136) (lf 193520556802136)) (lf 3359007))) (node (node (node (lf 13624270987) (lf 3228003) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959783715651726) (lf 1080958476085461008) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306155323589) (lf 112162400469046) (lf 130306155323589) (lf 130306155323589)) (node (lf 1925227) (lf 7969786163542802956324) (lf 1925227) (lf 1925227))) (node (node (lf 46732801187861) (lf 878296495806578716) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772698647) (lf 95667980976156) (lf 31339772698647) (lf 31339772698647)) (node (lf 8117540287063797563540) (lf 1080981565829988430) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192107241) (lf 8560181064089500958776) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10551960982613777399822) (lf 11543085091) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8389107765) (lf 7896125284738862252062) (lf 8389107765) (lf 8389107765)) (node (lf 1810587) (lf 828759096714264624) (lf 1810587) (lf 1810587)) (lf 2023663)) (node (node (lf 15637881009) (lf 13691805772) (lf 15637881009) (lf 15637881009)) (node (lf 125908377215173) (lf 123156845821996) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925351) (lf 936845489046159374) (lf 1925351) (lf 1925351)) (lf 3309863))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522861) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3154485291) (lf 639043) (lf 3154485291) (lf 3154485291)) (node (lf 8412670170696942895236) (lf 7896017207143898185774) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925315) (lf 936849887092736014) (lf 1925315) (lf 1925315))) (node (node (lf 24740957888523) (lf 3309929) (lf 24740957888523) (lf 24740957888523)) (node (lf 26941189365777) (lf 918829986595848208) (lf 26941189365777) (lf 26941189365777)) (node (lf 121509793800333) (lf 116560447045686) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943819) (lf 8707691955289546227748) (lf 16040943819) (lf 16040943819))) (node (node (lf 117108525670533) (lf 878307490923020316) (lf 117108525670533) (lf 117108525670533)) (node (lf 65424633159703) (lf 98966515908636) (lf 65424633159703) (lf 65424633159703)) (node (lf 1761367) (lf 1135039055815114830) (lf 1761367) (lf 1761367)) (node (lf 16175194321) (lf 1062963873617641528) (lf 16175194321) (lf 16175194321))) (node (node (lf 8191210140077751713934) (lf 1135014320024813612) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559213) (lf 10603839518) (lf 12953559213) (lf 12953559213)) (node (lf 1728667) (lf 1044931880975925296) (lf 1728667) (lf 1728667)) (lf 16577847519))) (node (node (node (lf 1089541) (lf 3440961) (lf 1089541) (lf 1089541)) (node (lf 90673421238059478307651620) (lf 1135024766928781398) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1035945575395639430) (lf 7896125293534955274286) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906709733) (lf 936838892378947604) (lf 15906709733) (lf 15906709733))) (node (node (lf 918828891447050372) (lf 3342711) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16174686383) (lf 100060793061392) (lf 16174686383) (lf 16174686383)) (node (lf 123709085556937) (lf 1008911876090347584) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507057873069) (lf 972891879862108198) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 118208171532435) (lf 1135014318951071772) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651925158) (lf 954848888547295260) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415303) (lf 698136016963354636) (lf 135804250415303) (lf 135804250415303)) (node (lf 16309182643) (lf 972891882009591878) (lf 16309182643) (lf 16309182643))) (node (node (lf 1351717) (lf 954862087988478004) (lf 1351717) (lf 1351717)) (node (lf 4228243487) (lf 7895990184446622285868) (lf 4228243487) (lf 4228243487)) (node (lf 15101304989) (lf 1062958374113345606) (lf 15101304989) (lf 15101304989)) (lf 3318163))) (node (node (node (lf 13221798021) (lf 3457357) (lf 13221798021) (lf 13221798021)) (node (lf 8707709976289488437388) (lf 783712100156669968) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107668906181) (lf 8264961099116549947444) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449927719) (lf 6494001593950499291158) (lf 7449927719) (lf 7449927719))) (node (node (lf 783713206178758790) (lf 86865915133968) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 29140480991253) (lf 1135019264605519888) (lf 29140480991253) (lf 29140480991253)) (node (lf 16309182611) (lf 112163608428616) (lf 16309182611) (lf 16309182611)) (node (lf 8855504637150434525356) (lf 936856486444302384) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 153935386165268) (lf 1008913529518686238) (lf 153935386165268) (lf 153935386165268)) (node (lf 516157) (lf 6420241643651337650206) (lf 516157) (lf 516157)) (node (lf 5973401685) (lf 792718756098211854) (lf 5973401685) (lf 5973401685)) (node (lf 1135041812513849524) (lf 1099008065410072684) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10847144912192639614982) (lf 12214362166) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1441187619047669808) (lf 864785691690139692) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1843423) (lf 6494001588452941152268) (lf 1843423) (lf 1843423)) (lf 3375385))) (node (node (node (lf 13355901063) (lf 3440987) (lf 13355901063) (lf 13355901063)) (node (lf 131403519221931) (lf 1080950779503951888) (lf 131403519221931) (lf 131403519221931)) (node (lf 59928551661581) (lf 117659824472116) (lf 59928551661581) (lf 59928551661581)) (node (lf 1621357445551800420) (lf 9002902903167637831702) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 14161191059) (lf 123151745310736) (lf 14161191059) (lf 14161191059)) (node (lf 134702859493557) (lf 6641602571436743295004) (lf 134702859493557) (lf 134702859493557)) (node (lf 134704470319301) (lf 117661435084876) (lf 134704470319301) (lf 134704470319301)) (node (lf 16040943791) (lf 8781623053369664536624) (lf 16040943791) (lf 16040943791))) (node (node (lf 10478164998020038606860) (lf 900827139401121836) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1466539) (lf 8264952079822667284510) (lf 1466539) (lf 1466539)) (node (lf 761931) (lf 114360215437339) (lf 761931) (lf 761931)) (lf 1112522164304265398)) (node (node (lf 1450151) (lf 13087801408) (lf 1450151) (lf 1450151)) (node (lf 1663171) (lf 963864884029276204) (lf 1663171) (lf 1663171)) (node (lf 15101272273) (lf 936831195394785294) (lf 15101272273) (lf 15101272273)) (lf 3522847)))) (node (node (node (node (lf 1335429) (lf 3178801) (lf 1335429) (lf 1335429)) (node (lf 11745452171) (lf 138551552344142) (lf 11745452171) (lf 11745452171)) (node (lf 56630151012359) (lf 7822239238048180518958) (lf 56630151012359) (lf 56630151012359)) (node (lf 1597603) (lf 936857583674245134) (lf 1597603) (lf 1597603))) (node (node (lf 42333143965709) (lf 3244399) (lf 42333143965709) (lf 42333143965709)) (node (lf 62125695688721) (lf 1008901980485435408) (lf 62125695688721) (lf 62125695688721)) (node (lf 8117504253868195217548) (lf 8855446061760190873654) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941613) (lf 1044949473765949476) (lf 1941613) (lf 1941613))) (node (node (lf 954848892909928580) (lf 918841536836894748) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802102669491) (lf 9297978754052024352796) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426781003847) (lf 9298167936022699835476) (lf 65426781003847) (lf 65426781003847)) (node (lf 16175177937) (lf 8560262128882793775160) (lf 16175177937) (lf 16175177937))) (node (node (lf 15101075613) (lf 95668451000366) (lf 15101075613) (lf 15101075613)) (node (lf 12685058205) (lf 8855401012569777553438) (lf 12685058205) (lf 12685058205)) (node (lf 6510321749) (lf 1107982275759226928) (lf 6510321749) (lf 6510321749)) (lf 2072769))) (node (node (node (lf 2483200005) (lf 3547567) (lf 2483200005) (lf 2483200005)) (node (lf 95119232770189) (lf 1135030262339436640) (lf 95119232770189) (lf 95119232770189)) (node (lf 57730333745223) (lf 1080959575597367342) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443613413) (lf 7969786154746709934100) (lf 16443613413) (lf 16443613413))) (node (node (lf 1171471) (lf 3375485) (lf 1171471) (lf 1171471)) (node (lf 16174817457) (lf 1135007169977434128) (lf 16174817457) (lf 16174817457)) (node (lf 123159329734856) (lf 8265096213702441074752) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104396091621) (lf 1107999868683468838) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 118209782210711) (lf 783715955963707422) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653868811560468630) (lf 1134992876326469660) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 118211661586583) (lf 792718755963994124) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329300533) (lf 1098992671576195142) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 12148121765) (lf 1008905279020490804) (lf 12148121765) (lf 12148121765)) (node (lf 1581247) (lf 7527082324569524437036) (lf 1581247) (lf 1581247)) (node (lf 16980353229) (lf 130855843618926) (lf 16980353229) (lf 16980353229)) (lf 3449251))) (node (node (node (lf 4764852231) (lf 3408207) (lf 4764852231) (lf 4764852231)) (node (lf 61026184060943) (lf 85767141687312) (lf 61026184060943) (lf 61026184060943)) (node (lf 14564335817) (lf 105565196386356) (lf 14564335817) (lf 14564335817)) (node (lf 16040927463) (lf 936845489583030294) (lf 16040927463) (lf 16040927463))) (node (node (lf 95668115988614) (lf 95668450738192) (lf 95668115988614) (lf 95668115988614)) (node (lf 64325255864341) (lf 1080980466318344208) (lf 64325255864341) (lf 64325255864341)) (node (lf 46734814781461) (lf 117661166649416) (lf 46734814781461) (lf 46734814781461)) (node (lf 1957999) (lf 7969885249331675054128) (lf 1957999) (lf 1957999))) (node (node (lf 153937533927444) (lf 10603749406) (lf 153937533927444) (lf 153937533927444)) (node (lf 516147) (lf 8855211861385427648542) (lf 516147) (lf 516147)) (node (lf 5973385289) (lf 1062934733740933134) (lf 5973385289) (lf 5973385289)) (node (lf 1684411689229664342) (lf 9076897081329353392216) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 15503581351) (lf 105564055650368) (lf 15503581351) (lf 15503581351)) (node (lf 1581247) (lf 105564659515436) (lf 1581247) (lf 1581247)) (node (lf 1826975) (lf 7969786150348663422988) (lf 1826975) (lf 1826975)) (lf 3522841))) (node (node (node (lf 13422870660) (lf 3440993) (lf 13422870660) (lf 13422870660)) (node (lf 131403384971431) (lf 810742494416699408) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912724082885) (lf 138550545711156) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175145191) (lf 9076897045045469675542) (lf 16175145191) (lf 16175145191))) (node (node (lf 7748434236364146507923) (lf 548880) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 6936804533563976614036) (lf 8264916049926136627228) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311307415701) (lf 131955086458956) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856946281) (lf 9076897059339120836656) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12684861581) (lf 107213927071788) (lf 12684861581) (lf 12684861581)) (node (lf 1548349) (lf 7896026205547059920926) (lf 1548349) (lf 1548349)) (node (lf 778315) (lf 1071946881670430756) (lf 778315) (lf 778315)) (lf 14020088513050675347516)) (node (node (lf 1908903) (lf 13423370312) (lf 1908903) (lf 1908903)) (node (lf 97926090784102505085681668) (lf 7896161321232462676012) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 942183) (lf 936838891976294414) (lf 942183) (lf 942183)) (lf 3260709)))) (node (node (node (node (lf 1335431) (lf 3359031) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 14227767363) (lf 1417261) (lf 1417261)) (node (lf 98531217821735768159698950) (lf 7527136368864564609070) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852597349) (lf 1044949472289554446) (lf 7852597349) (lf 7852597349))) (node (node (lf 112710479093899) (lf 3408241) (lf 112710479093899) (lf 112710479093899)) (node (lf 62126769446929) (lf 864790088797028368) (lf 62126769446929) (lf 62126769446929)) (node (lf 8707854109071898083468) (lf 138550679928886) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727060930637) (lf 1107999868549251108) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1237015) (lf 1008892084880957468) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 7822320292945868685340) (lf 100617327796375) (lf 100617327796375)) (node (lf 103366625961301253300994070) (lf 123159664394326) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8892402629997261095088) (lf 9076770962947600744504) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 15033958558) (lf 1008901984982138926) (lf 15033958558) (lf 15033958558)) (node (lf 16980091037) (lf 131951999451166) (lf 16980091037) (lf 16980091037)) (node (lf 6241820749) (lf 114362363895876) (lf 6241820749) (lf 6241820749)) (lf 16980517089))) (node (node (node (lf 1220741) (lf 3342661) (lf 1220741) (lf 1220741)) (node (lf 130304812916909) (lf 16107044931) (lf 130304812916909) (lf 130304812916909)) (node (lf 13490512069) (lf 116559910174766) (lf 13490512069) (lf 13490512069)) (node (lf 16443547813) (lf 936849887495389204) (lf 16443547813) (lf 16443547813))) (node (node (lf 43432789811215) (lf 3473789) (lf 43432789811215) (lf 43432789811215)) (node (lf 12282405043) (lf 1080969471201902608) (lf 12282405043) (lf 12282405043)) (node (lf 1080987069898653896) (lf 8855401031261475225664) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 139104396091565) (lf 936849889374437424) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 963870386419851410) (lf 864780749256523806) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362543159) (lf 8855401011470265925660) (lf 4362543159) (lf 4362543159)) (node (lf 9076798002144061571270) (lf 972862741059141644) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104664576181) (lf 1044953874765250648) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 15369412773) (lf 864791194952532022) (lf 15369412773) (lf 15369412773)) (node (lf 12819226783) (lf 98967589650476) (lf 12819226783) (lf 12819226783)) (node (lf 1826911) (lf 1099008061853302892) (lf 1826911) (lf 1826911)) (lf 3383707))) (node (node (node (lf 1171591) (lf 3424597) (lf 1171591) (lf 1171591)) (node (lf 61026049777679) (lf 10469212176) (lf 61026049777679) (lf 61026049777679)) (node (lf 1663051) (lf 112162266251316) (lf 1663051) (lf 1663051)) (node (lf 16040911047) (lf 7305739397988488773654) (lf 16040911047) (lf 16040911047))) (node (node (lf 149534722342924) (lf 109962102112272) (lf 149534722342924) (lf 149534722342924)) (node (lf 93091568025198314593337364) (lf 15033171984) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51132995510293) (lf 138551887888456) (lf 51132995510293) (lf 51132995510293)) (node (lf 61029808201775) (lf 972891880533196848) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 1286299) (lf 1135014319085289502) (lf 1286299) (lf 1286299)) (node (lf 94905178124558540946620442) (lf 7084333437505344225310) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 119311441764553) (lf 114359612375060) (lf 119311441764553) (lf 119311441764553)) (lf 1684411688424226870)) (node (node (lf 127005875364007) (lf 1008911880586788928) (lf 127005875364007) (lf 127005875364007)) (node (lf 1581233) (lf 109962706092076) (lf 1581233) (lf 1581233)) (node (lf 1585320401457348696) (lf 936849886958518284) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3473693))) (node (node (node (lf 11476770955) (lf 3539297) (lf 11476770955) (lf 11476770955)) (node (lf 7010555477762724118670) (lf 918828887084204048) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 112713566560397) (lf 109963377180726) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638241481) (lf 7231916400593078714404) (lf 15638241481) (lf 15638241481))) (node (node (lf 5704491029) (lf 138551552344080) (lf 5704491029) (lf 5704491029)) (node (lf 9002857884217955877012) (lf 7895990175650529263644) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134705007206549) (lf 1080980466318344270) (lf 134705007206549) (lf 134705007206549)) (node (lf 1657386792662171696) (lf 8560172056890246201400) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 10551816850382935736334) (lf 1008913530458210348) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8389140541) (lf 7896107270340352737310) (lf 8389140541) (lf 8389140541)) (node (lf 1827037) (lf 1071947981182058534) (lf 1827037) (lf 1827037)) (lf 16980549869)) (node (node (lf 15637880997) (lf 1080976073842098252) (lf 15637880997) (lf 15637880997)) (node (lf 117111747322053) (lf 8855401020266358947884) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990885) (lf 6789194530728616263694) (lf 1990885) (lf 1990885)) (lf 3211559)))) (node (node (node (node (lf 1597579) (lf 3391803) (lf 1597579) (lf 1597579)) (node (lf 59926672416805) (lf 1080981569252753494) (lf 59926672416805) (lf 59926672416805)) (node (lf 1035945575462789314) (lf 105564793733166) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7315693605) (lf 1107999867072856078) (lf 7315693605) (lf 7315693605))) (node (node (lf 112711552835717) (lf 3277173) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702701) (lf 12080021520) (lf 11879702701) (lf 11879702701)) (node (lf 12322848423038629232654) (lf 8265060184905422045248) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 68726792233005) (lf 9076590809066900946982) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5838921751) (lf 10469531676) (lf 5838921751) (lf 5838921751)) (node (lf 135802505322663) (lf 7896125283639350624284) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804250415315) (lf 9298240000213807661152) (lf 135804250415315) (lf 135804250415315)) (node (lf 16443662547) (lf 1062963874422947908) (lf 16443662547) (lf 16443662547))) (node (node (lf 1351843) (lf 13087653934) (lf 1351843) (lf 1351843)) (node (lf 4362592303) (lf 7084333445201925619756) (lf 4362592303) (lf 4362592303)) (node (lf 6241755165) (lf 1044942876092203076) (lf 6241755165) (lf 6241755165)) (lf 138554573062336))) (node (node (node (lf 11074117765) (lf 3342663) (lf 11074117765) (lf 11074117765)) (node (lf 8707709976289488486564) (lf 16912449603) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15638012103) (lf 123156980039726) (lf 15638012103) (lf 15638012103)) (node (lf 7986815079) (lf 972891878654148628) (lf 7986815079) (lf 7986815079))) (node (node (lf 81604190059559036492267526) (lf 109962102112323) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 16308953267) (lf 13422362640) (lf 16308953267) (lf 16308953267)) (node (lf 16309199059) (lf 9298167925027583557696) (lf 16309199059) (lf 16309199059)) (node (lf 130307497500845) (lf 8781478938181588418608) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3825393685) (lf 89620801503262) (lf 3825393685) (lf 3825393685)) (node (lf 12416639157) (lf 9298167905236374257692) (lf 12416639157) (lf 12416639157)) (node (lf 9076798002144061472918) (lf 1098963530625744908) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664330421) (lf 1108004269548552280) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 8412526040113556504708) (lf 1008906383028650038) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11806208975238779568176) (lf 8264961094718503436332) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6376054863) (lf 936831195260567564) (lf 6376054863) (lf 6376054863)) (lf 3457297))) (node (node (node (lf 10134610055) (lf 3539287) (lf 10134610055) (lf 10134610055)) (node (lf 91277957943850287122169870) (lf 810734797835190288) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15772246155) (lf 12080234548) (lf 15772246155) (lf 15772246155)) (node (lf 15503777959) (lf 8781478923887937257494) (lf 15503777959) (lf 15503777959))) (node (node (lf 1204243) (lf 10939383824) (lf 1204243) (lf 1204243)) (node (lf 99517816152213) (lf 16912449552) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726248130400632852) (lf 8265096220299510841420) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192090799) (lf 1098992670099800112) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1286173) (lf 819749701120606252) (lf 1286173) (lf 1286173)) (node (lf 1548443) (lf 8855220868584682405918) (lf 1548443) (lf 1548443)) (node (lf 123159866687688) (lf 792718756635082774) (lf 123159866687688) (lf 123159866687688)) (lf 16577781975)) (node (node (lf 12416508069) (lf 1080971125838446656) (lf 12416508069) (lf 12416508069)) (node (lf 614467) (lf 8265060173910305767468) (lf 614467) (lf 614467)) (node (lf 15101321433) (lf 1062963870664851468) (lf 15101321433) (lf 15101321433)) (lf 3408159))) (node (node (node (lf 13624500363) (lf 3342691) (lf 13624500363) (lf 13624500363)) (node (lf 8781505959783715618958) (lf 11543085072) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306960662733) (lf 1008906378532208694) (lf 130306960662733) (lf 130306960662733)) (node (lf 7449976939) (lf 8560081973902582349860) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516339626131) (lf 783715955829489692) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424767508519) (lf 7527082315773431414812) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002018649834406036) (lf 14362001486) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16175194349) (lf 9002902921859335503928) (lf 16175194349) (lf 16175194349))) (node (node (lf 10671546511) (lf 11544059948) (lf 10671546511) (lf 10671546511)) (node (lf 4094009373) (lf 8855355976573503766558) (lf 4094009373) (lf 4094009373)) (node (lf 1827027) (lf 882802294390292528) (lf 1827027) (lf 1827027)) (lf 2023647)) (node (node (lf 1908913) (lf 1135019269370642508) (lf 1908913) (lf 1908913)) (node (lf 117111478853765) (lf 9298167914032467279916) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990887) (lf 7969786151448175050766) (lf 1990887) (lf 1990887)) (lf 3326247))))) (node (node (node (node (node (lf 1106053) (lf 3359023) (lf 1106053) (lf 1106053)) (node (lf 11745468587) (lf 1597518) (lf 11745468587) (lf 11745468587)) (node (lf 8412670172895966150788) (lf 98967723868206) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925283) (lf 7969822180245194080270) (lf 1925283) (lf 1925283))) (node (node (lf 15944059559941) (lf 3342697) (lf 15944059559941) (lf 15944059559941)) (node (lf 62125695688749) (lf 95662746484752) (lf 62125695688749) (lf 62125695688749)) (node (lf 130305886822541) (lf 9298113876334496874550) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943787) (lf 936856485638996004) (lf 16040943787) (lf 16040943787))) (node (node (lf 117110136348821) (lf 900809546141335580) (lf 117110136348821) (lf 117110136348821)) (node (lf 93694038668630720082395158) (lf 9297969746852769595420) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426915254343) (lf 16912449614) (lf 65426915254343) (lf 65426915254343)) (node (lf 16175194289) (lf 1071971072872398904) (lf 16175194289) (lf 16175194289))) (node (node (lf 12953313437) (lf 878301994572759086) (lf 12953313437) (lf 12953313437)) (node (lf 12953559197) (lf 1134993975838097438) (lf 12953559197) (lf 12953559197)) (node (lf 1663131) (lf 1062946279485440048) (lf 1663131) (lf 1663131)) (lf 135255903944894))) (node (node (node (lf 1409392645) (lf 3473729) (lf 1409392645) (lf 1409392645)) (node (lf 90673421238059478307651596) (lf 15033720928) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1646665) (lf 112161863598126) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 9002749779680795328532) (lf 16443580645) (lf 16443580645))) (node (node (lf 918828892453707914) (lf 3449251) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 132504104607919) (lf 954863182198259728) (lf 132504104607919) (lf 132504104607919)) (node (lf 132505178579145) (lf 1080969471202017344) (lf 132505178579145) (lf 132505178579145)) (node (lf 139104127639757) (lf 1062963872409681958) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 118209782145171) (lf 774708756708950046) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925142) (lf 963856087936253980) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441649815) (lf 698139315498287116) (lf 119311441649815) (lf 119311441649815)) (node (lf 1108019665060905138) (lf 1044949476047650886) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 10773348927599370608674) (lf 954862082686738484) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12953575607) (lf 8264925065921484406828) (lf 12953575607) (lf 12953575607)) (node (lf 14832804045) (lf 118761215713368) (lf 14832804045) (lf 14832804045)) (lf 3326211))) (node (node (node (lf 1105927) (lf 3490125) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 810733698323546128) (lf 1433647) (lf 1433647)) (node (lf 14564270277) (lf 100067638165556) (lf 14564270277) (lf 14564270277)) (node (lf 7986798663) (lf 936839992024809494) (lf 7986798663) (lf 7986798663))) (node (node (lf 86871016292486) (lf 107212987154448) (lf 86871016292486) (lf 86871016292486)) (node (lf 64324987412517) (lf 116553870327824) (lf 64324987412517) (lf 64324987412517)) (node (lf 8929188018558074372242) (lf 963880277192065096) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298240007368015970476) (lf 7969876242132420296752) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 153937533648916) (lf 1080953531370700830) (lf 153937533648916) (lf 153937533648916)) (node (lf 499755) (lf 7084324430306089467934) (lf 499755) (lf 499755)) (node (lf 6510288983) (lf 882790748645785614) (lf 6510288983) (lf 6510288983)) (node (lf 1103514964915290292) (lf 8707908156658962727000) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 88859811120685952352403462) (lf 13087719478) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1441187618913452080) (lf 7896071249239915102252) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15101321375) (lf 6789194529629104635916) (lf 15101321375) (lf 15101321375)) (lf 3408153))) (node (node (node (lf 13356032135) (lf 3318163) (lf 13356032135) (lf 13356032135)) (node (lf 105015240155303) (lf 10603446288) (lf 105015240155303) (lf 105015240155303)) (node (lf 12249124504285601153092) (lf 123157382692916) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 13282160193960349040712) (lf 972891878788366358) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 12013723795) (lf 131952334995472) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025301) (lf 6715389547731715719196) (lf 134702591025301) (lf 134702591025301)) (node (lf 117112149942421) (lf 8855446073854818779212) (lf 117112149942421) (lf 117112149942421)) (node (lf 16040911023) (lf 9002983982254581809200) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537312397) (lf 918828892922937388) (lf 10537312397) (lf 10537312397)) (node (lf 1466523) (lf 8855247890182446678046) (lf 1466523) (lf 1466523)) (node (lf 1007709) (lf 114360216412196) (lf 1007709) (lf 1007709)) (lf 1024123)) (node (node (lf 15637815463) (lf 1135012670153392192) (lf 15637815463) (lf 15637815463)) (node (lf 1728707) (lf 1080958476085739564) (lf 1728707) (lf 1728707)) (node (lf 1843417) (lf 7969669057857863204878) (lf 1843417) (lf 1843417)) (lf 3178789)))) (node (node (node (node (lf 1597573) (lf 3244337) (lf 1597573) (lf 1597573)) (node (lf 15772016811) (lf 1008922877850550356) (lf 15772016811) (lf 15772016811)) (node (lf 98530627489893313900199942) (lf 8264961095818015064110) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8929278100447367282850) (lf 7969885230639977381902) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42334217707533) (lf 3285391) (lf 42334217707533) (lf 42334217707533)) (node (lf 35737416605713) (lf 1080959575597105168) (lf 35737416605713) (lf 35737416605713)) (node (lf 8707800064226900869260) (lf 123157516910646) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727060930667) (lf 1062963872275464228) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 954862087519248530) (lf 85767142006812) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 135802505339063) (lf 7527136358968959959068) (lf 135802505339063) (lf 135802505339063)) (node (lf 47834326425623) (lf 131955623329876) (lf 47834326425623) (lf 47834326425623)) (node (lf 16175177905) (lf 8707836081472738623544) (lf 16175177905) (lf 16175177905))) (node (node (lf 12886196380) (lf 107214061289518) (lf 12886196380) (lf 12886196380)) (node (lf 16980091061) (lf 117658348077086) (lf 16980091061) (lf 16980091061)) (node (lf 6510321741) (lf 114361558589496) (lf 6510321741) (lf 6510321741)) (lf 1974497))) (node (node (node (lf 4630683653) (lf 3178821) (lf 4630683653) (lf 4630683653)) (node (lf 130303739125925) (lf 1135030259721961539) (lf 130303739125925) (lf 130303739125925)) (node (lf 57730333745221) (lf 11677581358) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676933) (lf 8707655917696434176020) (lf 15906676933) (lf 15906676933))) (node (node (lf 25839664226311) (lf 3391869) (lf 25839664226311) (lf 25839664226311)) (node (lf 1080969475564880044) (lf 918839882200645648) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 131955422757064) (lf 116561118134336) (lf 131955422757064) (lf 131955422757064)) (node (lf 132507057823949) (lf 8781623047872106397734) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 118209782145159) (lf 878297595452440606) (lf 118209782145159) (lf 118209782145159)) (node (lf 1515577) (lf 8265096193911231774748) (lf 1515577) (lf 1515577)) (node (lf 135804116164759) (lf 882790748511567884) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329169461) (lf 1107999870830952518) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 11611185285) (lf 12080930868) (lf 11611185285) (lf 11611185285)) (node (lf 12819292335) (lf 7822230229749414133804) (lf 12819292335) (lf 12819292335)) (node (lf 14832738461) (lf 1062968269717995608) (lf 14832738461) (lf 14832738461)) (lf 3482023))) (node (node (node (lf 2617434119) (lf 3457359) (lf 2617434119) (lf 2617434119)) (node (lf 25841409253391) (lf 954848888546885648) (lf 25841409253391) (lf 25841409253391)) (node (lf 15638077641) (lf 109963242962996) (lf 15638077641) (lf 15638077641)) (node (lf 16577798375) (lf 7969786155846221561878) (lf 16577798375) (lf 16577798375))) (node (node (lf 783713206178758790) (lf 107214061027344) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64324987297813) (lf 14227767312) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610181) (lf 123158724870216) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129856897103) (lf 8560181059691454447664) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1269787) (lf 13087522846) (lf 1269787) (lf 1269787)) (node (lf 516139) (lf 94568603549726) (lf 516139) (lf 516139)) (node (lf 6510288969) (lf 1071941932995690510) (lf 6510288969) (lf 6510288969)) (lf 1684411689229664310)) (node (node (lf 12282290311) (lf 105558351306816) (lf 12282290311) (lf 12282290311)) (node (lf 1581245) (lf 9298023798844391161900) (lf 1581245) (lf 1581245)) (node (lf 1843297) (lf 8707655913298387664908) (lf 1843297) (lf 1843297)) (lf 3375389))) (node (node (node (lf 1138699) (lf 3473761) (lf 1138699) (lf 1138699)) (node (lf 131403384971407) (lf 819749693805658128) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306155323595) (lf 7527136373262611120182) (lf 130306155323595) (lf 130306155323595)) (node (lf 15638257865) (lf 6494001601647080685604) (lf 15638257865) (lf 15638257865))) (node (node (lf 1220629) (lf 1597456) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759972) (lf 94568469331996) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704738771093) (lf 138552156323916) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129856946225) (lf 7305793459875714990136) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14832345229) (lf 954870334929666092) (lf 14832345229) (lf 14832345229)) (node (lf 4362575925) (lf 8264961087021922041886) (lf 4362575925) (lf 4362575925)) (node (lf 1007711) (lf 792724804284579878) (lf 1007711) (lf 1007711)) (lf 14020088513050675216444)) (node (node (lf 12416589989) (lf 954875284275494988) (lf 12416589989) (lf 12416589989)) (node (lf 97926681079912863791333380) (lf 8265096202707324796972) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 106994141370981130044981282) (lf 6494001589552452780046) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309861)))) (node (node (node (node (lf 1597575) (lf 3424567) (lf 1597575) (lf 1597575)) (node (lf 24741897609229) (lf 14228676692) (lf 24741897609229) (lf 24741897609229)) (node (lf 127008023060679) (lf 864786791201767470) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047258181) (lf 1062963870799069198) (lf 7047258181) (lf 7047258181))) (node (node (lf 112711552835723) (lf 3457393) (lf 112711552835723) (lf 112711552835723)) (node (lf 11216124835161333678124) (lf 98961281417232) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 43435743043599) (lf 8265042170506912530496) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727060930605) (lf 6789194543922755797030) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 2080563219) (lf 1080949679992627228) (lf 2080563219) (lf 2080563219)) (node (lf 135801968418983) (lf 109961632350236) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511432038939215151126) (lf 131955757547606) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1990771) (lf 936857587298123844) (lf 1990771) (lf 1990771))) (node (node (lf 15033958556) (lf 1008913530592428078) (lf 15033958556) (lf 15033958556)) (node (lf 9298023808193998979228) (lf 9298239963929923944478) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8389369941) (lf 972885277557686299) (lf 8389369941) (lf 8389369941)) (lf 16980517057))) (node (node (node (lf 1351813) (lf 3162439) (lf 1351813) (lf 1351813)) (node (lf 130304812884133) (lf 16107724912) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107132035271) (lf 8855401021365870575662) (lf 128107132035271) (lf 128107132035271)) (node (lf 15369543845) (lf 9002839851673342902292) (lf 15369543845) (lf 15369543845))) (node (node (lf 43433863553039) (lf 3506557) (lf 43433863553039) (lf 43433863553039)) (node (lf 12148170899) (lf 12885426192) (lf 12148170899) (lf 12148170899)) (node (lf 1728595) (lf 117660629778496) (lf 1728595) (lf 1728595)) (node (lf 132507057627309) (lf 7969822198936891752496) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 963870385950048390) (lf 900809546275553310) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362543157) (lf 117658213859356) (lf 4362543157) (lf 4362543157)) (node (lf 8191327264458147414166) (lf 1044920335097200652) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 134706483601589) (lf 1062968273274765400) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 99517413499013) (lf 864791188510081078) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564847) (lf 9297969755648862617644) (lf 1564847) (lf 1564847)) (node (lf 6510338135) (lf 936826797213990924) (lf 6510338135) (lf 6510338135)) (lf 3244303))) (node (node (node (lf 1237127) (lf 3359063) (lf 1237127) (lf 1237127)) (node (lf 91276186993368266130636814) (lf 1134992876326060048) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5302231115) (lf 963869282075787316) (lf 5302231115) (lf 5302231115)) (node (lf 16040911015) (lf 936849887629606934) (lf 16040911015) (lf 16040911015))) (node (node (lf 1225005488064806924) (lf 109964249595920) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 101716973740197) (lf 1135030259721961488) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327135043605) (lf 963882476215320652) (lf 64327135043605) (lf 64327135043605)) (node (lf 13503521126143666995246) (lf 1044949474571255856) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1302683) (lf 783720904101576748) (lf 1302683) (lf 1302683)) (node (lf 1564861) (lf 7822203200455068467230) (lf 1564861) (lf 1564861)) (node (lf 123709622509769) (lf 972862741596012564) (lf 123709622509769) (lf 123709622509769)) (lf 16577880279)) (node (node (lf 127005338427527) (lf 1008911876090257472) (lf 127005338427527) (lf 127005338427527)) (node (lf 1597507) (lf 918828887218683948) (lf 1597507) (lf 1597507)) (node (lf 193520556818524) (lf 8707691942095406694412) (lf 193520556818524) (lf 193520556818524)) (lf 3490077))) (node (node (node (lf 13624254603) (lf 3162467) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715651750) (lf 94563234840592) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130305886871693) (lf 7896125297933001785398) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175145161) (lf 7305703376888051138596) (lf 16175145161) (lf 16175145161))) (node (node (lf 5704687637) (lf 711654507528044572) (lf 5704687637) (lf 5704687637)) (node (lf 9002857885867424645268) (lf 8264925057125391384604) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470204565) (lf 14227767374) (lf 134704470204565) (lf 134704470204565)) (node (lf 1657386792662138928) (lf 936857586492817464) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10551960965571011592206) (lf 1080958479508570156) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4094074925) (lf 109961766567966) (lf 4094074925) (lf 4094074925)) (node (lf 1810643) (lf 828759092217905179) (lf 1810643) (lf 1810643)) (lf 16980484317)) (node (node (lf 1908901) (lf 13691543628) (lf 1908901) (lf 1908901)) (node (lf 125907840344261) (lf 117659287601196) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876163) (lf 7231916388498450808846) (lf 1876163) (lf 1876163)) (lf 3227943)))) (node (node (node (node (lf 1335443) (lf 3350935) (lf 1335443) (lf 1335443)) (node (lf 59926672416781) (lf 14362632278) (lf 59926672416781) (lf 59926672416781)) (node (lf 963880284776317062) (lf 9298023799943902789678) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7852564549) (lf 9076770939857856561166) (lf 7852564549) (lf 7852564549))) (node (node (lf 112711552966797) (lf 3309941) (lf 112711552966797) (lf 112711552966797)) (node (lf 106114751783085) (lf 1135006070465789968) (lf 106114751783085) (lf 106114751783085)) (node (lf 12322920488879339945998) (lf 8855355995265201438784) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 110016382146554406048989228) (lf 936849888703348774) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 47832447049751) (lf 13087506460) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802505322647) (lf 8855355975473992138780) (lf 135802505322647) (lf 135802505322647)) (node (lf 119311441748119) (lf 138553498501216) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443662515) (lf 1071971073677705284) (lf 16443662515) (lf 16443662515))) (node (node (lf 1368227) (lf 1135002774548742190) (lf 1368227) (lf 1368227)) (node (lf 4362592287) (lf 7527055302971760164908) (lf 4362592287) (lf 4362592287)) (node (lf 8389369885) (lf 1062957274601717828) (lf 8389369885) (lf 8389369885)) (lf 3187075))) (node (node (node (lf 13221601413) (lf 3375433) (lf 13221601413) (lf 13221601413)) (node (lf 8707655931444491223180) (lf 16913031292) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 119311039013061) (lf 9298167915131978907694) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047274567) (lf 9002983966861419020308) (lf 7047274567) (lf 7047274567))) (node (node (lf 81605370723237347941498886) (lf 116561319460899) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 16308920467) (lf 112155421147152) (lf 16308920467) (lf 16308920467)) (node (lf 14295916691) (lf 131954281152576) (lf 14295916691) (lf 14295916691)) (node (lf 139104127393965) (lf 9002839867066505691184) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5972877333) (lf 107212987547678) (lf 5972877333) (lf 5972877333)) (node (lf 12953526455) (lf 131951865233436) (lf 12953526455) (lf 12953526455)) (node (lf 9076798001593970114710) (lf 698139315632504846) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 134705544077493) (lf 1062977069367787624) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1368103) (lf 1008913531129298998) (lf 1368103) (lf 1368103)) (node (lf 11806208975238779568176) (lf 100067101294636) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6376054815) (lf 6789140486433576091660) (lf 6376054815) (lf 6376054815)) (lf 3490065))) (node (node (node (lf 11208351879) (lf 3211609) (lf 11208351879) (lf 11208351879)) (node (lf 91277957943850287122137102) (lf 864777994168942608) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1053954476615417994) (lf 1135006070466002996) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9076870068535266164902) (lf 9002839852772854530070) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1543675923) (lf 5235040272) (lf 1543675923) (lf 1543675923)) (node (lf 134702322573477) (lf 86871887822876) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762974726246480931749908) (lf 116561923440716) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16175194343) (lf 1107999869354557488) (lf 16175194343) (lf 16175194343))) (node (node (lf 10478020865789331144716) (lf 864785697394393132) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564851) (lf 95668115193886) (lf 1564851) (lf 1564851)) (node (lf 123159866671304) (lf 1062934734277804054) (lf 123159866671304) (lf 123159866671304)) (lf 16577781943)) (node (node (lf 1368229) (lf 12885426211) (lf 1368229) (lf 1368229)) (node (lf 680003) (lf 112161729380396) (lf 680003) (lf 680003)) (node (lf 1843423) (lf 1071971069919608844) (lf 1843423) (lf 1843423)) (lf 3440927))) (node (node (node (lf 7453250302387237781643) (lf 3178857) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 1135001672419213328) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510062301325) (lf 12214452278) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040960235) (lf 9002803831672416895012) (lf 16040960235) (lf 16040960235))) (node (node (lf 117108525670547) (lf 878297595318222876) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424767508503) (lf 810733700068573212) (lf 65424767508503) (lf 65424767508503)) (node (lf 9002984002601856041108) (lf 15033172046) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192107185) (lf 9076689898154307928120) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12819095703) (lf 11543273516) (lf 12819095703) (lf 12819095703)) (node (lf 8389107757) (lf 112160789856286) (lf 8389107757) (lf 8389107757)) (node (lf 1827019) (lf 891809493645049904) (lf 1827019) (lf 1827019)) (lf 2023615)) (node (node (lf 1908921) (lf 116561319460942) (lf 1908921) (lf 1908921)) (node (lf 125908377247941) (lf 131952938975276) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892547) (lf 8560081961807954444302) (lf 1892547) (lf 1892547)) (lf 3375405))))) (node (node (node (node (node (lf 1138821) (lf 3506479) (lf 1138821) (lf 1138821)) (node (lf 11611234443) (lf 138549404860494) (lf 11611234443) (lf 11611234443)) (node (lf 1630279) (lf 7527091332868290822190) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 936856484162600974) (lf 1990851) (lf 1990851))) (node (node (lf 24740152582149) (lf 3244397) (lf 24740152582149) (lf 24740152582149)) (node (lf 35737416622097) (lf 954858784151683088) (lf 35737416622097) (lf 35737416622097)) (node (lf 130306960629901) (lf 8265105215404137693238) (lf 130306960629901) (lf 130306960629901)) (node (lf 15772246187) (lf 936857585150640164) (lf 15772246187) (lf 15772246187))) (node (node (lf 117110136283269) (lf 900827138327379996) (lf 117110136283269) (lf 117110136283269)) (node (lf 93696104730989123407855654) (lf 819740899323330588) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106488855) (lf 117661971955796) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175177961) (lf 1098992670636671032) (lf 16175177961) (lf 16175177961))) (node (node (lf 15100797085) (lf 864786796906020910) (lf 15100797085) (lf 15100797085)) (node (lf 16980123837) (lf 7896161313535881281566) (lf 16980123837) (lf 16980123837)) (node (lf 999920077649821850) (lf 1071953478740197424) (lf 999920077649821850) (lf 999920077649821850)) (lf 2072817))) (node (node (node (lf 2483134469) (lf 3506497) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292645) (lf 15033172035) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933166964805) (lf 963865983540903982) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241477) (lf 6789194534027151147028) (lf 15638241477) (lf 15638241477))) (node (node (lf 7527046286980775231620) (lf 3187075) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12953460909) (lf 1080963973643681808) (lf 12953460909) (lf 12953460909)) (node (lf 132506252353741) (lf 12885540928) (lf 132506252353741) (lf 132506252353741)) (node (lf 139104127639725) (lf 1071971071664439334) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 100615985488007) (lf 774706001822973982) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076626847213796245654) (lf 1008892084881047580) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415255) (lf 738675560435449868) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007157) (lf 1062963874557165638) (lf 2007157) (lf 2007157))) (node (node (lf 10773348923200854310916) (lf 954870335466537012) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953575599) (lf 95669054717996) (lf 12953575599) (lf 12953575599)) (node (lf 16980353237) (lf 127557308735592) (lf 16980353237) (lf 16980353237)) (lf 3350935))) (node (node (node (lf 1543626759) (lf 3539277) (lf 1543626759) (lf 1543626759)) (node (lf 26941189316623) (lf 864776894657298448) (lf 26941189316623) (lf 26941189316623)) (node (lf 15638012101) (lf 8265006135112823734324) (lf 15638012101) (lf 15638012101)) (node (lf 7986798631) (lf 6789194535126662774806) (lf 7986798631) (lf 7986798631))) (node (node (lf 95667109314694) (lf 94568939094032) (lf 95667109314694) (lf 95667109314694)) (node (lf 31339638464533) (lf 638992) (lf 31339638464533) (lf 31339638464533)) (node (lf 1744981) (lf 13422411848) (lf 1744981) (lf 1744981)) (node (lf 9298226494919463764140) (lf 8560172052492199690288) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1261056277933637652) (lf 1080971123556745246) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 499739) (lf 7527046288075924013086) (lf 499739) (lf 499739)) (node (lf 5973401673) (lf 114358738968590) (lf 5973401673) (lf 5973401673)) (node (lf 1135041811574325428) (lf 8781695132953935151192) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 12282355879) (lf 1135007172595253302) (lf 12282355879) (lf 12282355879)) (node (lf 12953575609) (lf 8265006130714777223212) (lf 12953575609) (lf 12953575609)) (node (lf 1827031) (lf 7305703363693911605260) (lf 1827031) (lf 1827031)) (lf 3424537))) (node (node (node (lf 1646727) (lf 3375457) (lf 1646727) (lf 1646727)) (node (lf 131403519221903) (lf 1134993975837704208) (lf 131403519221903) (lf 131403519221903)) (node (lf 12249052438445024641036) (lf 9298167918430513791028) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1621353597059760200) (lf 1107999867609726998) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 14161207443) (lf 131948912074768) (lf 14161207443) (lf 14161207443)) (node (lf 103915996881045) (lf 7527046286976412385308) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510599237781) (lf 123158993305676) (lf 121510599237781) (lf 121510599237781)) (node (lf 1080995317913796782) (lf 9076770958549554233392) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12684861589) (lf 918841537910636588) (lf 12684861589) (lf 12684861589)) (node (lf 1400987) (lf 98966650126366) (lf 1400987) (lf 1400987)) (node (lf 761883) (lf 114360216150052) (lf 761883) (lf 761883)) (lf 2072701)) (node (node (lf 1515687) (lf 13423108168) (lf 1515687) (lf 1515687)) (node (lf 1613893) (lf 11543363628) (lf 1613893) (lf 1613893)) (node (lf 1843409) (lf 9076473702282449567758) (lf 1843409) (lf 1843409)) (lf 3195173)))) (node (node (node (node (lf 1138823) (lf 3391797) (lf 1138823) (lf 1138823)) (node (lf 15771984011) (lf 1080980471888609364) (lf 15771984011) (lf 15771984011)) (node (lf 98531217785703672605851654) (lf 100067235512366) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876069) (lf 9076689875064563744782) (lf 1876069) (lf 1876069))) (node (node (lf 42334217805837) (lf 3342703) (lf 42334217805837) (lf 42334217805837)) (node (lf 62126769446957) (lf 11677319184) (lf 62126769446957) (lf 62126769446957)) (node (lf 8707854109071898132620) (lf 9298167919530025418806) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68726792478797) (lf 1071971071530221604) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 954862087049461892) (lf 107212853329948) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101717107859607) (lf 8265006121918684200988) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426780905495) (lf 9298239993616737894484) (lf 65426780905495) (lf 65426780905495)) (node (lf 16175145169) (lf 8781623057767711047736) (lf 16175145169) (lf 16175145169))) (node (node (lf 15033680028) (lf 954858789453594670) (lf 15033680028) (lf 15033680028)) (node (lf 12684992669) (lf 123155906297886) (lf 12684992669) (lf 12684992669)) (node (lf 8389402717) (lf 1062950677531951160) (lf 8389402717) (lf 8389402717)) (lf 1974465))) (node (node (node (lf 4630814725) (lf 3195205) (lf 4630814725) (lf 4630814725)) (node (lf 130303739125901) (lf 1135030264486920288) (lf 130303739125901) (lf 130303739125901)) (node (lf 1477229061188665412) (lf 1135002771931119662) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 15906676901) (lf 9002803822876323872788) (lf 15906676901) (lf 15906676901))) (node (node (lf 43431850270727) (lf 3416479) (lf 43431850270727) (lf 43431850270727)) (node (lf 1466419) (lf 105558351282192) (lf 1466419) (lf 1466419)) (node (lf 131956429430988) (lf 9298113881832055013440) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507057823917) (lf 7231952435987167510576) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 819742003734659206) (lf 819744752982736926) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35737953558581) (lf 116558702215196) (lf 35737953558581) (lf 35737953558581)) (node (lf 122609976533143) (lf 891797947766325260) (lf 122609976533143) (lf 122609976533143)) (node (lf 13724904574675183108148) (lf 9002983994349209714758) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 15369347237) (lf 12080144436) (lf 15369347237) (lf 15369347237)) (node (lf 12819292319) (lf 8264952087519248678956) (lf 12819292319) (lf 12819292319)) (node (lf 16980353181) (lf 1062977065811017832) (lf 16980353181) (lf 16980353181)) (lf 3514795))) (node (node (node (lf 4764917767) (lf 3539279) (lf 4764917767) (lf 4764917767)) (node (lf 61026049810471) (lf 1008892084880637968) (lf 61026049810471) (lf 61026049810471)) (node (lf 15638143177) (lf 7896125296833490157620) (lf 15638143177) (lf 15638143177)) (node (lf 15638257863) (lf 8707655918795945803798) (lf 15638257863) (lf 15638257863))) (node (node (lf 26939175854093) (lf 98966985670672) (lf 26939175854093) (lf 26939175854093)) (node (lf 93089501971846011145191444) (lf 1135023662652096528) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 48933972254741) (lf 9298167929425630068808) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856700463) (lf 8707755012281399296048) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 237595) (lf 1134996726899245086) (lf 237595) (lf 237595)) (node (lf 516123) (lf 9297933719155262193694) (lf 516123) (lf 516123)) (node (lf 12691792317210438565960) (lf 792718756500865044) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 1684411689229533238)) (node (node (lf 15503646887) (lf 954868679756505152) (lf 15503646887) (lf 15503646887)) (node (lf 12953526449) (lf 7527172396562072010796) (lf 12953526449) (lf 12953526449)) (node (lf 1585320401457348696) (lf 9002803818478277361676) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3391773))) (node (node (node (lf 1006739467) (lf 3490145) (lf 1006739467) (lf 1006739467)) (node (lf 131403384938639) (lf 864785690750451728) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724082829) (lf 8265006136212335362102) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789388489) (lf 936839992964333604) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 29139004465171) (lf 138549404860432) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857885867424759956) (lf 9297933718055750565916) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134705007206597) (lf 963886874261880910) (lf 134705007206597) (lf 134705007206597)) (node (lf 62129856913457) (lf 936856486981173304) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 8117414155484147122316) (lf 963864889196724268) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362575917) (lf 100066161770526) (lf 4362575917) (lf 4362575917)) (node (lf 680011) (lf 114360350629926) (lf 680011) (lf 680011)) (lf 14020088513050138345532)) (node (node (lf 1450149) (lf 1008918479804039244) (lf 1450149) (lf 1450149)) (node (lf 97926681115941660810297348) (lf 116559775957036) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892581) (lf 936839991487938574) (lf 1892581) (lf 1892581)) (lf 3326245)))) (node (node (node (node (lf 1204363) (lf 3178809) (lf 1204363) (lf 1204363)) (node (lf 59926403964965) (lf 1135023665269669972) (lf 59926403964965) (lf 59926403964965)) (node (lf 118210990497927) (lf 8265006131814288850990) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047258149) (lf 1071971070053826574) (lf 7047258149) (lf 7047258149))) (node (node (lf 95118293049477) (lf 3482023) (lf 95118293049477) (lf 95118293049477)) (node (lf 11216124826914795126800) (lf 954862082686615568) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 61028197523471) (lf 109964048269376) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129722466349) (lf 936845490656772134) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 3691241495) (lf 1080971123422527516) (lf 3691241495) (lf 3691241495)) (node (lf 135801968418967) (lf 918820091125661724) (lf 135801968418967) (lf 135801968418967)) (node (lf 103367511405016791359471638) (lf 138552827412566) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986913395) (lf 972891881875374148) (lf 7986913395) (lf 7986913395))) (node (node (lf 303139) (lf 11678277678) (lf 303139) (lf 303139)) (node (lf 1564735) (lf 138549069316126) (lf 1564735) (lf 1564735)) (node (lf 6241820701) (lf 972885282054144068) (lf 6241820701) (lf 6241820701)) (lf 16980385985))) (node (node (node (lf 1613957) (lf 3211591) (lf 1613957) (lf 1613957)) (node (lf 130303739076749) (lf 1135039060579942512) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027399367) (lf 117659421818926) (lf 14027399367) (lf 14027399367)) (node (lf 9003074085041038983332) (lf 9076626827968315326484) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 43433863536647) (lf 3539325) (lf 43433863536647) (lf 43433863536647)) (node (lf 16308936883) (lf 1135012667535654928) (lf 16308936883) (lf 16308936883)) (node (lf 5839167571) (lf 8855446067257749012544) (lf 5839167571) (lf 5839167571)) (node (lf 139104127590605) (lf 8560118009296671146032) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 963870386419851398) (lf 918821190502998046) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1405158271937331252) (lf 8855446047466539712540) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 9076798002144061571222) (lf 1062934733606715404) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664461525) (lf 1071975472529522776) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 125906229502117) (lf 100066497511478) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564831) (lf 819749695416352812) (lf 1564831) (lf 1564831)) (node (lf 6510338127) (lf 6493920523659648335884) (lf 6510338127) (lf 6510338127)) (lf 3375377))) (node (node (node (lf 1368199) (lf 3408215) (lf 1368199) (lf 1368199)) (node (lf 91277957943850287122169894) (lf 774706000279355408) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15772262603) (lf 1008905279020580916) (lf 15772262603) (lf 15772262603)) (node (lf 16577781959) (lf 7969822184643240591382) (lf 16577781959) (lf 16577781959))) (node (node (lf 149536802742286) (lf 112155286855696) (lf 149536802742286) (lf 149536802742286)) (node (lf 101716973740181) (lf 16107044880) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974726248130400632900) (lf 1080976068271784012) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 110620845065368920025317422) (lf 1062963873080770608) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1269907) (lf 878297596391964716) (lf 1269907) (lf 1269907)) (node (lf 1548467) (lf 7895990176750040891422) (lf 1548467) (lf 1548467)) (node (lf 123709622493385) (lf 1062934734143586324) (lf 123709622493385) (lf 123709622493385)) (lf 16577880247)) (node (node (lf 8486322024707295297670) (lf 1008913531800387648) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 565315) (lf 7822338316140471222316) (lf 565315) (lf 565315)) (node (lf 193520556818520) (lf 936857583540027404) (lf 193520556818520) (lf 193520556818520)) (lf 3522845))) (node (node (node (lf 11476787339) (lf 3195235) (lf 11476787339) (lf 11476787339)) (node (lf 8781442908838841073806) (lf 1008900880973791248) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121510062301381) (lf 8265060179407863906358) (lf 121510062301381) (lf 121510062301381)) (node (lf 1080992019110461640) (lf 936845490522554404) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 29139004465157) (lf 774708756574732316) (lf 29139004465157) (lf 29139004465157)) (node (lf 1499191) (lf 8855220867485170778140) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406084) (lf 1135023662652096590) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1657386792527921200) (lf 7969885253729721565240) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 10551960982613777399830) (lf 1080971124496269356) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4094074909) (lf 918821190637289502) (lf 4094074909) (lf 4094074909)) (node (lf 1810635) (lf 828759098861748272) (lf 1810635) (lf 1810635)) (lf 1139544861982818492)) (node (node (lf 1515697) (lf 13690830915) (lf 1515697) (lf 1515697)) (node (lf 112713432342661) (lf 8855446056262632734764) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876131) (lf 7305703364793423233038) (lf 1876131) (lf 1876131)) (lf 3260711)))) (node (node (node (node (lf 1597587) (lf 3375425) (lf 1597587) (lf 1597587)) (node (lf 59926403915789) (lf 14362001475) (lf 59926403915789) (lf 59926403915789)) (node (lf 1035937878814244998) (lf 109962840309806) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7852564517) (lf 6789077440436839301140) (lf 7852564517) (lf 7852564517))) (node (node (lf 774704907278172292) (lf 3162487) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 132503030849709) (lf 864791188308672528) (lf 132503030849709) (lf 132503030849709)) (node (lf 12322920488879339913230) (lf 112163071557696) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104396091627) (lf 936856485773213734) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 84023517546408279781031942) (lf 1134996726765027356) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135801968320663) (lf 112160655638556) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804653084887) (lf 138554572243056) (lf 135804653084887) (lf 135804653084887)) (node (lf 16577880275) (lf 1098992671441977412) (lf 16577880275) (lf 16577880275))) (node (node (lf 1400995) (lf 819754099167117364) (lf 1400995) (lf 1400995)) (node (lf 4228309039) (lf 783720898397323308) (lf 4228309039) (lf 4228309039)) (node (lf 15101305045) (lf 1071964473856475204) (lf 15101305045) (lf 15101305045)) (lf 3195139))) (node (node (node (lf 11074183301) (lf 3539273) (lf 11074183301) (lf 11074183301)) (node (lf 8707709976289488486540) (lf 711654505045000208) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128107132035269) (lf 131953073193006) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047274535) (lf 6493992586751244533782) (lf 7047274535) (lf 7047274535))) (node (node (lf 96217938911371) (lf 89620666875920) (lf 96217938911371) (lf 96217938911371)) (node (lf 8929043885775664726162) (lf 1080976068271767568) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309215443) (lf 138551351017536) (lf 16309215443) (lf 16309215443)) (node (lf 9298240007368016167116) (lf 9076626843361478115376) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5973155863) (lf 954849988058832926) (lf 5973155863) (lf 5973155863)) (node (lf 12953526453) (lf 9298239962830412316700) (lf 12953526453) (lf 12953526453)) (node (lf 1777753) (lf 738675560569667598) (lf 1777753) (lf 1777753)) (node (lf 1135041812513980628) (lf 1071984268622545000) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10847144912193109418018) (lf 1080963977066709046) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1441187619047702584) (lf 9297978762848117375020) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6375989279) (lf 936838891842076684) (lf 6375989279) (lf 6375989279)) (lf 3522833))) (node (node (node (lf 13355835527) (lf 3359067) (lf 13355835527) (lf 13355835527)) (node (lf 97318524510375) (lf 918821190502694928) (lf 97318524510375) (lf 97318524510375)) (node (lf 1679437) (lf 8265096207105371308084) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 9076626829067826954262) (lf 1908841) (lf 1908841))) (node (node (lf 10134659219) (lf 116561319460880) (lf 10134659219) (lf 10134659219)) (node (lf 134702322573461) (lf 9297870667660967264284) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311307530437) (lf 9298113888429124780108) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507192058031) (lf 8560262124484747264048) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10478164980977407000588) (lf 878307491996762156) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564843) (lf 9297942726354516951070) (lf 1564843) (lf 1564843)) (node (lf 778333) (lf 792723704772952100) (lf 778333) (lf 778333)) (lf 16577650871)) (node (node (lf 15637733541) (lf 12886237248) (lf 15637733541) (lf 15637733541)) (node (lf 1614019) (lf 9298077842039919706156) (lf 1614019) (lf 1614019)) (node (lf 15101305049) (lf 936830095883141134) (lf 15101305049) (lf 15101305049)) (lf 3473695))) (node (node (node (lf 1155085) (lf 3211625) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 819750793317302288) (lf 1450033) (lf 1450033)) (node (lf 130306155323533) (lf 1135007169977630774) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726091) (lf 9076590807967389319204) (lf 15906726091) (lf 15906726091))) (node (node (lf 117110136283283) (lf 810737553593761820) (lf 117110136283283) (lf 117110136283283)) (node (lf 30239992635415) (lf 8264952078723155656732) (lf 30239992635415) (lf 30239992635415)) (node (lf 9003002017000365523092) (lf 1135030259721961550) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175194345) (lf 972891881070067768) (lf 16175194345) (lf 16175194345))) (node (node (lf 14966579351) (lf 13087637548) (lf 14966579351) (lf 14966579351)) (node (lf 8389107741) (lf 1008893184392675358) (lf 8389107741) (lf 8389107741)) (node (lf 1826971) (lf 114361021718576) (lf 1826971) (lf 1826971)) (lf 1958111)) (node (node (lf 1044936280432230564) (lf 123156241842254) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 117111747289221) (lf 138550008840236) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892515) (lf 8707655914397899292686) (lf 1892515) (lf 1892515)) (lf 3391789))))))
set_option maxRecDepth 524288 in
private def p35963 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43860048005025d437e00281308e8f18fc02681c288370f8420d42f58362041c178c2f506ae0bc209bc3ad0242008410580bf04e504ce09b80110265198631d86130e2e198443e88a7113e1d323a1c0df02111b263a385f30e851b1636485f10d89437625185a10925436e3b28599011a415c34d822521b322cc400c8971001200e4158802a1af18f433350d58fe220d40e080b5212d434e101825aa1a318d40dd50cf863e0c440ff44e589ca161a866c2911125432e038809ea1931c643a050c78e3218c43a050c5824203941798340861b0c341858368a1870eb419050c181be04c285fcf011e0a1bac78150bd816a42ee3678e16a1733ccc3758f34a16f18b47da50b58c7a18fc75041a7832e009c10f81a6a167037c08750b19bf238543788e12a15f041417750ad80e2028a76aced71db21bac76a50ab833a075e32c81d6a0970e9c82550a9818e081c0388240902b229440a50a78476090c10380a0a14b01c405050a382b2054c05050a189761c9284fc071018942760cf82070041426e17d81c2a133004c30650978c9242561ec840ea1270f6402884109137223444d509185660da2847c041021542360ce86550c19422e450880ca1131994843c1c1210b032c43e502f802240ba841c20504e5420626b88b110a722944294f6d8eca3db283fc3df088a00dc201507d8c1a1c7c2c343bd87360ef2456c8ad0f531ea443485d2a0f70dcc3b5507987ae0fb283bc8a7106941d62bc8585091541ce0cb81a68ed71d943b5507180aa01aa837c76506f21daa836c6e7040a0da2835c77f0b0e1c6c271873ea0d31c6c2c35067858e185c01581a8a0cb18542168666a0c7037c085506188aa163423340a5814a001c054504fa09e174a82fc5a507e6122a82ec1510742045c0bb505b82a20e8c05c8178a04b0e6c81250598e6e1cc4306505786fa1a6c3b7505586e6163c829c5b520a31754827c3c1209b21bc4388826a097081414e8278a09316643498f6c82231eac3ee410d821a002408850478d061172822c01700ea04d4821c52d0b0d410603190408f8f22943e3504187c214c432b8422a07f0ed43c2503d8dde18e4334503b8c2e069a277c4e309de161a81cc31f201540de03b8269018540d63a885e90ccd40ce0bd9031826240be00b80c4a05b0aec1b4502b8b4a123a814c2b30645409e020810ea04b0dcc1e05023914e21f2810c5e50325407e0a98586a03b3d4c58f808d15d9406e06f8134a0330f7c0cd80430041405e25c8586913b40543334889914e22223d1c7a3113935366a68586a02b1f9c43f50138c6a010c200501190ca20c2807c17b025e005c06147e791521f9a806c17b0191402e38c8762a013193c8024ffb81c20da23f7c03f05d2043a3d3c17b1ff509963d387ee80fb056403e425f84ca097c1b44fc380f203123eccfc30fb1401e1f0841ca00b0f8420f50038ca6196c13a4ff587c23fd2800c1ad00413fa67f487d89fff126c7fec7ad0fbd1ece3d987d88ed31d943b44ffb818a005c0974ff987a2391a7fbc1d70caa19643c24ff58cb6107a7f9c19d03ad3fc6072812e9fdf037c0974fed840a0a6c13c4feb82b60652424c8491fd322e44334fe7820603f40104fe5840a09e27f1c5a509f13f861f084229fbf3f142ea4fdd87c2196c2114fdb833a196c0eb4fd98b42128c2454fd78d961a2c3794fd5897213fa7e9c78b19d93f467e887910f1a32727e8cce50f1e326a7e7c8b91091221e45088869f9b1c6439f4fcb8b42122a7e4c8a9105d3f1e433885591722152426c7cf10d11eb63d6884c8fff22bc3ff47b38f66219c2ea4fc59ed621a27e1c8b911553f063c38cbe8f571eac42c4fbf906221943f64fbd87063e7a42ec82f115221727ddc82f115221fa7dcc15502b203127dbc0b311253ed633e86c09f67204445288b09f63081413a4faf8c9a19da7d6c2050d7606bc11d4fab8c4a1d042fd86769f531f5445a4fa780fe1a2c7cf4fa59f0a1a5445986f3112b1eb444a4f8586f63e127d1c36304f93e860cf81a106d13e7e102823e9f3b11642c34f9b87221af43bb48758eca21d27bac3991ee93e667bc83be9f2f20843e7c8af0f9d3e567bc83bc8f7b209c06a87af8f5e1ef27c9c1ab071208e27c8c821101f22bc40748d587c60f942c348d391aa234c0104f8f88de161a7c6c4b70a293e2e16a8f7e9f1303b439384fa9f0f1a541124f858b3a1a543b74f8385663dfa7c0c0b30b7e3d9a7bfc20507120da27bec14f0b3a05827bdc0ed028d3de67b5882091271d941be86950de6224444987b30f522124456876f1ebf157c7af4f778f66215428a4f7585620c2243ac59d0ed920a631884028197229c3f840c98192003c06547b18f6220a2404c7b110111e763ce88750bd93dce12d8891100b22e44024f7181be00827b7c4b909f53db6379876f11263dae45788ac9ed3014c0624f6782a20a4c1ce83c102f23d9640f8f6391721f623f0c8710fc13d8603f823e9ebf158c24e4f5d871208ea7adc5b70b722e0a7acc39b06e2053c14083c10112209c0b187d58f5e1f527abc14f0112058c7aac0d51bbb1f3c45787b89bb7376c6e486ed1bb93d4e7a98bdd011629ea7a9c089011e2b021e2c5b70ba90f0e1e2834307853d460a7859106e205827a7c2890d9e1bd22ecc4570911175e2ec855f0bad3d3619983990785) (ReplayFast.packedGroup 6 0x161a33cc64f07c219e2445c5a90b0d206602c841e8cf3109420f406d9d1607f4743806d00ae39bc32480531bd60154720804507b23a2c74083370ff6207441d88191d1219e4325864d1d1e3a4c24b850f082520660368055027e390233cc06d00aa390474088191cee3a2c33c8e8500de459a43bc3b9031920660fd8e8a8cf301b402b8e6f00aa390474082f91d0e19240298deb008a0f6474583370ff6207441d88a30cf23a4c2878413092e3a3c40c862522963a4240cc0db084a3a2c405c6ff0ced19e603680451d0e015472080571cde0cdc3fd881d111e014c6f582470c923a2c33c86231d1a444c24b867b0dda1b5a33cc06d008a3a1c02a8e4100ae39bc19b87fb103a223c3f988a910ee014c6f582470c920664009801507b2036c2128e8b0cee19e438a87191d2218742f686ff0e0e446a33cc6e90c1a19e48a991188feb187426a872e80db3a2c0fe806c8f6b228444540bd843a1864231869c81771094035406d9d0e3a2c0fd806c80df189c40c406da0fe39bc324805103320f6406d84251d1639dc88e806f0bea17dc2f785f10c4e188c7428e8d22da37ac123916503821fcc3f887f51152229c450882f10161ed48b1915f21aa388c06f8033004201b405d80bd02e2125c7f78e8f0dce0ec41058272a1ab189c742860f21aa00b41f8515f88c6457a8b7c17b026101be83f8e6f1cee1924028819901b61094745916d1bd6091c0e087f10fea229c450880b0f6a45948b186770c963a3c24b80bd00de457a89dc051227545b688e80db084a01ac0039144a2d704dc7115165819e457a8b1c6e901b610947458707052e3a3410e915fa2b236fa89bc03700d5447606d8425026e3a048b38e40a0ff07ac745481989d644722edc8b910320d4a06dc0db00b2036c74581fd0bb50c6e18d907f1d09447e1c482f2a2373a3c33d8e8ca22f066488b50d58c4e189489b8e848bb73a1c74080551c82458c02b8e6f0c92014c6f580551c823a041ec8045000a00440078d65089e04ec71181fb1576450486a8e771d26229c067882d1b7e176c0b28e8502160284263831b08be0fa2280c5070a01441e18d911ea063190424b9094902f1804373450187b219248af833785f2448206dce8b0a02036a09bc03300d5036e06d8e8b03fa3a1c740916b1c820f640f581fb1cde39dc0cc80510c9240c4035844f0cea441c09b8411107221943fc912103820bdc123911b1fdd04de2818e6f00a2037c09a82f722421fec40e883b212e1fc44538817218239dc0bd8deb016a033c6df81650e860b0419b8293146228d409b8c3ea20f3a048b28e88a06319240288199000e00240188dbf019e37ac0bd80c3025e40c412282f7220e20e28b5c04f07b207ac737864905f244843fd881d107610442838e89089e45a6035803322cf04ec71140db9d16036c280c3e10c9e10ec20f44fd89fa15d4280514d80a245328b2c1411c45458e09f8e88a2c30e0c11c40db9d1607f406d512b87be100a06dce871d0207ac0fd8e6f1cee01443248abb089e01a4744813f0282390471180df11d223b401091611b7e036c6f5817b20623fbc8958838a2c301b473b8e6f02ca01c40398deb048e02ec547817104e60e9c0c6515fa27e104289dd12121360bdc89d8e92a20f441c0e2515d8be21b9a8adc5810afa14ca06dc64900a206641ec824700de070405d87f30ff605c4454881d0f3e20ec2088503218204c471180db004a000a8acc03100d5455e17c81c2a2ab1214202513d87be00f489e5153892e1b5a18dc4eb09da0c6c7425151867e06328a7c2e105ae0da28a6d0b5227e426a8a5c7170e99426e0cc909aa2930fb42318e8c8d3b19ec34e514782ca06328a2c17b0189450e2fe85ff004140c61ec84110a0640c28a0c3d90606439c890913fa20e20e289ec4850801120e24184730b0d44ee2938134a257219417b912aa273070412280c6a26f135474845db87be189c221803d0802100c241847309be161c28f85db0ab544d60b2803901410c6e30e8e90862b0c5418d8368906322a443b85ec8f471e8c4185133914e227a898c4f505ca1d12897c3d30325426e323909aa25b19f4373512b8ff24482894c6f90c961b9a893c50305ee04d288ec3df223943ee87d86bea24b1c643b9873e8ea708341b4474f8ea617ac3a751238332191c18181c2a23b010488e5121833219240e1511f898e13ac1f78e84a23b110c201511b82f637aa88cc6ff1d1d445e12381c0a22b091406651138ef23a3a888c839220e0702887c1650072418a85ac3d90c8a141420842319cde066485a90e903ee39dc12386f104620702874d0b51cde390474082f921c61fec40e88850cc61bac74785e50ab615742e38779097214f286ac19921a908c687487fa845308c41148368a21b17942ad510b82361042884c2e5021d441e43287f8a20b184433351038a4214742c351018492070287fc77321fb1b0487dc6010e7d43e61eb861d099a0fba29dcdeb02f604ca29cc5390af614ea87bc0651fe943d625c8536a1e71c64318860ca1e3133c1f750ef8c6213a483f482987be20a2876c03902ca4292875c30321c543a640e88850cc5439e322850f082110860bf90c08653195c02c8420864f0c9c1ae8328a1cb00c48564047808e01bc0015067832e419a871c1990e8d02ee0cc8247038202ec3fa88a10f69)) (q (ReplayFast.packedGroup 6 0x37402b87471d0204ec71181370e8e3a04720813f1d12109421c8403009e3a1a11ec23d06b2090a3a3c1e701b9047e219900481bb39040368e6f033218fc026802500b220d406e8e89027a388c0fb8e7711021d1c3fd881d110a228c446880d023d223603680250c7e2232440c06d009a009402c81f71cee0374744863f03320c0c7498657110237ac12381c10ff62074442900500da223621990651d092206012803300b201b431f819903ee39dc035842508663a1430a8fdd0cca21fc43e88a9114e20bc3f891390fef00cc036861507ae005c0388dbf00520fbe1f790f9098e442474847c1885a43c22f4c6572009047e802806d0cae194c7498e8f0dde1d442f4866281bb0134012805900da10e414c8e930606438c3fb888d0f8222048b580dd023e05c41e89020910310e402c83e10a061072406c3e1101920d67208e6f009a20d42128e811cde0134012805922d120d62018e891c8204fc740480d8a0614241948e928f3f01648024669805a43c2269c1650212005c04f4403804a01b48c382991d2618ec20186691d1e134c737885922f119a621c852380b21386329900489a710e487b440380da009414c8e930c7610e48c380591d0245d47fa8e6e853310e41f08523065108c633e86be815305c40c94025804a3a2414c80a91c4605040fb8e80815308c4720805500da3a1c0128e89085602a431e803301be100c30986151d223a1427a810f05ca3a048a691271d26229c43e9124863b0c740be812e880708c472080df00aa01b474380251d1210ac05483ed8c7a449c81190d6853301b474380251d1210ac054863d1aca39dc81e8e8f0532388c2658e8507da229c43e86670cd2441483f860f0dd23a3474887730cfa1afc240847120d50fb60128e89015201b473b82311c823a1c21581990c7a0f642694299815201b473b82311c820154743863d004a3a24215903d1d1e00cc06f9127114e21f43338669220a419483f860f0dd23a347428e910ee619f41ef84f50d82043c8aa8298846301b474380251d1210ac054813d027e10848a08e231d02184c30a8e931d224354742402587da07dc73b8403004a388a023c62d22790096270842500da3a1c2148e85006e41c472080dd015201b474384e108523a1401b8425230e06f40cc863d07b201ac0298deb048e08c40e08e8d0fe618b489e88a91b7e1e7c0128046880702a40368e771d0e13842148e85006e0f7c21291870c7a13ac201862d1d1a45f43788e410cc621f445387f121d6444c74944e187da45e42708e41230e02a40cc806d1d0e18f41ec90d710fa229c26944e1a30e02a40368e870843066431e83d921ae21f445387f1106a442c0e1440f875a3e0a1f6c0a9037a3a1c0368e8107da10942148e85006e103c711813b20e23902207c03707be461c03684eb080618b4746917d21d10fb603680a91d02461c29f8e870c7a359c6b1915722ea435c711887d0276229c72083ed0fe2015489d8e850012111403540a980da3a1c737805701521094214831ba26e3a12054ce6f230a079c71180571d0e3a040548e89027e390406f90b510722194441908701be00cc036863d04fe419483f90d70cd244147428e910c1e1ba474683df09ea43fc887902705330e2484e82388153421c711831b00da3a1c31e83d921ae21fc43e88811152229c450882f106a2034208840f0a0610847498fdd0bca0c6c0198559098e13ac8838e8500520fa46df845f02ca02a40ca90a504260ee46f58299016a0a52210c06d1d0e18f41ec831b21ae21f445388350822140c43f88a9105e439c72080df0066015c0ce8d65084217942ac84e709d6138488388d50b0e3a14014802100ea36fa8bfc0df22fd4626160810ea30b39bc0f38e8102823a248c385e52309461e03686130c2a3a448778e84a30b01b4743863d07b2435c43f887d1152229c41788350822140c2ac855b098e1114742802d07dd460e40e87faa24b01b4215863d21ae41fc882860f1d223a3427a9124a3030ecc0c9512783320f643f888350386449c20850b580ae01b4215863d07b2104485a85031d2645fe18f8134a2fb00cc838517b88b2123a8abc31b00da18f4333887d114e1fc48ab8e4100aa037c89d508783c639da18dc06d0c1e185418d503d833240f41249086a2f307dc73b517787a2064a889c199038209248895089806e4216029806a9f77001c06348598332092437790888a77421433244d38fe220d40e181c108220bdc12385030a75132e01690651f7643c21f6c02d07b221fc43e88a9114e20bc41a83ed07de104420784d3099616ec22a857110b214528bad09b22e74214333503380aa40ca8b8c077018d4436292910c90a322bc42850f187ae1854878516d9f2e0eea898c3d9226141a6834858701ce1312278c0e30b0d139627884e4a06b18ec81a51678332094c0e0516587ae0fba8b1c1990385455e0cc863f22ad455601e9154a223066481882532221075e030819d063e075a8aac3df00da18f486b91050c1e4554746515f8c56449281ac885114640d28a9c165021144c62838410a2030664880485990b22294431511d8c7e445a88dc0750b0d446602f8fe08f531ea442850d58e3218c4898507f8c26435a7eec06d0dde444a745c67f0b0d20660328fdc81b73eec86b406d9d1601b432783e101b6109440c488f89c2) (q (ReplayFast.packedGroup 6 0x46c634d85990ee146be2cc8844a35b115423451ab8b2a1db28d4c5c30f09469e42984daa34b074486151a38eae1d748d0c6af0d4618328cfc3790e5a1db28cec1ab056a0baa8cdc1ab05d5466615982eea32f18b48955195839a0c828c9cf790edd46462c0848ea31f20742324fb386f23ecc3b6518d902a1f728c5c6e1076a09d402e8278a31312f4075518786fe1674345876ea30b06ac176517f912a1bd28bcc4b90a6945d639382eea2e7115424e516f80ba00828b5c6930ed145a607881609f673ecc169515786be08ea8aad14d08cd2026404884e8f8b1f140a1514d90361f4a8a4c6570f3d207640e88b4a28310742c3513d9166206c23447c58f9e1f1289dc2392273082435f5131838e09ca803c063200d449e3dd87dea24b18848604f7180b63dc2890c6490381447607082bea077017481d511380b645ba888c05f09c13a3626a8e8c902f17ec40b50ff8c6a43fa249c6210925442e38e82bea213185c860445d80ea1172883c6850421441630085f10e89440637484aea1ff010c89550fd807205948878743098e0b0483f9164a1f3016c8a250f38c86440230fc2c90c3d43c63128676a1d7018c80450e98c4241e230fc61f0351439e22b8688a1c70acc19250db82f6016c84f50d59f7601aa868c5e30ab5431638184b0a183009c10c9072a16b00b416381a8a12f00bc21481a9202a435a844c7e710fe1992843c02f0c4241ac163907f906609940d4506b899e4592834c42d1f7d416e1c7823a9017192c4055057806a01aa7dfc62120e63efc8b2504986be08fa748c04d05f23a42823c017021d411621b806aa07b179c2584493805e45940d484c7231112362468577092540ee137888f8caa3fca273c4e7111d40e60279130a06f196481c50318ba61e84434502385660baa810c54515a1404e15d90a0a01f083430644f589ea10127fbc68500e608427fac5cd03253f762e681909fb70ec41b441c5822e07127e0c5cd031d3eb631684049f4b01548604f9b8ca63f827c3c2e509ed3e162cf84f89f070f440ca4f75a03638827abc36321853a4e2d084889d2318540e140ff81fe03aa747c6130ccd3a3630e91649d1339e42848e7e9d0f0d541954e85806e189c18d4e8185660bb273bc03700b201aa737c2b501d535962678d649c8313e42c0848a9c4701648034deb8b96060a6dfc45900f9359e1b1832a8007458c00187f89acb22bc30a802d10fe3f248b24d639ec605da45cc049223922be30a8664914f44fc27944c58096192412388a7098922a618d84fe914f20ec8c181c0914b037c86248a1801e411244fc8d520d1225e3b29048911b1d947d2488586f63d5a269c03909a5216631f8858910318fc8ba487b8c824442280c0510a0121e61be90da90eb016c80747a780b61e9a438c19d1fed21be1be8f8690cb01848bf4863885641fa05ec6ed017921861ef90f290bf01448a0433780a20cda0cbc197207521163b2905690871e3c7e04161829e05820b9c15102e505e60a881788ee31d943b841a5832e06920d4c1970351058e0a7816282bb053c0ae415f829e057a1f4c3d707d10fae1eb83ea87e30f5c1f84841865e3dd20bbc15102ed05d60a88174838b06640e2441187b210420e0c199038106fe0cc81be90730a6c7d6482b8eca3e123b6c7650ed910361ec840c88270f64209476f8eca1dba334c42d0cd11f8e41587e28faf20ac3eb47cb90561f2a3dfc82b0f7d20d6438886e903b21c442247a5903a1e92001c865000520be43288389037225c42147bb912e1eea408c8a510211e8645787a086a722bc1a94813915e21023fbc8b90fed203645c88128bdb21ec2f647fb90f217b22b8c8630ae11fde42f85708f4321842b8435390360d4a001c7a100051e963d280028fe31dcc31590fc8e8f1804360465b8ca6106a297c04b206113ce028912086530f8419444cb833643420d3c61b034d1316028909688bb0f8c82344238b7e416a20fc05d206d03ae0ab80ea8423067c108441d87c611720b7c15302dd06ee0cd81ba880b0f7c20242bf83420afa201c3e50989060e0aa818288030dfc43a431b87be1002032c0651fb5090e1ef901281bb16ac7cd402586c60d7c191400180023a1c01280511cde012c6f580dd00aa090c3d3812b038e0322121c0011d0e00940258deb20660372036c4b90a65000606e8055000243dc03690411d2618ec32d83e10846140c2198e850c2a1094333887f10fa22a4453882f113e1d2c06e80010cb60f8402a84230a5e14ac8208e9303ce3a0487b84391d12050471180df033a00cc010806d08663a1430a83d7084a359438a87171d22090c2c3845b00ea18346df862b00524522121c16909e6418a000c06d063610cc74284391d121094737863f0332037402a84cb20ca388c43f887d1152229c41787f108063a041218001038209140fb8e77048e37ac3fb80c6880701b42198e850c2a109431f819901ba410474982fb22ea06fc0248245201a37aa18dce6f07c2037402a841d083e14942ff86531d123a3c2018e8100da18fc1f080dd00aa0c6c6f590891d0a10b483284cb10fe388c454803301be20bc3fb80208807037402a814122d50c6e06e806d0c7e066402a804904a607043fd881d110a419418d43ef885a132a121c0dd01be00cc036861507ae0fba0e1c63f033245cc0e140dd9c82) (ReplayFast.packedGroup 6 0x186437881970fda1f9c808887f0f8234c4699844b09c234bc214863d0cc91fe62318bdc8b271c04878452f89aa0b345d64461806e00d46b0414d86ce0d840a68fb904f10a562dc91e0829b0d6c1b3823f019a05342308d290a5e349c30d86ed0046054c0aa90730fd2422c46c8d23049621dc14a452f8af21614066803709220d6c1b3823f029a11843768d2902b2055429781a70fd2221c84580bd052e030c6a242978496033c14b452f806e05640aa8d6108c62e7412580c31a7d11866948d6b0c3634e40d387ed202200dc69c80230b0a054c2bc84911b3e118c57383f1006603cc6ac414d806a03361ad8367047e16140ab857902b20534230819b034640642c9802109220334297821d243a21640fa8d348a5f15e42c2849106ce054c1b08d371b62077413a8d710492262404788fc819b0d6c1b3823f08c205640ab819b004215e42c290190922054c4ab88f91a420d6c1b3823f0af216140ac815708c24064248819b0042164c0d1814d06c2487413a80cc88c305341ad8367047e055c1b081590ff211846948957117209d40ce802107be350447b8d4d1a721bb44bb852f0e1e34d26a6c15324413506694815311f2348690f8d36917334a40ac8155243603346d8824b0186352a066d21b02b20554066815702b234840ce802107be22e2694cd29243234da230c7f9029a0d6c1b3823f0b0a055c1b0857902b212441ef8021033a09d446c8d21243634a42308d369a53086410e8d689a43348412582471ae534862c2857f0af2160c6a082491a9923660ac815501991fe60a6835b06ce08fc2c2815706c215e40ac81551b0a34ac6c38d5f0ff2087c24883df0042067413a8d6d2436094c0668d42829b0d6c1b3823f0b0a055c2bc815902aa05346c28d2b0b26357c10f87f909220f7c010819d0bfe24946b6811f034e35f43f2864900a2032c0e08245019a25a405c8d428ff3357c10f815702b2255c2318d7f1af60f7c01085f708820c6a2c9cd2b1b0a0d6c1b3823f0b0a055c0a9857902b2066c80c8021092235ec23189671216022446c44619a52348c69382470436486a0a6c14d06b60d9c11f922302ae05642c9821b043a349c0cd80211a623ee430185fd06ce0d8413984608b270d6c1b3823f244605342c985790b0a12447dc87f892cb0e741df495782ae05644b28967004123de69884631b251fe61b3815706c205640aa8273243622e40108969124a1fe44b248b982aa25ac4b389290ff302e46a284631a45164e1ad8367047e16140ab81530af205641ef802111ee164c220848f12ca231c0458d308b2705640ab83df004217dc2c285790636123c0ac815707be008430285ff06c23ee490484618e061b9a0a6c35b06ce08fc911858502ae15e40ac8d371ae20534010819b0bee17fc6b482190ff2367408f8da30b260c6c24784610fe61f9c8848daf0e0219da2c9cd3706b60d9c11f85850af2164c4b28441091d164e0a9859311ed1fe61ad8367047e066c6b48d370432054c47b85850af20f9c24889650b27022c463446182b20554324805108c105361ad8367047e488c6b88d370d9605640aa83df07c236746d180290c9201440a68d690432188483985930fc905360a681f51b5d164e0658461a22e48920a6cd7107c2368c028864907be36740148d2106ce05340a98361085218543fc9011105e459483c90950822164c23084b70b761e84425849d0156091c13988fd011e255a3fcc0510c9205640aa87f9117248960e091151a95488e2c281570af205640ce802107be12449128d37244607746b4522382a6086491152258af216141ef849107c2487410d861b12ce48946968d2f005e07ac69a86f10c7a10a48448196a44b0f7c2318d93244a07ac6cd522584361bc43818976a43b054c90e821d2447259c910c8f9243f022c464521d83ba349a297cd371a7214bc42ccd391a6e18441ad8367047e34ac0ab836102b234a413a82492436086c693819b2032008469683e11a5e01442148858a437055c0ac895712aa0082297c6390c221ba40ab8159033a00841ef83e11a5a34bc214866510fa41dc29752198436349a297c3e11a5e10a42978fb91a45485e08c8174a42b07240e58fe0a427023c0b152118d421ab4306520f8c5a18ac27b520d902a208a905c6830b0d48260cf819d04e5481e2c89168a40b048c0948020a40714e429e84b90ab9480625c855309f147fe174827aa3fb082c13c51fb87be0f8c24451f98b1a46b28fbc7330e7218323a2c5fb0bde1d128fac093004147ce2c891daa3e316448ed884d0ba547be2db91ed8b22476c42685d4a3d702cc0bc91e99fd2175a8f3c5d701aa47963df8872a3c702640b7457d8b0215f429b51e182f2477e7f485d2a3bb0a8c8ec51db86f602240b151d9838e09da8ebc1cd064d136e25b854309b5475622e8586a3a30dbc14091d0a3a7017c29e427b8c6606ea13bc27b06be09da422c58d115a21128e8c2030449473e25b87f6a39b071c19341e184f2078413e51cb90361f7a8e4c7fd100a09528e3c203050621e28e2c4c101d5469e40287fc9163469c45851c39d721dcc75e480984b6202424e517581da45d28e0c5990edd46fe38f8402a37b1c8488e47e184b61f8440351bb838e09d28dcc35906aa0d5c0e382750ef20c8a8dbc80504b546d6319862f0eed46ce10182850449)))) (q (q (ReplayFast.packedGroup 6 0x36a4037844d1b5d01be0e280451b5215e42c1844b052e13dc0378da9008a112c6d682971b6607146ce84cd0b0615e427b84371b4618f430a819b084a055c0ac8d57005a41ac41690772072357402a8a1500410a5e0228da9089636b40f88d8f052e05046ab429782ae054c1748108838b36a42208045852e011402a8d5c808b011414b8da900b2164c6d18dad085604fc6d781fd1b1d01160aa8297008a36a42bf858300a6015c02c80550b26352c6b88da31aba36b429a86490a0e40e455c8b73107602c48c181c4852f36a42748daf226e36741ad842d052d0d6e03591371b3a15e42c29159092234dc6d4836706b6054c2c18593006600d46d684f91aae09042678b131982023c5e8452f805e43a4419826520e513a61b3835b02a605640fa81fb000608ec018809e895b099c06444798b3a0dfc3b74461884611267b283be887f200441244359ea6294a210c15307e305540c6430f8fae22dc3b742cd8ca644b2163c15302aa06660c78791031903360a98155019904560d6806a8007000c0a98155033103361e8818c80070b3400181eb1b4d000e166819d061e364c30a8d31019a045433e85850af2122c001836702ae0d6c0ac81e703ba08e41f8800121821f9c43f82c700420f842fa8da10d8610a431e86e9115d0b1e0008d8d06b6054c1b280331aa60bac29782c715c6022c5354115859a06741878003084207746988d931b56369c00091250c721bbc30a8114884307ac16643f19a62086400043618cfa44a2187c15702b20f7c01b8020859b34c400182cd019e3ee46a442cd9f7235bc698800306ce055c1ad836102b209cc6a48247119a232c01080350472000410c8a68834f069c1668a6f050a2aca166c281051229e20dfc15302aa063a0d3ca8d14d20a3c5404139807e47fa08ac7e710fe198a037c15702a600fc08540238cfa4232001c023000601bc041c19b033a07fa037c0231b0604e40018d77019a01bc041853f02ae054c0ac815500420f7c1f0811508a206662f3818e822b008c6c18139000635dc066806f00d6020e01b8035006635ec6af90871a9d01be21681a700dd000e09c80231b0603340ab8155000604c409782f7061e0c446b68d8b01061124166819710fe3f241f840838b0614fc2bf853307c2362c31f850302ae05640aa806f0042066c6af8617038640d402491831a8644540df40038272055c0ac8d5b087e020c1ef8003004206746b640838a7e10d40ab81530af2160c0858f870211000e6ad804d0046360c31f80cd027210fc0378d2b06ce055c1ad815907be406401082391abe009c30b8003086610846be4003809a06640a98155117624144b089350106045408b800280df10942168d7b1afe18b4037443f887e04e2224c42d034d10fe6ad8033086b04f46a743f1806e00cc6bd86691a9d0b3630a86171af6010c6af41978c76199a09ccd7f0b263602037c4790635008e6bf8d2b02b2055c011806f00420f7c6bd83e11afa0fc4066836706b611246c0842703ea08e40ab815302b2113448389630112234a037c02307e2033409c8d81089204e46c0835b06ce066c11c8605004603343118d2b0b0a15e4037848b0e0e1b0a037c19b1abe0d6c0a9836500de110c6a7912b09d2362417982cd11fe256404488ce827334ac0cd8d5f004e0d6c1b382390c0a008c1f880cd0c46065c33a86c308be35fc212819b1abe10fc21a8d7b1afa188409c882d20f1065e3118196827306746b680510c92055c0aa80cb20ee40e42088d5b0a0604e417b84f287e3055c0ac9142804700dc6bd8023019a188c1b3835b08c2360425686f90cfa00d401982391abe353c3618621099e117c1f8883304ca07f485a8d76895b11846c080371af634ac1b3835b0af2160c01a80330472353c27c84cf03d6361c1b3815306c235b413a88d91a86094c5d08af101122a1a230c5931afd11263118709089219da0cbc7070ced0336066814d032e069e01b8d7a832f05346958d85019a065c10f80351abd065e2bc858507ce12440a68d2b1b0a118c1ad8367047e2f720a6c0cd00460d6c1b3823f029a34dc01b8d9d006a00cc6948d691aae065c0d38da9089a112c6d78dad099e41a20d3c1a71b46033c6d48a71084e0a5e2c98dac832f05340cb84e1086e36a20cbc14d019a00d46b48d29006e367469b8db1224a1fa484581971b5e1bbc14b81a79f72352a0cbc14d019a00d46b480371b3a008c69480331aae19e47df84cf1b5a164c6d4414d819a0d6c1b3823f0b0a15e42c1814d032e1f0401b8033092213e4256861b08c2365c6c9844d086e366c0d38d908c3708742318bd714e6186c0678fb91a7912b62c18579006e00cc27c85850922065c10e84ad08c62f5c30d8d550ff213846a8461b82a603cc57344ad8b0615e401b803309f208742308d97095a23dc5e7854b17ad12b62708d91034e366c38084ac834f186c378863d0856069a3fcc5850af20f9c2138491179d069e84481a68f830d6c1b3823f019a05340cb87c10ff2164e0a981550b251fe601b8d928f8315e42c28037092208743fc45938bc6063a297c15315ce00cc01a835b06ca05540788bab22a20baa0cbc0230b0a15e401b8035006612446968d291a4e34940cb8d350a5e164c47b8bdc8b27192c22685928a5f34946938d2d06b615e41b285831a760bcc27f852e832f) (ReplayFast.packedGroup 6 0x6ac0ff806710e130e61438293187145762f7915ca07740ec43880610305454668c8bf91aa22ce21b3c36306b20d9c16a514386c60d641765131817e0082894c0c1039209f206dc2b70e4900b606d802ca24b25c44b9860c97b71a545ed443d892210f42475121871204142d4816f046e0bc288bc2b5004143068bf8824a1131b8c37283b502aa172c46a8ab987123dfc7d082b70c19222e2cc859519b503360668cb88fc316941f98d5d09ed0bfe21183a30fc1095612a82ff02e5162602b8ab8861f0df42ce830f1aad0336632879b1116033486090730d160dcc1969089078620847b5876f0ed616242ca8727032a0b1c0c9838b0b960edc46a8fa100d2019c68483f3020a13fc0b784bd23e944562d6816ea2130e2c2d68fa111aa183415b871f06d242542c35089a18241cc1b9832d078620843ff9088a1f701fc0b750c1a06e1c3486050e9944a28a490850c18e0e129437090c1032936163ae8d84a1830b1c1da838b0b5a3e8419d81930b96235484c90c102de11d40498099090a161c294802108a212f42608558a1830e2c7d082d7020203ec85ac3690416008284cc1c9018209da84bc7af104d403e1c581530566403a066c1f70199425622b8459042141ae1db81928a5340fc2c386570e3e14a43b15069841609f2807c3b50eba1d5c16acfa1201e0da2066cc650f36222c8358675019a41a438940cd8cea1b6436e87030f0203340ca838b1f4240dc2d691fb05aa0da4845cff7042201ec24742d585b20b5415b8d530c19422661d8bf919ce080c6a55073850e0a345d2506f98f602d460648a587362292835cc650f36222c6b99069894a40de5fc828d10f2339a81acf970785406614688789b630804120488b911632e26d0c1650479222e6d8870d111522961cc8c0c91171bec0c982c70d6a1a8c1c485cb076e1e147d0870b0e0e36843fc8311208206ac0ca806720321d6c09a8017114a039c20e888b22bd40660d58389206a149c81b87629b430edc2e58da1203140e630d860d0036031a81bc2b70e321d5417981050ab140d635a86af0d46114403483df10c210148d081050b521c7c27d4da187120b1c7d086af0d463684538819502da235280dc3b51fc9406603380c700ee01c47c94fdf856e0da26d8c2a91b613efe1fc873d0c6d3e562f985ef0ec5353e6a782f29f1716a40b74f8786d23e84104860c9b6336c40d5823d00fe30ec1439025185320943dd80d896ff2dfc61480b316b13a360db823c96ff02c405a8b7e9d0b112482e4de586d236ce10380c69b630e241da86e1053e08147d881db047536be01e84049b5b005c09a4dab88fe12ba6d4c0530ff1369e2e581929b47114402c8fe09b4308141c482c71f1608e26cfc3f30911367603b82109b3702cc2df81789b2f0a4c1468bf69b23154c8bc4d8f8b960edc3c24d8d81da044c0a14d8b820a05ba6c4c6e50c19361e14390249b0b1d5c3064d83811a46b26a5c69b1a95360604680d49aff08248734d7d82ca12426bdc3991f3135de3d883be9ae71b8433a82a30e2535c62de81789adf0e3c04e823e9adb1b8c873487986e646bc43c88b7069a35ae3d883c09ad30ebc1b44d65823a16f40bb4d61871206ac15488d305e535762c084889ab70e24082809d02dd356634991c09aaf16748ed4d55840a3d726a9c3f50c6d3546415859d1f52476a6a7c3630481353616d82409a9702341124d49836607fa6a2c25b100a207a6a1c16505d535061c4829f036e34fe102823a8db71b6c36f860c9a7b16dc8f54d3b8c42425a4b0c29f12c123de2da88f69a7316f490b4d3786ee45a269ac389230934ce0178fbe9a5f012488b4bd785362f5a696c37b179d22ee1bf88ba9a5700bc8744d2980a244820a6c27f0299349e2ca919e805b00b47464d2586fa46c2691c527206d1b5e7ca906e8cf7125c3768641049619ec36b47f58c5e1fd23d1c2df0f4513d631884f49a43111c74244cb8086132a660c15307261ddc35b86a50b0e12fc3064bd7876a1b940e58fb097a316342ea4bcf8b36484a5d6c59b22da484a121c243008e08e25d5c10302dd2e761bf859d0f9e3dac0b0917508012dce0898d6296271654079837f02c12bc60e390c295cf0dbc14683ba95c7165c8ed487b8b3621ea55cc05304ed29c64b0860d056e3dfa4c4c205076a1b847bf8963856a233a4b0c1cb0dbe3ec24acc5b50b22174a4abc179126b449c06b49078b7a04640bb49058a8a175a47ec291110923de2a08f8c91b30eb489848d386c60d5c0d5823a919f09d413c807122dd22ee2ce8162917314146f248af808213948cb487b8116058a42cc2eb01f642723fcc3b71bd51fd601d82370375120623884810b0d1f062df8fff02e91e8e070910a89273f243f3849289eb010427a4709805e18848b2470180aa406a37ec11902362dba2bfc15702b215fa166c6fd059914ee31590fa83db07b417741c18a76070233cc42d1ac914be310852e8ccf014443d4663805e1884839461b802a42622c9c6bf01361b022c2c0f501e629122bfc19b007600822bcc75f0a7913a67ef876e86b73f143b741c58ebe0caa06dc7a30fe901be32886e6808b01146d484371b4611346d781c51b3a01bc6b48621084a036c0228da9089636b40e28d9d00de35a4310802f084a055c0a9916520d6131c6ab82978066042a037c035008a)) (q (ReplayFast.packedGroup 6 0x350601790fc99b700cc1784a2f839e0c8a4dec1272329090e1dc824293770ed4931498987ce1362121c2430f35222e1d98f7e849f1abc6a04243848628bc5158cdb053e08140ca81531f26025c4c4424399b60a7c93a9219032a08147c98097013a0e240d5823b02a60b04127824313760e641b98f99111526ee14f89bd13762622445c38904761a2c445876b0b52041439384ff09fa12e42ad488b847208ec04e868b11161dba946c09704713e362a18f8ca517044c0c15289816a33fa943c12b06494a1608b830899b7336c68e527f9f260d8c1754cdb832a49fc1b98cdb116e1ec46c38c3a99b70cec1c481ab05660bac0828d350e4e1db43b585990b2a1a2c66d9283813a499a93fc2c1049e49fc1438c3aa4ff0654452921906e60efc41187c7104a1eec1c4927f1b164a0603f80d8a4ff333493c81490226064c93ec7f924f702ac06b52798a9634226c5c5a91b1549de67e80b501ad49d61d68205071206ac19d81c704763ec437c81fea4e70e6419983bea4e304a429c526f816616fc4ab503b8b960edc81d526d856a037c175526b86e61db2934c75f0f09497e1b7925ea2ff45fc110526783560aa411e52658dca40fa931c6e50dc62ae2930c07f011a05bc2d68ce8a4731ad411e51d1a3a20dbc3ff9238a4bf0bac1b481a30402088221fcae7087e47422b6cf63016209542b68178a3eb47d443d525d98762e3c6b88d12a4b706c417552598d161dcc11181a305d9495e1da86e504ea19646c75169876a172c46a860d22621b9413e503ba2d240ec6c752558ee60bc2929c35f048149463c38d1ca49f0dc443d524d81560352925c39d1b35492620b853892c70d741b18962a48f15d42c08490a48b1f3c1469238a487068488b524180fe48fe3b78fa9117548f6104836884ab05447b1880504aa176a91dc5ad19cd425e84b80d6a22b027488a523990420f028e0c5bd238148de5d28d5715e948d6204849aa46701fc8155231855e176a917c3a302f148b60ab82b51efd48ae2ce837f21d20582898c0c1226148a63af8324a44f093c65c5225a35e488e40e8d82a43f04048f1517f83460baa6b8c0b1074635c2884c05d018d43a67d484009f7320043e94dcd81561fe2430c1b52149093e12781928cdf025c010424f832a3194066879b1f7219bc43083b70b9605541c58dcd1b1e093c1b490e90bf21d6c108800f002e01dc8ea50e9876e3194066879b1f7219bc4308dcd049e172c6c78155243e17cc3009109206d093e1db85cb1b1e45a40aa906f11aa0e2c7d082b7056a093c3ad806900ce008409a87f900e201e40b78587020a100a127c2b5056e0d8c1578155243241bc46a837320e622941dd881f07163e843b28c3b049e1c3438890e90c1a40dc034806707ea0084049848ca1d3439c81b424f9d7635d474a824f0bb5422e1f992009b9b41bc1c583b70b96055436c86dd1b9a0da4108800f002e01dc03d8183026a161c25f9037094a43a4845506f8b5a40da6e6c6dd0db20dcc83988a524320eec40f83b702aa0e2c7d08765084a0abc15b87050ef21bec6ba8ebf0bb637348bf82db20de389a8bfceb91ce2085c5fc506f8c6618d475e8eaf0e2e00b26e6d1250c1a080c4ca4da18d36350e0468dcc90c3065490c83b702aa0e247d085cb114a0dcc83783690412350c6d08d8f077e20847b5922510c217bc0d582eb05da041439f486186e645fc911872710c21abc0db876d047a1664388848d19cd489638c8d349b431c1437f87031b423aca911d17f0c1a1cfc2d488d49a870e241158d42a0df0e241b1906f035645d6120870d047141be1b988a50b960edc90c82af22ea363c3a483bf103e20943dd880d056a05541c48fa100fe05b404b809111aa00848378309022636a2837cc0d20de0a1c06a5175856e0d8c1db815507123e842e586d90dba1c1437d823b047e06dc0b69174a3ab04d40c1516582da02748ea4da1876e172c13f91648cdf36843378192a443150c684466f9b1e1d5c3ae83b1056619bc0ca921f82aa0e2c7d08369071641cc5148bf910f2339c2529211212a16b4247848902ca0fd41f9921d8e7e0bba337cd8f0eae1d742e5815507620acc1c48fa106d2081c1048195243a45fc3938d8f076205541c48fa105660da4104866ea357031c3fc466f86e630ec51490251b0a468c410866f036e3efc7b591ab1a1136860c98da1032a41cc0aa86cb07620acc1c583690402487a6d0cda10329487e61d8cfd0736409405a8d449b430e2415986fb0e0a06ac6d082eaa43b0e241598287132a06ac03382eb23ff03ec08080209f733ee43cd80cd18ca47fc0c9521b8b7e417290cc3331919484e7b28172a413022c40d91aca3ff47fc14692090546484a90bc36304e9484e64683331d6548261468879094a339a8ffcbf9053e1b846c785cb02aa0ed41c482051efe406c7d88fa1056e19647c988d30d6a468403488d502da42927dcc79b1f7231928facf97078147ae7b283c09f733ee40c951c1a3620f027dcd1c11f7147861f9848ca3830a3443c8ce70dc2363c3ae875721d2462e2528d729f733ee45fc50af871642ba7dcc2b30dc20ed414f82051efe406c8c58fb8a3633d940bc4d838b321a6c6c1519f8cfa08ea8c2c38906c60b6c11c517f87120bb417781b702d245d646a860ca2df04140ca516983ae21c402e87f8a2cb) (q (ReplayFast.packedGroup 6 0x20848e181390402085c1b482dd1ce14b0e91b8cb8a58312e427f84fb0aa6011a95fc4c10b0d4a261c5810124b504e66bc87270ffe16bc1c58d7523860d4c157917f02de371409c821f1ce1497691b8192a4a30dbc1e052378f1615b25bfc73b215d15b6928856d0f351ff63ee87c7028d15b61219251187648dc47e81850ada4a245fd456d91fa061495a837d1876080c3b283ab0486494491b88fd0716346434a856d0ffa22ac8d9876f00fe16546c58d088adb2e3c1d1815116fe3d8c2b685db02e6497464682af022648a295dc1850f3549469288c3b04861e3c839878f1972409493bc8250f7649da6f2c72701da136a4f7c15311aa16b44f74d8d981a3794199882510461eec3e380d701b202ac03f87f91b1a05ba918c2eb0c660bba8bfc38b00fe05948bf49bd875e26f26b4c2b31ad141ce8399231182d4ac610182fea5370bb41b481a30402088a944cb911a36080c05882ff19fd4a1e3e381429fe707fc02b8ff2a4eb42541b446b18b561ac2918c28705062f1a47ec8fd03291ac6358877691fb1e2c47e8b389bcb22946068333077523f60ca8d1d048630ec3c79237070223f495a8089040648c4159837b05da0bbc0d180ed1bc948c6101808906f6090c91b814f0eca355c3e687d31002088443781a319160bb41cf92309bcb37940ae4f5f8b92060a59bc5bb1f9e215424e856f0a2923f647e8194964f3de41e04af59ef2100247ec78b11f92bae159928691fb090c57a878f246e23f459d8aeb166e4ac459386cf112523f61218af50f1e48dc95a80892536346c94492751f9e33fc3678f5f11f94ae63e887c702894a6e94d92b584862fe27bbc11b1eed4a6e39390e8a4fb1724095818285ff1b3c17f52758f6e035291bc28b05062fda874d0e91aad37967dc822095eb1c9c1218af48ee31f5c3b84da781123d5257acc3d15ea43a491b42438712090c6f292b502a616bc93a87770d721a9c93e83b517ae369c55c527d84860e2495a85af24ea054c0d5927d2536172c1db88d51f424ae4179836902024aea95cc389056a0b5c0b7809701222654010529b9bca064a93ec24307124ad42d792750eee1acc0d58de51a6a0bc415980ed253630e490c83c3104a208c3dd87c70326050c089927ca4eb06ac121838924ea1dcc94f527584864ad42d78389257249d419682e502de01fc94d8c3918520f0a6d3cda711a949d6121877304864ad42d781531bca064c93a92bd8b96235293ac15303560e240c983b71f424af41b18241132a49d295ec3b702a606ac1c482eb253a0da495dc0fb132a4272955c64b25554ae6121876724a14ade05a80d4a56b37940ca52b387ca0f7c27f52af8072042a517c3b105661ce48fb8d85145d4a867cb83bea53f081414d823aa2bf165c8af529b9bca32e2920c3a112ad48fe2cb837122bf03cc0b0508980a6015c139506b86c60b7411d4de58f16090a6d4c0f309b536461c481b5251935861c481b5252932562ca87688cdf0dfc43d424384860eac83545b386fe3df2121c2430b6632546c88d6113ae274c0c981551efe072433781949b2332542d98d611f621b843cd4d61992a16cc14f879a996302cc06b4c9587a232540ce85b3053a081465881ab1f2607240c78a2924e932c62d9829d2482347264ac3d1192a16cc14e81ab03fe4abc0c74c958b660a747d8820507120cfc0d581ff1f2608ec37f86230cfa1afc2439088941b0acc190499580aa36a22d9c2430b6632e24a1c1651ac119be1b182b50cdd16ce1e885b290b301fc95047d986fe167491f4771916e1dc22d9d29b04860e242d989d713a621640d5894305660734175819502021f624a1c5b3032640ec42cc2430b662164637819305660c844eb929e90b3090c2d98c172536064c93f824313a6275c0ca87d900a6019c02c8055030632542e48ca3196202d4204811b1bc11f660d5838910b116ce94d8d1d071237940d592b3256a0acc0e68d3505d61c9c0c78153253a0594082816901f63e4c11e909d0d16457c4ca894311aa283419280b10b66165408981750fb21da23bdc7630ef6364295ac1ab033a0e2402b927f1fe617f40c78859a4ea3e4c1b18858a567347494d9241a482061459c52b1816a2c9a6f2d29b1a3a06ac0ff92af031e49046f28af4a48306ac1c4837f248234d4175872701da10047d48f7ca48316741bf836311a63e4c3459240a55f49fc0d58389256234d4175862502ca041407d8f93047a1cfc0cf82070e0e17ec30392aea56349fc0d08363056a234c7c986230e0e027404886bf0c0617e4957c02100ce19da956c055025d379694d927f030a4ab46d4838902aa4a6c9578de50ff14abe0aa81a106c60ad44698f930b961fe40298071214a008424388d4a55b4a6c0d5927f03fe01540bd806b089a19d4956828b1a314ab66fc80b519f94aae3268784a5530d8c11c527f83560e24019803124fd356e2d48d5aa54f100c2c34f559eaa22ea3e2c37f0f8a3df2952c2db06d14a8e100825aa5370f4c94d52a18faa22ea94fc127024206540aa8389253a42741b4529d871206d408082eaa537090c65c5275812e49d294cd26d252f015409a5295806208e2949c7bf11314a460048134a51f074c13a527587120594048911705d519be7c980910cdd498e7718edf0dd63b828cac5591d6943f60ff8f9980ae42aa447c057111d) (ReplayFast.packedGroup 6 0x9dc3dec0ab19721aae3de83c28d3f4a6c0a980cd071a0344949819307663e842d782430546454435887770d561a7c37d9099258649340b7810101f628a485a524d82a6059492652c38766054c1b182b504f24b0c0069276a49b0da4179820b0362028a8a8d293019a45fc06882a32536054c1c6819307663e842d782430e661ce465c915114520f0c36d88250f7649340b782df03aa0b52926d29b02a603341c680d12526064c1d98fa10e721ccc36d87730546090c03f924d23ee0d9c87390e504f1493615181cb249a09da965c1530b5e172c46a838d07660acc3a98fa10e7247dc80786e51b1d4b1e2578eb2a56b0dbc11252b397f2339c0468dd2a5370654949c78b019949e6002810aa4ef060446a9130a4c3003c00280a2a4bf15748e48efea477006c006809ea44f0e3439d85a70eed488e1ff81071fc548662d284910b0213fa8ecc4251a55472693c8ccca34f4384035517fa43232e286cd0e120e133962bd81828ca317f43289069004121e634d8ce48ac3158428a40cd81a221e406682a30f3541be10580931b7d21e61e980cc90df18a431282f0819b34748bf90d90326065443782c1019a32e495a8879247641ba8bfc24321b232e48a8c28d17f1365e6cb8bc7052232da86cc3d110dd42be2df80b3248140de13a827704163da27e8c6010bf21d8a667c5530972321e1f98fe291fb114c248486f90de23f406881930f360acc37091a6824f049c8d249ef830227ba4b9d0af194523f647e886f0f3523f6643886f22a203441218ccf06c625cc5fd8c8f19760e64146819306662b9c41287bb11fa275e370827891fb090c5fd80d1015606044f788fc92e7333c1b186e9190e21bc8a880d10486064c37085cb04f227bc4eb872712e640dc65192251fa1275e06889ef048640dc4eb49ef856a068422f8a2f13de44c20dcc1b905e125ce15a81a112e644c408081b105e142be9128c9a93af0ad40d08bc713ae328c8988a2f1936488c6924e4f8cb21d8a667cc8710de45441c581530486393c5fd8c8f19760e641b7828d06662b9c1b48821104608043ff87c722fe362c6e28d0b24c202340768ce91d66052c252854b199d393e643886f22a20e2c0a980d10dc23e841b4820b0326172c72782ef020203ec0b488d5226200843fc8fb780c209da727c0d10dc2363c2e5838b02a60da41058fa10582489c38c8e4f0bea17bc9188763020203ec90291310305393e38c873f0b5241ba0eacb6d020203ec89891fd04ee07540104c8790de460406848ab8ef2497a437c86f056603441d391510716054c93b886f01a20e9c8a881850716054c1598369041622ac06291d896db067c0ce8274915707448d2805b04ed21be68e9151030a1e3c95a886f0d962db2437c86f01a20e9c8a8838b02a63e8445585a91b1604148578f832566258a455d1510f1e03441d3838b10de4ad40a9818506fa03446468d19171e342414886950742045c2ca876f115622cc7b1880102e64a6c05591c890df45443c7818510de1b2c95a8b6d9a322e3c67e82911f6d21be06883a722a20e2c3c78185256a21bc1b1827904ea01745b6909f1b152db6068836304f209d402e8ff104861fc49498c8c90df4ad439380d1074e45441c581530f1e3e840c282430ea60da4100820b190e1b045b68d8b00fe34641be82910d2a21bc86c876a96db1cfc5b687191917171c3c24c878bea4b1a5b6c13325262db46458c8705221a5408c8e4ea52734645c782910d2a4a4a964ceb91ce2087c6e252c7a5120e2c91880fb0b120082962c053213d4b0e1c581531fbe09d40e5860ca527045c727528b8c5e1b02943c1cb04ed45468a88194a4ef1de41b4925f84d60c8a92ec2692185454668e878f0486454292dc4b90aa616941f984f6a46f17e4360521f824e048401051c986c609e28d3caf102f64772883c363056e495c6b6860ca02f0e846cd4f83807200ec178456d8072496a107c5a5202d04e603b910681a304e419d856d071a083c8d3819302a60edc2d7824320e604e41968f8301a205bc07682e505ae1ddc1b48681042201dc3fc8113078610fe943882281a301fc09c832d0ada0e3410791a70326054c1db824320e63e0c1e188250f7630ec1cd85cb0b5e034405587f923921ddc345843f17f147261c6873305b20da40398ff704221e142fc868720861d8a8e1c0d925261bca8d3c3d1027145de055928a8adb04e419d856d1a3937360898dcc91fb3604674456d841e15b40c28243071623f47c188a5048641cc95a8139065a0df493b83baa0df0e2c6c68101006205ba7c1c20f0ada061465c4d8d932a01aa517c5ad0716487a47ed073174a305c1be906f1b1915b68bb8138841f3e0c09cd237048615b492e907311fa04e45fc82b3076e0e2c0a9836904023e842d785cb11aa083c3bb82ed0d161a040d98d850f0a0c8c36581bd197230ec1b7839b04ae469c94d420f85664a244de8b7f042e0edc1c5815306d208047d085af0b9623545178687041e227c01087f9141a03ec05581bd02de01fc65c8c3b24be0e6c8e44217876e04ac914413991fa49740a9838b0ada0edc91b82430f0e0ab483985af17f204e43bb868b19720dbc4529251243220846ba8d790ffe4a6c1578353040630ea09cc24311fa15b491b90730f0e0ab492e8bf9076e0e2c0a9872725860dbc45292512432))))) (q (q (q (ReplayFast.packedGroup 6 0x29765a18a5ca6630d8c1ac82f2a65f15242a68cc8a65b17340ca532b80b601745064a8395060a04539532986de0dcc4c04ca18b1e163465051178716054c5a9cfa1222e0da25a2cf79078529765a28b5305062972756c24b048e3ab2993c2531dc54c962fd85ef0e7d2c9e1b98b2724d54c8e2a48b8896874c8c5a1828714ad4c8e140828d14b14c862dc839d263f17547f481789b3b0e2c0a986011b3a3f7a183c399060d4c762a48caca6370e8c14a53198732303a98bd1af14cd337e2c7858d0b16337a98ac16f004215d4075523185de1c6490ed23124394c4e41a85d6a62315142a48d06a61f0dbc1b98a7ca12f425c1e1530d8b6a1442985c545196936b60078dac979f023c34b8bcea5fb055497e8182a613018429a530782321ff4483424d849a0d4a982d1bd06d11f761d087dca607188c7da530186e63d9a96ac33d067e0afa061d2d50186183297fc62f03754bf618b8368a5f70be46f152f98c4607fa946c1ad25194bde2d484f8a5e30c441a04317862e4bc2420c39910814bd601890a4a16b001c85a52f3800e0014062507d91aa41f2061c61b0036030a978c0e525df1c8415f52ed8ffe088208ec3a1023944561c79114860b045c18252eb8b3a4b7a5d5c5a9071e025c5d552e980c23fc2973c0b112ad470e07891c29ffb3ff48b952e58b9243d2971c36d05a54b861dc81929a3700fc11c481586e61dba3eec7dd102a346a942c20306ea0d4a823c6b51add346e1588331250933a62f7862f1fe52f6e0039046858b025c0b742238ffe0d4c162822290f321e46748bfb0d2e346a43cc8790d262f6a43cc87917ed4b7e19a90351a6d48361588399114248341835293835a4a4a96ec39106d14b6e0d7823c90830cbc42052c38b4a1244961848ea5b306bc0ff52d7847219f431786bea5ab006400980c2a5a7161c968c07908394b3e35386b91b094b3600b8011018d4b1e19783baa5870fcc258430986620c22960c5f10e814ace2d2858708e613fa38ec71d0e81097e1bb80f104be34da3dec37f0f794a6e01c8108a527026c11c52918e46130415f527d85760c8a93bc29b038e0eb47d8526989861c92930c34103fd497e15e8368a49b005c00480a0a42f1cb42ca80f51f65482600490a4a3eb0a1c8f0c37123e936c603f8db0a38703d459651b386f2356207cc0f91f52349a8c6c335254234da8bfc1ad013608f27becf631ef909ee13d81fea2a302cc69c5107876249a287dc6cf093942d600280c69f730ebc93e4bcfa3663ee45e74fa7838e236413b88ab86c622aa7bec81f15cd365e6cb88d89b8b05d408991cd15e21de490b4305874220347b1830502e606f405582729b2f0d8c578424386fe090a6c4c4bd09760afa3d2c39915cd04e6136813881ef0a8407b427b806a09ea07bc1c7004a47340bd88d881df03bc07b87a49acb0c4c13947c5a41222ca12ec0f10f89096612e834d04b1348e314823c93df12948f044d39b8a134c713496389620002420c841241a0eea07cc3770b2e03e40b048a187320efa16bc37f0b3a1f3c7b582d6902300cc08447bd8cde3ea46ac47718742359234fc5ef0e810b5e45d8fa70edd097e3e88811059d090e3e78f6b1efa0b2c200411d823a16f4184918d02ed079600b8011235507662ce837f0ee222ea0eac01900160282068c3e507be13da066c0cd071a0344949929b02a616bc0c983b31f420754159833b137a2bc41b4928902fe048410587bc83ab4a6c0a980cd071a0344949819307663e842d782430d3e07543bb81e503b205bc08080fb24ee097c1b182b705ae45fc2e588d51142098c35b84af256522861d981e383c609f23dec8d50041097e06880cd2536054c1c6929303260ecc7d085af03b205bc07d810124ee0da410585cb0ff22354902870083db0dbc11141d983ca03341c6929b0b5e07543bb869f02a60344949819307663e8412182c102ca172c46a81ed056e0ad40ec826704c61fe435b81b30c4618b4257926108ba000409a85872582440c295845123923ccc78b8d3b1e45076612180d1019a4a6c949819303aa1a7c1c681e502ca07b41b1917f00fe365c1d987bd03c209f40ec82f083db07b417941e5819a0e3494d85af03aa1ddc345824325261a7c6cb815301a2064c1d98fa103ca05bc08080fb24ee45fc2e588d504be42d401082d720de4b1a12fd17f21321b2c65c83c3104a22543798d1883cb03341c6929b0b5e07543bb868b04864a4c34f8d9702a603440c983b31f4201fc2e588d503ca097c36591c31a31097e018896283cb05941c682f303e20bba0eac69f2536054c066838d01a24a4c0c983b31f4216bc121917f0b9623540ea81e502de0b7c08080fb132a42d20f2c153071a0ecc7d087330e7216bc2e588d504c61cec0f2825e84c71b8c6c441e585b20ad41b181e513de43920f2c3b32252363c0a985cb11aa1fe413e88a1208207946918021145e00f4257845124bd097e2e588d507660da416a825f0416098c13092ab1b1e1fe43ad86570ab2227c87d846f08e611448e48f371d463c8c78b8e111e6610a433350fba4c24a4405141d5a536054c06685af2526064c2e588d50ee61ce439982431b2e0e3406883b31f42441c16a91510dca075487d51078e720b6488392c6a2a34a6c0a980cd0b5e4a4c0c985cb11aa090c6cb80d107660e3416a86e50396) (ReplayFast.packedGroup 6 0x28541b991af1a4e25fc4d88e09138a0acc207899b07360efc1968d34a7b741341df533fa67e21a29ecc15525794f5e9bf93c2a7ab24749e9c02d14794f46365849ca7971e3c99653c38f1e278a9e0c58f0b1a27ea9d3c5c70a694e762db85b912794e4e05a9172a6e317444269206a6df054c2d688d4a66f0f7c1f285a509fd4b9e1d192e6a5ef05e46cd898d8162263270fc50f1c3d3ece0a587c710460efa6bbc335077d34fe7d988b7069635da359c6b31a7d47ee212855ca2ab0f7c1f292f6a1070e4c0b74fbd871a0bba734c50f1cd13ea60a985af11a93e5e4698d349d9f3e5c0b04e0986e649ca6e3c2b306720e941904da5909a175a4f6c0f313d934c60898183141f02ac06943f193fa1e441f893ca93fb054c2d193c293e70a747de49778bce11424b3c96713e61a6c4bb49678d261a544b349a7a7823b2a46fc5c10a6922f67678e75043e371a416c3a721051e761d88fa68d9b4c4c45a468d8b8e161a30ec5b907424cda016c5e10059182e7d485b28bc3109423144d5a6de34b2266c2930785118e00a800d00d5102e1d193a681030a24812402d805a28a42f285e10c16020426693c30bce3692040c00d02b6006c4f591fb014202044f688df0816022c2548d312785102e46f87bd141d0f5633a8450810327ac0408557272503be08484fc815f0acc19c8b9c810328a4016c59d1c12118c4fc860b13d60f541ef886710d23f3c3e78f6b09aa16cc45d840108f203b403f80290e4e1a2c41688332432123445e84a5141e237c4fe8d510d1a02042db896d005a1ca46a789a6805b1874016879d01de1b34057840b093d118e305915510d21f3c7b588bb08c611e28aac59d1c1140e604591549b274dc4434460b9b261674514903900fe182c6c98a29273a16741ef89f9140a12342db868b0baa3f1423c539d811623b2305c60b1b2628a42ce903991761f3c4348e09a7921752305c8ed011602246c98a2913d616743b3860b0c0617f42fa860707be27e4252879b146a28144bf83c510d24e7481c899b0dce02d43678e089b27179c1ef8d9327954f3e07685b2a3f7128c8fd53cd8fa2214c26c51fb8b4247ea9e5c5dd0bc223529e4c5b7140928862a28a20a78f152450a4fa99f5211e226ac7cf1ed616cc26a8400a7270f7c1f2859f272613e49e2c72701da48aa9c9c3df07ca4e4a9e1c5c311a947ee1f183df23f6122c34584cf80fe1f62266c4cd099e48aa9e0cee7277f143c72653bd9bb2000410c8ed2a77719f43408278a77317bc2fc86c2a76f0df434a858f0edd4e7614e939c905318ac3b990c88c3300dc41440298c3200a283cc4150a6500a60149078a76b0bdc28187009103014444053b38bc615729d8cc730666325a453c8a7212541e62319078a75f0ccc65e53ad97fa30fc1408cbca7571a4c27453a9a7522b6434d8abea7531a5c34a8ac285b70b6c88e42cb859600b20e0c63f038135961b18d64a74f02c49d053a5873a16e482852b181724ac29d1c37d0d2a13a29d0c5b90b1e4c7a9cfc5b909d14e761c182d6a6670eb4999539781664c823fec0f30b6621349cb472f822e417419887fc8bd717ac397539b88ae123a849c64921254e661648f1ea72f15044ac53958f9e16ca9c9c59f09ed4e462c0857709ed4e3e2d284f6a4f3004493c47a98b1616d43d484da8daf0db414786950dad4e3608b83a126694e2e2d1816e9edf167c2a88f6e9a9f0e240d58d4e8b9f16742e78fc508013a2e9078e8b0d7d4e261479250a70f0dcc1478695232649429c2c6f3112a21b29c1c59114a54e069898826a6ff0ee4996537d880e126a20dc64f0835439e35290e6a6f71adc39b877685ff02e417f48b19a4e1cb445853798f620f0a07bc33d01ed44a61d991289adb08346b6520786ee481a934c2bd24d10fb602883ec998316bc66048cf96da233a5d6c37b175913a62c784e8a6e70dc49b9525f82ae497a993c54517e93ab675693271d314dde1be876ca6eb0dec0b15373a542058a9b8c7cf16254c6e058931aa6df3ea48d74f61873a241a544cb9d11760d8c7b04725856e1cd43924a5995122962917c0b1245d4cde99b85d4a6db13ec27c873d007a0c6a6d7c4851b5d4dae2c0857709f54da61c68776a6cf175c9b2d04d07854d8e15b90a0a6b3066c9ac4861871208ec430823ea6c316bc3bb4d8b8716362a9afc54d157503fe25e80fe9ad305546b448858b2222129aec10b05e1010e04d804309194d6e1b88162a6b3067c11d4c218b1a162c6104a198b1e162c50c53579f0642b298ac38b23fe490c98a5317871a054c2d7836905b21dda52bd31714ad2a0e5418aaca6ab189c8954caf8b1e162c6574b43973a299a58cc5910b1a162c58c404380862d0a835c38920d54a9e1c691f70eed0ad615a82b7254d4d4e1c5924305de0bb40cd91fea6a316b424441758b721ecc0ba534fa69e232c14088c6a69f0a341438954a69b0acc9a5c3b1064103fe15a80fea69317dc30286c6a3bf16e48ef8174a68f0e741e04a8994fe1dc454453458e7a0bb29a1c58f0b22163459053418b1e16345614ccb8a8a15346654f8787123e1a598c58f0b22162c598533f8f9e34b299ec3b10f0936be3168daea6770d741aa82f2a6730ec43ab927ca66f3fa40bb53358b72477c0bb51b1873a46c2999cd850f093f6e1598fda96870e2401e80411a9d)) (q (ReplayFast.packedGroup 6 0x12e42a884f68bc305bc27c84fb007a18c4239831a82bf03cc0af457f852641422bcc00d047e08ec03890008ae70eac645448986c60d641754463801a18bc01143f1801a15fc00143e58012437a1f0c00d2672098a0a6c32d099903461469250801b05341f0891d001a14fc1f280d1278d0f96006853f07ca4f1c082915487cb00342fa860714421d042e38fa8802b0a4c9b3400d801a278c1f085cd123a23b400a894d073a34f450243e18b9a00347f5401f86da35da00aca2913364f5c006c8ed07e228a400a878b147a163c006401b91a60afa00ac78b030a4f52006c463001a0fc4514801f002a006c062939d209612241f08947125a24f414586cf07a638021f0c5d510ce3d8c1f083e525ee05d41d183a10226261469c89910b8e15e2244c5fd131a24f2155c3a505550f8e19c902887bf0e9c14e8fb087ab045c30e435ba3ca1742006c78b001a4f52155c33921c500363c5800d055617844f584a5140a23b44bf89f9244a28f2006c3d3030a25fc1f88a2906b628649f188691ed6219c7b186030bea1b04006801b07aa23cc51b829107be1e0c0518d4313f50f7e9b785c70ae50f569db8a3486b70d6c1f88a290556266c257435b8f16118c0c285a907e228a430185f507c60f7c360849102ca4cdc8aa87270a7e122490085d710ce21a47b18f6b06b615cc2c783d50eda24a44b583431a7915ce4a98a0b22a2288a244c2ab07e212c21eac5a907c60f7c1f2858f06fa4ddc3b787270d1635f427f435b919223cc2c79376855725fc15583e307be0d6c24585ad0b564f521adc8c5091228d41ea853f05561e541f183df001a006c04f93510d160fc45148a3d0b1e0df41ad85d687ab0f841ef83d489130aac374848926de48ea244c2ab0dd20f7c1f185730912180c2fa878b0d8123161558463118a00548ac48c587c60f7c24592d509190dee1bd915e88c70fc44cd8a288557118c3c583df07c20aac228853f07e228a451e89f912fe4f2442242ab855607d400086030bea1b0c00f800d003607ec0518a351bb625fc10f82191dad0aae1558675003e180c2fa87130f2a1b1a2fec5fd119a02cc49645fd817202d446245df8b2a12dc07a88b0803f007c0a6c3f1145104be087816e814f3c0477784291de901166d29206803f266c00f402d873a4e2200fc5fd003e248c016853f0d961dfc02285df14524f743cd85a70b56175c43487cf014e05340978d2d13da3d420a6c8f912da03cc7a8412f922e259c4fe40a79206257c69689c8808b14fc00a800d00364f6446a8153008a04bc0538783029a1e2451485d710e61ec448589db12be1a5c4e4490b921624e44a38697125124e61ce89d724a223e2485c90b13ae24e2097c153025d27f6147847c8bfb248c96a93d9003e17f44fe81928bfb248c30185f50d8600b47ee85fd14513f7649192d527b2007c7ee52d58c0617d49d286c2930716dc2e84967922e1a5c485401f803e1e2c9ea478392ce28dc4c1869713f517f62f1923a825f00341f183df0036027c248401fa7be27f4016801f0aba27f40a985a911aa171c2ad401f870a054c1d585fd06d21e0c00d8603124608440c2826b13fa00b41f0801f002a0f942ac85c70ef214f4097833d00491e0e0a993d28bfb00b4491800d0036028c0a986030bfa007c00a860725aa4f042d485531b164f6446a8131057e1e0c8e686e6a7834f0430185fd05421b9a9e0c9fd075600b430185fd07c200541f2801b0ab2171c0c28779018a14f43738d651fe1248e491815313fa4f849e093e527854f060a993c127a716a49e1c77f11a94f069e1860313fa00b42fa85590b8e4f0401689fd071e180c2fe86e7053a054c2ac85c727a54f962d684aea7c3248c4fe93dca7a70f948b28f9ea70b0e6c1e04923923a00b42f286030bfa1b9c491801b001a02840ca82050c0617d41c1829d047e3e9e3c586be92474fa49e9490f8b9a1e6a23ed3850bad11ee14886f2805b0fc49f0819527c23e9c1f886030bfa4f9401689170dce11ec9ec818e88f70fc4514890f0b6e11f423d85ab12464e8c4f988f8805b4f949f08fa707e228a430185fd005a4fac47986e7141647bc4c18383053a4f9c9ec847d08f63e7a9f5d3e527c24fa62d593d927cf0fc40c74bcf86f62f3a9f2c3f1095e3e9a9f1d39d0ba94f867d383f1095e4f7e3bf936ea7bb1dfc9ee53c19f521afa7d3c3f10c0617f41f083df0dce118c22881eb03f607f49ef8fa727824f5e2e593dc9f4f0fc451483b50bc20f8400f801507ca006c0c280c51f4e1de43bf812f0a6628849eb53df87e228a42f083e1003e00541f2818f032a172c3bc853301ee288409a93d6a7bb3ea43cd53d79e763c8c751885f1cc94f0e1f183df0b5a027424553c187e2064a416c29d105948ee30185f507c60f7c91d848b091a4e962d586c081a316a406853718526035a990c3731ab14b861b6833511414af62c89370a0a73d847b28964a0370e6c8294a158b9a4b824ebc59106e24e9240dc5d1103621b24e2c54502324cd24cdc7871336163c51e499ba7864f5c4cd81530b5a4af4502894d272e23b24cdc9f92782266c50249b1876a275a4cdd3c327ae054c4d892bd11aa1dfc2db8a3d129a0dcc99093a50baa02ac05c827f10d2266c7b591af203625fa4d8d3d70b5216dc9e185d510d221cc7b587b10bea181c39f8153147a) (q (ReplayFast.packedGroup 6 0x2c9a18ec53f1432279c00581a10336006418e82f309fa0e2c1c6897b1472027c14684e307e64d246d089f489c7002c009806a863b002c009806b13ce1cec05d82e30e4e167c29f8a1900060cb430285ff0016006418e897b051a217c2c084e31f420e5c57388211ed622f404f80a309464d444648da2917b362c7c489f5175a349448f485f94320a34430801d13ce004c09a85ff0c121d8c212873b033a002c0cd801909f2321c21980a3269222f44fa808d1b8636e442f8dd0943b0edc7d0431d8b3e067c009801d0342170425c831d2401286674189de863b10cc0368535063a0da24f3c86101763a0c1a048619d0621844ef49a39b823ba24d0ce211b6e087c71648ff91fe403c4d1486181760cec001832d1d0625ec1b7828d10c226843a489e712920e74573881f12920e747b18d9b1401279e0ce819f03420ebc0c38d610656289451c817b0256163c46c8a1d2036265a4d0c28d033e06841d883691ac2059c51c89a1030e28942c783c3104e20d41e28a00934317dc3048741051a064c4a4839d15ce207c7b18f61143a1d7c7b78dd51dd521864d6800b003a006404f8861123204240788db681773a0c4ef80bb01063a0c0ce819b13420ccc4f38675089e111c21d844d118e3b2474b84f3114e1fcc0008ed31d863f242a187089343020c741800b002601ac33a844d118e3aca05dc00b002602ea4bac5270ab523962d79082918f26844ba88c7051e23924d0c8d113b20a444ae499f9342267a4d9c95d0666256a4cfc99f066a26ca505cebf1432282c7234a198606286474a4ebf9d7e28647284e8387963a0a6cfc4a51b3d3ae6220844b09f93a0e1e68e829b9f271c34a89be9b83370410f821d1cf937066e0821b1b9d3a0e0cf81a100060da26eaca39142328444d642199d063ae410c8dd494231cb450840038016004c00c8153013e000a3f5c19f03420e0c3f5509d8d7a0e449ac508d87520e1c7d0505988fe08e2807c0f11221400635f935892eb0a3414989749fd7046c1844fe78b2e0e646d54fdd8562485a6b1cd631a4d23fe07980f511fd3df67be8d9a9eff0a4c1dd4dab86ee46326b1c8b70f62007a4d0c33106662682359c29f0d6535860a983931f412b560ce81a12695293e40f855f1ac5233e8d883c290c32464044897a86130ac41844279875a081413c8153071e0da415c82bb08c6024404b80208f331b843c245eb838e40a22c9d3a914e629e43498a7c83b307641c083650bd6466a0ecc3a71efe234c1d383810bd636ac11b82f1040a3f7c31581d90b9a008c2c9922d1ac2233a2c9c23705e218ac3b98fa1245a19f437d85930d7e254c04e818e804709e4011827283b336ac2f581d90f3208dc92a4799874e234c7bf41d9874e3dfc4698dab074e08141c081d9012a026c844897e83b317ac6d5823705e218ac393868b0f3201fc1d38205245a1afc33e88cf012e07643c880cc83b31e4456a81d9149d1e666d5807f074e08141c08fdf1f4248b43ca8799049e1b6c066904b119e025c04d8f8310c22b5452787270d1607626d5c2051f25226e06b91e50ba917ae1028381074e17ac8c287eb858e0da22f5c2050bd606ac7ae45eb80720e9c9168205119e0e0433e82c71fbe17ac242862d21da3f722f5c3a7040a00e491688cf0df617ac2f38daa8bd71e441d38fe70c4605940c7922d0072042c26382050d7643b413981c900d6109430782c71efe0b7c11b821305821fe400081a51a821fac3f38f1f1e32226c43f85ea9fcf0e9c163820507023f7c01c922d119e08dc33e894711da192c0ff49fb8c1a27ec325845096db09e45b689529fbb23b41394fa9801e00140504449889205da7c4c59f07e63f642ab858109f13e1e35e8d6e9ee31d942ca87a09d370e7414391eb245d390e2dd8409093d380610690e69bb71cec89092269b0b20941e14d7d850e4ada6bbcf6508450ef614083bc9a87479406b4d3d8a8a174a660c5b513d9322e26081230a6d2d4e3ad87550c1925662a2895895734a5c004907094e316e49174a3d86e6464c1e04a3786e202249229374946b0e4c2d7810323c522b62c588ad1a4d118e10282731f3e118c11c4a2981da4e52511c36d0b3a4632510c7cf1ed616cc7c4876c846b4a848af422d845a08d41b44a1985fa0be474d4a0b9ca20bec7214a05851a40d48ed49fd81e20cd481a815c93f719f4329860c93f34e841a184e893db162c2e949eb87ee026424549e3896e16d428949db816611543e0406d8b8201b2318cfdb0ec500f601e8daf080a18c43bb49d78cfe01d420e400d801a3dc24e4c00d266526ee0069352933700347c34991801a4a9a4c6c00d24852616006931492ff00345a9496d801a445a4b5c00d23fd259e00692ce92bf003490f4263801a098a4a9c00d2261253600689ba928f003455c42d5801a0b521b3c00d06cd24f60068d84927300348d1492d801a403a467c00d119d24a60068a70804700340114923801a468248ec00d19811b6e00686da922f0034902490b801a4842481c00d23ed23e60068fe691e7003484e48ed801a4232309c00d20b11836006860c80430034010411f80b2047a2f5c6130bd63a3a458c5951161235606f91528927037c0198492919b1b2486384f89193188c38386c0918b01ac019816e8f074a14410460780b24562301c03720e117f619a90528beb) (ReplayFast.packedGroup 6 0x4ca413f8187144a163c50085b720a20e6c4cb4255a6520f0440f83c91dd2281c4c589b7127625a43b2820304a93ba699483c1104e20d440f8f631b36253c75f878d12813afe2c783c49d1f16fc05993009c5b0e247ed4dd1833e066c1c782409b9f108c46d4dc38972154429b425f8662097a3bbc5ab0eed37066b7868b09d136e601a81fe9b6f3a3c80a861e86330c6418983689b431954137912c8a771dcc29d4d9f857247126bfc6010d85124e324805109261fcc41b9163276a424a6bec29f1f3d35ee1c9936089bf11dc23584df0b0d35ae004800502692d161be828f168a1dba527c39d2712293c9c342e385c6481a57ac36d15e922ae1d888aa95c70a0457149e38b4a367a2a0c54113c527ae2d689ea8bfb0db42fe415f8b2e057a445c155111535961ae8d649ac70a149584d618df24c0a036c55100d9322e2e48c8a8f330ed43cc43e3874a0f8a2fac59f0be9235601c88d49a9716ac9bd436786be0d9a4ebc47513ad35063548d7e9a4b10dc2914ce982aa45a2111c375044509561cf82549253093c49446518cb219425d6c15322c92bd6197920c95c70e6c8e84ad58c42350215ac365056921061b688409453188c6744a1d8b7648d250bc37d1a9528461ce80d093670814823484f8736157c2b1849d1012213c1a28d6a918f4f6c2e9431d93660c741c3c383058e0e1a359c3790edd0e1e0cf81a107560da218ec31d13be265c14388e8863b0c744d9838713bd0c764d983b903360c740ad8a1107221acc4634a11863a056c1dc81c503290c7613f86050bee000c48c838f26b2067c0cd8239013a0c7435f4003800623a24fec3b506d126ce13f82e08fd71fac74149ad865e0ac4971496f873216dc828431d833a067c18e48bd932602d44ff43c9879202d4059892a8793262c058893a870f0e9c3f5400380060e444888789070e0eac4d9438780060e4448889ac8007000c0058019070e027c6b083c9117a1e1c15648bd801600641c3809f1ac20f243c4918087930f247414885850602d4442438792de0edc1c38789117926fe480895d23de272a4b7c9ad070f1e244b78387079226ce6b0818e935b1e240c9487b86ee21ea4cdc2e50681231e005801904fe266c463909d014126a61b889fc9337067c0cd827f070e231c1c88238870f067c0cd838704723a0a4b7c1552119256e05c90ba924b163c51e491f838a28aa18ec3b5063917b639587290bd90e5e0d0819b07120baa171c7cf10d225620e2c9251232071451c82e3072e06740d0899b15c625bc0cd891f12b62eb43c689be923f0dc41cc88a11452247a4cdca1d033a0684571896f86aa1d7c19143979472249448c85f70016007430489ac85c728e449289190bee002c00e8609135a28e40e2896f123107161968925123217dc005801d0c120b8c3a081091ede28440e242e385c621da0e2c1c5046a285a171c919124a0cb40aa85ff0bee067c30481a1076e24443c6914f13360b8c4d489811ede0e5c47741c5873a0e644a781c5138d26b63a081091ede28424d4c32d071228c45d6897a933f207c13f83c092df0e2457149459b1e099c3fc4925923228e4492894512221e342ce8a3112de25ec1c489ad25be0a4c474496f8b3a2814474494592220cd44d6838912f61e345188d5111d124963c6801d002604c41dc8925128a0cb456a899e928b16741b88949073a414c8c689a8924b067c0cd896f0b6622ec076807f128a1c9c20088b70f6226cc49283c3071209fc11c49b3803a004c098819d065a4d3470489c092df00740098131077206743eb88b708f225bc196934d15c60e244d9496f8fae22dc23c868b0f9e20840cf819b124a0f0c13f8f5c928b066c1788af5065a24964b7839d128a24945d6c28f168a20aa4b7c59d06e20efc4108f6b12de414c4a293871249284650888ff24552bd60d0819b223d17ae19d85ea94531c9c4108a2905e12b8e0d0819b14370bb49e282ea92df25bc4158a1a943b0ccc4e04a19865e279e1b98d7b0ed926ce4d983331b9d268e6b1834b242d26862dc905c931f163c935492f873208d248fcaf5077d24460aa8a1c846b0dc411a48bd9ac206520e2c3af033a068409581c490c30e741cc892e863b1b8413a42e1800623a2129c58f0ba502ee129824b1d2d000e05d832d10c2279c50c831d05c203b4001897b13821e9441187c7143a27044a48117028513462a489ec863b286405d89e710c2000c196831d09a20e344bd89c10f4a208c3e38a1d1382252408b814889a328e405d832d10c2279c50c81a1033625ec4e087a5103e20847b187cf1ed6355c48c838b05e61c9c935855f0b1e4174512818712910e5e146903511790c7650c80bb13ce0cb474185f70c1206840cd831d072e25ec268828d078620843e787930e7e0bcc1c588bd917a2b8c48c44d18176279c18e897b1d060cb450c8397118e0f0c41087cf0f123a0c46386050bee002c30481a10336006439f86c105e60e2c04f89a31342134445ec9111aae285a42fc1fd08a10e5e2fb86090342066c0ca8193019a0e2c179873f1ac216bc1d9816f269e01fc50083c3104a209c3dd8835078a35f42c5898e863b14fc50c89e700063a0c00581a10336006418e8195032603341c585a91b160bcc05187270e760e5c66585c90972120c27c439787e648047d0932714720e5c14684e38b1e)))) (q (q (ReplayFast.packedGroup 6 0x1a2c267905e92f7250c4b8c94b030e246a4b5c333066a252c48d89af1222270a4b4c79113c1259e2ce83d707ba03cc9e68b1292bf252c4a1c789128525761eb83db249e166c81c49558d1635ea4a9c5bf07b20f6c0598fff1b35239e25488e690af16f40a883dd07b6150c7b888569287250c51d494f86e6259242bc8571279250e4a185bf1405250e4a188ea92930a4c12a49438f22170c2f2815107ba0f641ed8943129e273424d87c11096044c08b81191ee226d44e88949139d253e05989cc92871e344a180b3140525263af90f492874c0451949418d2611e249ec3dd07b20464289493b8b9245e249cc381212124ce49980b501622e02499cc2b01662d6a08fc657023d24ae0b28d1b021d24a605a839b0b6e213c82883c5068a46dc433492384c6184a48ec3c7030524666c782631fed245e3dd8d849223362c159838b06764a246b48073122214bc07f491185660cec94489bd0039242e88a841c920708141ab82b9047635f401d801c920316a406184fe91ff0acc7de44f188d613c481348fb9286499a47cc3db07ba1e82477c37f09d121662d2922b080203b445a88591c8122c62a48d27116222d42b4883509a123a61988333189523866328d090e5a347246cc29b11b1236e137807122110066017801891a32c4c2a48da4919f0e6c143905091970f440ec47eb8a121414729470986ba3e8a12ac69304a91b6e7298e5f0a0a395a328c89d035118ae315867f0041000e0018b528c43000c4fd4279800609e22bcc0030af10f8600183e0801b000c006461380062722306c0031321182600189848c0b000c83e45ff800625aa2fbc00312cd14be001895e8793000c32842638006098a1e3c00312a50e5e001893c870f000c49c431d800633a2170c003125107560018922838b000c48e419f80061b6a0cec003122d066e001890a81df000c48140c3800623e2041c0030c250086001860c803b000c01040198e12188483f4013809a448a005c4551439000e00982e1070e000c00581948007004c0cd819f05c20e3c11c93590016000c00e870701060f4448881928017000c3c6801305c20064005801d802618142fb838f013a4002005c013001607144ef83c70fd5006600982e1033e066c00c400b80260b842ff85f7033a067c0cd81ff0cee113c223800b0033233c11c838f0031002e2ff85f7002606740cd81ff0cee10941708605033e030c00581d50d7e416a005c5f70c121d0400982e10426002c00e845f013a03bc46840c38bfe17dc009819d033607fc33b8425063a0b841098605033e18247ae83970d7e059422f81c513be06240ec80c3079237a42978df49183100c5d643c98792236c46080b9119523462fb86090e82002c00e8109033623fc6ea8e250a5e38e2467c013033e066c8b08e82917f35dc81248bda0ba3d947a648618d8635ea1cac399270d09562cc8a3c80270954151801286d716e49d142d586e607862c781a18d2a3db2009c3d30026000c3cd401384aa0ed400983d3000622f400cc1c513bd004e0018a3900060f4c1ca81a10bfe09541da85f70c12054c16a836b033e0064009800b12da061c4bd8a3107a609544748861068225244ef832d0d2a0ed40ce819f03422d14527855f02263d9c19580ab0ef20782430c9df129206740d0839d149e00b49c38113103e157c8618f6312310f3e05985bf119d0e560e2890112ba27644688d5113c9095645f83cf072a0954001827f10c20f4c4c388bf00060f4c470827f000609541ca83cf117e21841e988d10c0a17fc2fb86090186276430285ff0dce272c2f390bc90c325a443088fb11de26744a789c70162247e7a68117242523ee4b4886106e60f0440f8f6311f6157c48cc94920ba270247dc373078220847b581c5147a1a2c6e8809d146235644fa48bf84aa0f4c8978911071e06521e7c3d3117e0f3c0ca48bf91f609521e7c255000622fc1e788e1031a23ee0a9838f07623e8245fc003117e0624470c96913bd22fe0ce8013003a06841d88996917b054c1c78fa0872b0aa412ac3d304aa000c13f8395117a22fc49989e5130e29c47b188671d7e272a45fc27f000609541ca88bd265222fc4ce89b7129d22fe001932904fe09541ca88bd0b1e24ac2dc93971d36262a1cac255000609fc1ca88bd91de234446088cb204a207c7b18dce872b0ab41ca86050bfe17dc304878d22490e56156825500061e3451589d306fa250212ac255072a0f4c156878d13a50e5612a8395117a23ec0c28986917b09541ca88bd11a2061445f48bd872a09541e9890112760f4c15687110e1a2574009819b0032031c4aa89ca872b09540ad839507a626fa1cac3d311a1095648c8003123e09fc4b48993204a207c402897104060e6c47080cd07720ab40098019018e22f41db89110ff2096c1ca86cb04aa4bc46c74969830e071248fc91f030e28aa48cc3d3055a1c4438680030026066c00c80c713fe2464477899d1302281c4aac0b51b6a385410f8000923323a4500858f00064ca413f85b720a20e6c4aa91ef12d224624ffc00b0032027c49dc16b122124ae00188c11266253c495827f204a209c41a83b9055a000c994893b1d7e1e344a04255800609fc4b48254936f16e474d42558026067400e81a104aa265e19183210ebe04c212ac86104a925064c9894113fe16fc74d49698006) (ReplayFast.packedGroup 6 0x12fc06d48f59b1e12e42e587f911ea14da478c75f0f3110be1cd91f4822310bc0888a2691d7130400e48dd866a268a45ec335073a3df2427c84f147912862e4819d03050f5e7c889ac8223246c08883d70941215e0498099003913d631286231af511269c8848a87af04441eb85a902a614fc2a68545147627a450f80470972171c3c58787135e161c4f08a3306da0cd4224894b11d60a4c1e1881f104e3f3c41a885707f61fe405584f514050fee2d48129033a030c1fd485788b2280c4fb881b8b1a0f12289c7f91276017c03c83c7018d11262e385b9073a1124089811721ea1d7c4e144a18a92284a1edc69516890f5e1ed894b11d6061408885450a9215340a985cb142627a450f89e10b5212e42c3851314660f5c4fb901912fa206c41388350941206e6c38e09133210144e143d986e6163c69f898e87af16a41eb83d9094a0fcc84584591e2a105c06145138ece10bc374879a87bb0f148268e0887b716e43b2858f02a20f6c1ee87f710ce128675f8a028693105c49d43478b5212e440d4047897216a446e873b244e04146c5804709fd04462178a270222246c1a484a114761e2c4f085131426215c4a5839d0b72162c1eb83dd266a0d1c4f6886910a204ec26c48578f1627844758787146600541968335066623c44d745138f1627843c38a330a2623ac4b580148a271e1c51985c70f1627842dc88bd1386441c3658a030a26215a45ec5b9117a0a4c475490d8b8e12e41db819d1b1e060c97288f58a7a154c88848dd8b5e12e439d81051037154c27d44a18222287a1a4ca1f0ae20d2425089e1030a252a250c5710b1e252c25089af11ba206a250c4a1065a0ccc478c9c311c70edc3af8aea8943128446ec5b71405230e3cc879a90b7130409180fb1cdd215e1ec83db09310d262dc83488f5710bc0ca45139092175a27ac3d907b6135e2db849a869305441ed83dd0eca163c3d0886904a50446088891a868f0f741ed85d309ae219c1a483470fed12862c7837309ad0446088857109ea12843d589e10226046408d88570b1e284c08985b507b20f6c42d87f90156144c504485b8232044c4b585b507b20f6c42d87f901562374471890490b700543c38a3290af16d442b85d310e61ec41ee83db118640c41a7834710b5230e1a8834910b725ac1df48578b6a26e41d7881b134a16d41ee83d90ba6219c42a930d0e920cec871481b86da0cd426b47ab822215c427a84a1085e064a316c72701b9135e1ee83db118e0d3c1a890308943046c08c81130b6a0f5c1ed8385030a135c49f89310b521eac0b7881b126e163425085d3011a21a431689271026030c10384650d160a9c11f481b8b520e143d5816f074a0f741ec85d710ce18b442a80c3261a11643a4833d064a4734064836300f91eae2da807f094224dc0498099074a0f741ec85d710ce215419e930d0e920c9419382b9039a0072316c3dd07b2219c42a930d0e920cf48eb44a187ae0f6c2c684a08a27238c2eb44f58ae216d41ec83dd0a261eac43585d6880b1b8493b403d872616bc01e88e5008213d4202862d1af51f8e01b919689af061446144a19036119a088c111085e0f741ec83db09ae244c47a85b510b633043a488671b1e3f3c42a86cb0a26044c3fc80ab0942243226bc4d70fc6215c4a548e39092126a42dc3dd07b24c347e38cc090af06142ca88f107ae0f7442b84d910a221a4660842f135610bc06688e290af15c42da89ed0b2a1d941ee83d907b6219c43988550fee1ec4289834f068e04ec1df89e08fc710bc1ee83d907b628b44a885b513da219c7e788550a26144408987490ff2363c05586cb0942282226bc5710b6a140c2c583930b5e131c21783d707ba0f6c4f6855910ce21a442884d909ae03b4393816f1af636bc6cc8d950fed15c62178a26822310bc1ee83db02a204442de8119127a215c42d87ab0fc605dc1a885710b1627543c58a2c885f10bc4b4483f88ae008241ec12d064d1f2e955867689bb17046e1442f8f1a23ac5198915030e10bc50185c509ba27a44e183af107a287c7dc812b0ebe441c2f291110a7110be1cc82f709ba0a4c1dc83d90666280c4f4891b085e0dc450f83bb104a1eec06c937100fe022405580b512fa1fe44cc8129040a2f5c14d90051f260d04758442f8a8e046c21781490f9620fa48ac915129520f62dd883c922b2454501483d87ba0f641ed8547085e20f47e78855093645dc28949218b3636aa48ac39d12a523c61eb83dd1a4e1cb484048e78e921442217c3d707b210ba088c5bd127a04447b048d786e20cd48b68d3690b30a4c8f044dd92be1374254885912d2239c25189f112ba061c48a485989ba128c4b483d707b6216446b878911e20dcc2cc894290b31e2442c49098236210242cc96909ba128c490897110b224224b8c18712bd24864b4895f12ba24841b9859912e124860c3892087f70fec900497b82561d7c97244dd89ba1e2451d49678b2e03cc9e6923e89bb13744bd85570a7e259c509497187ae0f6c4a1c693231e356226ec94312e225a4475898112d223ac2ce89850b82250c1eb83dd1296284c079923f0fa21f3c429882109ba1cb44d783b71b0e38244cc89c30ebe441c1598fb9025609bc1954985928625c450f89851426150c4b3498592d223ac4c0c4cf10b325744fb44cf87e6216439387e12722)) (q (ReplayFast.packedGroup 6 0x44541b480e105b638b415d863504c6261a31ac5a10d760904319803f0c6a043c24692470bc613da4c3cd410c250b6e0a98205076a0e3c1b482af0f1a0dcc4928987077e207c16d827f05262e2c1828c9085b726fc345898706e624941df8825112a207c7b1878d05b61b2c3798992937f081414d8d6e85b7261c0a98205076a0e3c1b491150f1a170c81f8d411f2a1c848de894705b6356c4c986590d1609f451e80ab0abe16549808b8685b7054c1c7809d222a0da416d824093671e3456888ef13660e64644820502aa38b43c6818711de2cd42ce92df18c526ce0c38155040a0a6c4d9892506e60f04410818707722cd416b83890682179c75949b39c5a26cc59a8dab18c526ce2ce8b34917f233c45f80870f1a2b4447789b3136f0e745c649b386e60f0440f88211ec63dac4c98d591365261e1ce8986936733546cd8b78932733e46cd8b8a917f021c3c680870bda233c0c38ad1117e23be1498d14917f05541028b350b3a4b7c45f839911de0f0c41087cf249e313c7168c7491df24942078c62917f478467145ed810e1e342f688cf06e6021c56888ef117e30d46138f8116ad22fe56888ef050e33ec45f8b8c91df30dc5688187166a361c41087cf0b6603b42ce935b00fe48fc143839b164e1c9c51e868b0b42179c2478d070bca4daa2f6c0870f1a23ba088c1110bd91fee08887fa90630444418492586663222477c8cf010e2b4447789251a2a264c1b98293078220847b58d5919c5264e1ce839b16ad23be56888ef15a21ef46714925924a061c5994925924a0dcc14983c110423dac6ac8187163524961cd818715e523be670842f1869225e05a86cf112d233e65a8791010d225e349828b112e1bcc1a283431ee522ce1d98182913b0a0c1018a168eaf449c069465788a2195c6d146f78d9e02d486646d79fae363a043c0871a250f5635a809d13dd07b61b9839b077620843b293870d2a080c36b85670445021e68b899307aa23bc0f680868aff0a7c4d941ed95a207b414690190afe0dcc2c781550b961e6467d8ce30b6e3afc828886910e60e647b587b11912263c40a83c30eba1d5c393868b065a0cd46b68c6300420a8c0d991b922863f6a2bfc28d20320dcc2c78c370736361c5939051124a209c39385b70d1620d466a85d70a7e15242a68cef198a12943f041ed83da2fd41c782d5840a0a7c1d981550b961e64370925706d23ec439083150ec507b656881ed050e30da0f6c3730b1e30dc1cd89b920a1021e68b88ef15a215fc68a828d0b1e4e1c1ed82d5276e1a541a68335116622d44008895106a4ad40f686f70bae021c30b81a90c72153444e457f9a2e23bc4c983d51a2a233c5fa8ad1052626fc1b9858f040a15fc4db8cfb0b6e0a6c6e049b799aa2724627457f82aa103c4db8c7519aa0e642db857e937f0dcc9d589b98b6e33ea467c37315a2163c46789b91746268c5f149b995a2163c1b988cf137227042d68293013a270c4df8c271806272675f89c7866a4d924dfcad10526163c1cd89a3137e2c9c4928c550e4e1a2c19a92c3002a160429f854d09ee0fcc66249c3937227046ad8c37137f268c6c38cef137e209a4e0cc2313463352467ccf9186a16dc46749bf906a15242eb49b98b1e0a4c3498a3d073630da477c8ef19690c261cf8308936f0ecc9168205071e05547ef8e2d06d2172c04e91150b5a356c51782db056a0f1c120845908ae1fe435d897f00c20c72127c29f040a0e3c1d98155049e3f7c6c8819f245a2db24dac09d2471119e03f83e708cd268e14986cf12512666143839b04063514573499391de06524c0c3971b1d25f60ea929e91df344c1ea8d1713460614568897d0f1e2b444cc85b71d7e26044348ae917e64c9c3e787bd11de23442e788bb0b6626d43458beb0e4e01fc0768993133a48624ccc999164907861be81e092fb0a744be49b59aae19bc5ec497d966a26d41c182d710d225f24daccfb23de2fd24d1cd1713460f524d7c45300fe4b0a4d1c185134526b6229849c93471e3c4d18b3493572fd46a88d1493472b4467d8ebf10d21f3c7b588bb162616cc337840108f201fc07687270d1626ac61889a3184526ae5688ebf10d23dac23c868b0f9e22ec03f866f162626ac3678d1493572b4405a8ebf10ce3f3c2db849d08a6341c9618ce2934b1f3c7b588bb0b66100423c807f01da1c9c34589a3a4324b0c4cec3f30ab64daa4ccccf91aa22f8a318cfdf0c61265e96682be93272f8c5ec8ebf10d21f3c45d8b1300fe4b0c5f5499186f24eaa125c0d90496034a1eac3d50325262e1998e84930f0e645b54981a74647b459943d59a26260468b8b8d07a616e42c783a707aa0f442ea88671ec632244c2c1c70f3a02ac6e2498195a2345c5c6840b186d25f675f8cfa92e32e3408b8c8892d70754481495f8b7e257a4b4c07f11c9257e36780b91ffa108a3eec7dd20b925761c481ab0566286a4a9c3831fb60ce41cb81b72285254635c8262826b039409a494b81ca0a744168d65026b018409a4943874602e49d0493f840a0a6c7c3493d81fa321a49bd33f17a124c60b8818e9237195c48d492788ae116447cc00312191eae17b903b141515c61b89272822304442b8815b0f5515c63c58a3b022215c42c8814f0eca280c2db88f910d2175248dcfe12082245602f87f892270ec43ab878481b7) (q (ReplayFast.packedGroup 6 0x35f44d88097145a02ac1e3816d09824afc29a845326f930de66f89fb078a21cc3d883c3050e2cce2a48c32860f076c98e89b519be243c2e68193049e27344fd83c510e61ec461b8306936b243c35a857f222a02742e681931982284c59987f9024605f4813803f091a1c444da4cc18d6a4a0a4fac9f5171132ce1498287187d1bfe47486fe986f318c6c38c54986b04b4092801c93db06ac1548f5c83b717340c98c35186e076c46dc8e9065a171c1c785cd0f3630ac15486ff220e1d7c7dc812b11b51bfe19a8c448cc333b462988b119b90c1e1e182871911076e61a8015186e1b241db85c70b9a1e6c615830705ee441c3af8fb902561c0c37f87050dc24b340ed8f091e0e3bfc78091fb0cc10c1e2e68c37186a1e6c2e38341060e363c3cc87030e0a3acc2eb828710e61ec46444307986e30d41db838f02a61d242eb886710e620343d883c304fe0a1c3bc8c89040a3ec41b481bd055e0c1c6418c7d188a27b46494c89981e382462048db842e0c9c1b188db047d076e1c781db00a6200a0edc23d047e076c6b34b338b8e1e642d6809d222a2ccc50981230ff130de61b89cd186a243c1278c5507360a1c631858f06e6413c2db8c75866631f2631c333192531561998c0e986f30d44e6890f18564a0c1278cdf0bae21cc3d883c3050e23ec6208c0f0e4e279a4e6c38f139906d611f823d040e06dc0da8021033a23cc25084bf23a530d661a8c36989f1c1411f4c37989632fc4588cac8e5b312c65f872d195930d64878c2b10b6499c618c995100530ae35186af00061bec6c74c278a7a14e490185810879308e001853c980716345604bf3900623921a4c5a910b645bc6c58a2d0692200a5f5ce0915512f8e56d872d153528ce2e4805f02f62eac2d48553146643d405f891d0186216c5ecd201218e0d1a5e2ca2d03252e8e2a48acc971b0d8c6a64b8b8d761aa40104a39947200725c3c58f0b162b3a30dc7610eb2186a273c1530aba139c22c80c296f305ec0c94b6b840a0a6c11c48afa22a03ec517838f02a622ba5abc6bd01ba1fbc12048af80be22bc4798fde915f28bc88a809d0b5a0e3c0a9805f0bfe23cc22c92a504821ad435d86a900421054245c4b1091622bc247465d8ec219725a9cd430bad2d2620a866d08a12d16094819d11e601f2516c09114592cd62c7858d19d90d2625c834926d904be2ba84c1025d24761d9891c96670e3c0b78b258066043a458c0f5116105f61c78153024604a40be831713e12bce2eb91e501b12bae2d7838f02a64b7412082bf0d4e12fc8a04a1393b24b345094ae9800e043a573d20b1a812a261fe938e947704a40bd819d147323cc6df44ed81ba44542d685c902a612e45d584ed0b0e116422b819d0186020c20c893a946716a425c815300be031c03c8586946304a409188f3145528b604b819c9457048c1c7819d021e02440b7857700f927fe102829b13fd289e87b91111f61281e2e480bf140e0f1a512c097143f00cc4724a1b821e007404888e4942f2764509cfbb021d282e15c83209413005c503c4c12281280e04b8a01835a08f24ffc38f2519200e048880293f7152467a49f780b241124fac72d16cd256e5478a6515ae256c56349f191e60da24f6c5b7115927a611c823d0c4644e24f2c3311fb927860d58f93047a1dcc8a149df8f4644746bd85f31afd27660088005021d2756093878b05b5274e0a982051256038496e49cf88da12ba4e5cdd91da6033c70849ab82a617fc8c2820725b925a69888d12927b40d491f412785b61e24093481b826a09ca093c1270f0e0b6a401c0970039049e0938d128bdb03540618968824f06540c98cb515a2206c4d589cb1a2a2b4416d83b70b5e0e4c5fa836f08d2338c67d81270786005440f88270a7e332c9888835146a0fcc1e285650ace17b46318803108e0f1c492c4bd1279211e3fc906f0a5d200e1f9815319120e6415885db04020da46c484f7127a442a2f6d16f0e7613f2093c9250bda28bc093446986de1634046869713a62f442b58469108e1ec440189ce93a70dbc43488730ffe1ec44e7c225069a4e224e4c0f5028d049e1c98d6906764b2c159820b024e26ea112c08d0d2e0892477c6cf21a51c7e38f80e70805206e568881b11de32d24e3c3b5040a054c96e83911b22234c9168fdf0d72098c5b6481b832a344c56882db139e24fc68a8cb51392318c4e38ce3103633ea4e4c3b5040a054c1c882c1081e3f7c4e4931717ae274635c86a70041273e68989cb996a2b444e58d14939b055419d81ab05663f6c24489bd253a081c07d801c939730dc4d18cfa9393318c4928ddb262200524e1c5b7016a2706367917293670eb48dd49ab936626aa4dbc37304862592390c3150e42393a4d9c28d052232ca4d5cbc505262fca3a3c5f30e8d264e15a83688f8b0dfc2ce86930f8a35624c3cc630e5a341a48fc58f0baa3f148d748cf8f9e2a223fdc2a925b11ece2dc87b314e118d61ce891e85b7345c16d88cf15a2021c3fd8373130e0a3431a881f1ec62e341ce89928fc3128c2ab87e093272e346cd8cfa930f1e341b98b4917e60e7414983c1103e3d8c6cd8be28ff7021c16d87fa917f165440a47fb95a21e340c389ab16691ed63da87fa8c6b26dc1e045ed866a318a16dc087119e17b445f8ad1077226cc0c683b50b8608140a9838f013a) (ReplayFast.packedGroup 6 0x3504001449b8b6e115424d44d78156135c49d449f8b8e127a47dc2872709127e3af9107093e14e2478c75f064d135e20384d691d3496c9e28cce893f1b2c203849e915f171c47848a987fe026c246480b86c645d23f7c03b21491dee6c38d2718091b765f18acc8d730dcc1b88a548b0b055c95f413d827a4cb2276ca390863025400e43498b0a29340788a96860f16e42db8a60849f3a8c17c8efe82fb082411f4169840a27f209ec5cd032604f42e6816902a6171c25c85a90b0e2eac1c783b7185605f46ad916f1b160d240488553083a17c491e831b09fe0aa4835417d82d2173409e8787175624a4183413d8b9a064c2e68169027a093c0be80470f3505f63ad87550ebe0e3c2e38153097216a42c38bab0b9a05f43cd86ff06821fe4276877913a223a42578d8d24021dec21890bf15ad093e1db85cd02d2054c2e384b90b52161c5d5813d071e243447a8d8f001e005c103809108b21ae409583691b161bfc1a0911d221625442fd824f0aa628948ad424f8b9a12bc802831b1016029c55d41698b9a05a40c941b58cea0aa43bc871282d305a448587ef036a1d541278c2b0ff21e1c1c786dd0e7e06dc4ca90a88dbb30ac47d41b590b630ac1db85c7071e363c38286dd0db230c40da47ef827a05a43c3851395b62b344588a9a82d317340b4819284cf0b7c6bd41699216171c1c781530b9a0edc3fc851302d2099c048809702da1e6c3f787550eb6146c4e885871af61074882923d132a26323f7c5cd12161fe4289826702da171c0a98d8f08ba4afc61842678b9a242c3fc8513027a2e8c1db838f02a6243c2d788e504ce1fbc4578d8e8fdf16bc1db813d0b8e054c46d85870982265436588e502020e3c0a989aa8a2744543cd88a9127e284a0b4c5c702a605a4048809702da243c4ca801d10b6274c50441698b9a242c28987f9076e0e3c0a9897b02d21e6c457826784ce284a289c7f90b8e0e3c28985390a6e322c3cd8415082e12fc40189d111ca35ec51587ef128a42a2485c13d0b9a242c5d18193071e048c5168129185628041548a2a8e0b1c146c74a2b847e08f401f88f2940330ac0958a2d02461ae42bb87a7168a499c5158527140128ae09586ff068228ac2988ef71c0a1de47878497158d28ae6158a019b1e1c14500490b8b9a064c09e8ba30b8e0e3c0a985cd076e048c51681291456242c293851d1b1e1b2c3cd85af2206482c5198101135726ac479827f254a09043458a3b88fa2b5a519c10f000e107449f80dd14631d14373490b945604a45168123076e0e3c0a985cd22fa242c51887550eb62c9408088f3254a09044e8879a946328b4091915b16f200cc5a2490b8246171c0a9852b0a6210546c7879b0b5e161c90586e7127e242c574841c945728b44bdc5cd11ca1e6a4a8c5ef0be617c415f906c8d730e3c5e2816e8d1316e498f45138a2614e2165cddf1c32380c1658e068a27363c88887f883b71b8c4a686e50d72183209ec5cd0326076c34484ed008e1e1c2e684af12a214fc4bd86ff0682144c51681651caa04f4719451392f60edc27681530b8e16bc25c8587008e2eac1c788e501fa23a428984a102fa081c29992dd0f463634512c43309ed25460ed87870d1213b42e684af076e2eac2eb886d0f76254403f8091141e12824a8c4ed02a6171c2d784b90b0e011c5d5838f11ca23a47dc86ff06823bfc494c5531b1923a61db85c702f601e446d88f5083a441c8de923c8d1317340c983b703b61a244e985af0b8e054c4748205127e282451248e992524c7429f81db0d121e1c65988e90156284c85a817b259a239450d807f00be035429c87bb0ebe209437f83c292530edc0ed868913a616bc2e38153125228244a88205144b28943fc8fb9145628b400388e5007e2baa512c0c104ce2fca4e9c6a7136b44146bd426782f6054c1db820525ba171c1c789d304ce251488391bc92a3175c43587c70d12076c4a887f91f72044c51688e501da1bfc0a3495183b61a2450992cd18622392494d115127e284c474c7f9144a28c2344c5cd0326076c485885b139a0edc3c385af0b8e0e3c0a985cd115223a429f931d13f632cc4a889290d96363c3aa875b13a218346bd8209247a0b7434482410b02116c04b8a2d100614d402f84a092a330841e288730f6231541e1490b90b6171c4858097145a2472485c38f02a60edc1028fdf111616bc47288af171a25446c748e990b630c40ed85d710d61f1c47280ed11d2044c0a248e98ff202ac47283b7132a2d4c13f89aa91b71a0c96848af8eaa1d6c4e8860d171a48f2454c85b076e16bc2e3838f013a445435e80dd145e28ec5ab87390ff208244578003184d076e2e681db03251bfe37f88da860f171c0a984b90b52161c5d5879b121601e40bd890d12761d6c02f8a332009076e1c785c703b60edc1838153097216a42c38bab0b9a1e6c474890b00f2243420e875f0be248f486491bd068e22a2485cc2b076e0e3c3fc84a1145a05f41038c4f1b1d23a661581db175602744f78d8c91b723a4638430782a6171c25c85a90b0e2eac1c785cd1ab645bc6c5819300fe02441db84a1069202ac485853f0aa6275c2f8923d0636479c27f827f20d5076e2e68193060e076c98e88db121e30ac0ed931d136a337c29f85c7071e054c4fd85b7078a219c4398fcf0f620f0c13f8c37040a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa9c1e5812f097201f467485a902de03f47458a2a80fb171c0ba806b070608dc03e85a9030a05bc07e92ac846f0a9c1c184150a6215cc6bf817d82fa1b9a0bac05500b245e2097c031000a06b4438823d25f2332a050c12d1b25019609e83830b9a02840ba80651f7230240c79115046e00cc21b812e846f302425886b524ce276409b413f95120702032c175014204f42e68065089610dc0338069181201f42768185222a13047f793a680cb05d4050813d181617341538c090aba12c435a870f22fe499c032806b00fa276488a41158b9204fa032c43700b2019408a4175827a1e3c2e684af014104fe09188f30e29028609e8c0b0b9a04fc0ba80a083830c9c19282b9039a13b20bac3830aba30240338069087213b400b817519aa04be544812e82eb0a9c21c83cb088a019c034848d09da28a400b84c11a7e33542e3890b222a3fbc29e40a1827a1e3c0504125864e0c940ee880a814304fc2e6855d024a02840338d928143049403f813f0b9a157429f8c0b027a0e0c0508ce9030a05942eb886d0f76019c57980d3100624cc8ce828b0f162d42050c125027e04f42e681bf0a4214740ba8031014105d629085cd0aba0f2c1c1818502da019c9568ff1046d049609f8c0b027a0a9c2e6855d037e0e0c21c806700d205d47dc818f024a04be2e3875f0a7a0aac09741258706149c0928be307c6009450d8c37047e30ac35f4175827e17342ae813d054e01a4033844f087214fc1e58c0b070605d467481850f16337c2e3887103fe06ac0d7812f0a7a000c104823f0d16175c4348f6b1aba1acc6b34175827e17342ae813d054e01a429f8c0b070605d40c78cd50246081c5a2823f1856116c7d341758226019c1c181851fde4ab4472919d19be2d547ad8d5d115a359a09fc13d0f1e04f42e68175181205d424b813d0796302c15385cd00ce01a427680171a7e335488a80df139627ec99180b319de04fc7014175892e109460585030b9a019c0ba8d930382140477f8f23059633147328ea305f2229a165c5011c220704791804b18163bfc09e82a71da6173424b806702ea364c0df84250796140c8878e3b059614ec262840d1d4620dc0ee81eb0fce00048338f3285970e0c0c282ca8a0307042e6849700ce05d46c981bf027a0f2c1c189fb0a76200c28084c1274d14ee0e085cd092e019c0ba8d9300fe06fc034813d0796302c1538383163233540c783c5002e081c2e4886910da204c3dd80d3016a19840fa823b0a7628e438ad2fd184214ca330c45107ce41846124501945a0b2e401816d1fe2171c11bd23d141107062e6849700ce05d46c98425181604f41538415086610ec0328ff3059608dc7088ed31d463c5c7998f350092091c30a86f103810b2e24b89fb087610cc20a81750b9a06fc212813d0796302c153838300ca3fcc0d5823704560da41658ce9030a4c8c0598e03216230c2165d10f01ca0afc88586010e2a1b9c1658cf9016a30fa0bac49700d2019c2128c0b027a0a9c28185cd139627ec330807d030a4c8c0598e031c1605d417b88a71bde07740f5823d1f5a11420bac9cb030a4c8c059817519de33142808dee80fb0f2c153838319aa063c103807d0b923e4c97e915a82eb044c0c293231fde02cc4728cdf02e9198624b813d054e272c4fd85cd037e01a40338c0b0cc23ee499180b31c0605046ef89db027e33ba4edc3830a6242cc5f183e28cc3125c21d8433082a04f415389cb13f6109460585cd00ca3fcc0d5866119d233bc0c293230166381c7018def1d22384a330c497082a101c09e82a7139627ec03483830b9a044c29890b30cc23354103823f225a15ca330c18511ca4c8c4ed86609b273ee40c7880302ca36460928d9e81431e2c0504497827a173424b8d95181300c404a809d19a9125e09e8c0b054e125c6c991591f524cbc09681651dfe399409d8e3a892f302c6c8813d054e366402a80570a724cbc3bc8e111e6e3c8c732824f1d5a125c6044d99a2b204f46cac2a71b274cbc4e54d91827a0a9c87b8d8580b2402408a4d7f945219f47d34d7791e615e26b3cc93271a2e5a6aecc0526362d9a5aacb5526362e226a6c5c902aa1e2c6c785b1208502862d880a12146446a6a2c5c710e2019498447ef93e61fbc11d4d3f802e002496684a09a3743ac2994d15835a07fa689c5831841341e0bd818e98170f4409e4b5596aa18746054cf999f23b52231c20516d6118c6df81ad24be007267dc3a7040a0e0c4f98c2b27761afa67cccf91e7a1bbc7a04cf98dda1bc479f4cef9bc636ec0678e4a99d3063c1e58f5e99c3055c7fd4cd5831e0f2c2504ccba27608f2662c065215614e208ac11503fd300602990d496a3175c4338f6316a216e482e8c01181622c46084b5196a22d52627ce2b1d6a04ec7264c378412007422d8bf2986324cc64892fb1bdd30ae11f862f0471309e8168b8a98434a441b44bf3803a200c03e4b5196be22c45a84be3824a23cc18c47fb8ce21fea5e2c0b501622e0a5bcc123057d0ba69c782e91fc52c966c984d095d700dc2284ae984ee077c3894a978aea3572544c12d024a13b2476c8ed004929863498a50949b0e641cd8a7e947306ac519c06926b9242e3bc890a944b1cf45444a01897214cc03190f493fb2e2c74649ab873221624bdc399073630224a2c64f0a7124a60d5929e9217) (ReplayFast.packedGroup 6 0x1e2c3af807d004a17e435f823e824b07fc11e89e90cda2742050c13d054e0e0c0078125039e07740504125827a003c19e82a707061d7c0128327024a41c2127c75924f9028617c83f10dcd01f62e391070ebe05f40508326801f0174064805d00361734007888f095e256a007c01b001e302c09e82a70f1601f42a9844f049e07fa03ec439027a1e2c00d82a718161734257800f084a140c03e8ba31c223c8c7518ed30c92424c89f8d2e887304f43c5801b054e302c2e6800f087610e40ff807d049f06ac28941ad89ea19da007c05d21b2173400d813d054e302c259818f037e0f2c30d83830b8e1e2c9af9203025e1de4035800f002206b42ae851b0b521a3420e923d0cfe234c97741ad835a39941278a7e8c3704f41538d84835b3ab4708405d827a0a9c1c183a9035a186c19e8d3f00b9186e0d6813d075217240aa82a70706061485a90a5059608fc11c8c2b1f263084116861b0d4e1dd4969461b8d7e18044cb42cb80a636ca0d6c13d0b9a06b43c585c9030a3ee41e882cb19aa0ea40c1812902aa0a9c1c1903b06d2186c0d58f9311a607fc03a836100d63534227807c8c370ea40aa83690b92060c0918fb925fa0afc40b857285970a9c1c18124835b04f41d485c9030604a4091818507a2055415383830b9a082410388f30c3612bc20e81ad027a0a9c00d8069006245f49af823d13c21dd4165910309720d2471d461b8b92060c091812911e63ee409745b187ea1aec0d786730c6d15e65e28c2d01662d7229ec44b0a7114ee2db91728827192420945218a92337228ece9721263b221f8c209233d0aee1d2902c83a3074415d83f106d113e61029293040a20e40e4826324be13b2277c5c70ef214f213cc29d105a074413c44c5853a08141c187ee85971dd43539140803704f400d85cd0b8e131416591070ebe1b94231c3a7053a08141c183d1037e13bc816818f171635ba165c4c5027a1e3c00d83a7053a08141c185cd07a206fc0ec81691842118c0c789bf0b5a445404e86a90d1a1e8c670892b139e496c1654463827a0e0c2e681bf003608141d3829d07a2076461084c50b8e118c0bd84f90ae6140641c890a89f3171c3bc853d0a6e10e45134463874e0a741c1904b1812060c0948462898b04f42e3801b074e0a7410283830b9a0b1c0b484c5220e1d7c81682b904c630ac1e884ef031e200c0e8883c89df3ee409584eb84de0c9a262c13d0706006c14e82c702d21e2c3c785c7074e08142e683d103b23084262818f09ce40bc15f92ef0be618042b986bf175a27ca273c29d20962eb467d44c5827a0e0c00d829d058e08141d383d103b230840b4878f0b9a1e2c0c284c509ce02fc0bd84eb0aa616c4346841d0c0219fc15f920913e513ae1c1829d058e08141d381d9184205a42e385370ef24bbc1ef8009214a07745b544e7840a0a741c183a703b2171c825882d03061b8c09189510d7e077411d44c5827a006c14e8383058e0e9c1e881d902d217342e384c5144e05ec90192ef00123632262c13d0f16061400d829d0f1e33ec7d4915885770aec0e9896a892f0e84344440d8706017c20a88f302fa30ac6a080030ae50c963118d2286370d8c07588f282fb44b40be40cf9c06033c6e942f98b8e441a092c1ad2529006e00d81250191019643a8c2100c904962e681bf0036014c09e83cb18160a9c1c1817b06360be46008069259a031c4798d7700e240b40ea876102490c862eb91e501a50c6e00d813d18160a9c1c181c105f3006c0bd85c90b9a06fc029813d07960a9c1c18c0100d24b3406388f31aee01c411c8f93184208b497782378a6e10e429e42178ebe23d20e0d2cd00bb04ac2e491070ebe085c193836300ba36842bc4065a5de14f200dc13d0b9a019400d81c10aa6019c03484ed002e249466a41c1827a1e3c00d8065027a0f2c60583830b9a0be47dc8237031e2eac3af81c085f3006c0328c0b027a17342d284b9054e0e0c0df8c090962171c2c38ae708b20b2c6748cd522fa06b4454929307fe13fc35e86bb09123eac3a085fb1fe50b2e2d285c702ea12e488a917d09d6139c24680590d76308a0bac4b9022a05d4035401b80ca04f41e58c0b054e0e0c2e6801b1f720b2c17c806700d219d40df818f1b2616a40b780c301fa28ac1038c370df61abc81691750042077420a865c85f31e547dc84b907960a9c1c18237031e16a45d5806b039a283419087fb064e0d8c18d861b0e3a1a8c27f8165047d0b2e00d8fb900ca12e409e82a707061734165855300ce01a40c78d930b5205bc07e8a2b186e483c7d342cb80363ee4032813d18160e0c2e68237031e2eac03581cd11e108de7dc80a122fa3e2c0c7401b827a1e3c09e878b0035045601b803309f1006e03284b9027a0f2c60582a7070617342e3812f00fa154c0df907100d633a4007801100b216a429e85870eaa107433f801b247901f62e38175095e0e0c15383cb025e12e4035807d022a14dc6748165059504561c182a70796171c097817500d610940df84b91a8a08dc2998779022a44d446a8075035613940008ad505f1045625c8533084a06fc26383cb0706084c165818f19aa045403a81ab05e213bc0008d3305f3381c78a8f1d0cce3a7a165c4b90b520d1c401919d119908de21d843303fe06ac0d7822b11aa0da438e84fc80fb06fc2e381750706)) (q (ReplayFast.packedGroup 6 0x10365f38d0509aa2ca21f6c39b0b1a16dc2ea905110ce21cc1408fcf0f62085c1df833317790ef61cd828124a10d1e6538c9f06020d1c014c1cf00510d1e65085b7263a17444338fcf0052085e2e491071f721b2c10b4301a65a0e4c2e48155001e00a488381cf1f7242d409c90ad1fb6284c472425f86de0ef210bc0ab0a7500a612f8029001e02ac10b8aad155e29bc5408a9f0b1a16dc48f839f0baa2adc4338787100a069c4778ab2842f293410b81a7158e16dc560858d0baa4144439836f0f623d34536425f8052003c12f830107da1e1c6508347078a21a44098c9f17960a0c6c18c1c87db0fb460c829117350fb6145828317910c0612f80c9207602ac180878719420d1c1e2886d0f76035464f808d17950c0685a90ad0156173415684af1b923a5c43a8e4b07da103418087b701ad10365cd808d18250c067e788050602270c0468bc8860332745e08c6d0d9e080c180825a87db32640468bc284bf103485a90ad0156173422e8787055a12bc6e483ed04be163467589a318490fb666c808d17cd0d1e65483471829097e2db889a8053003c014825f042f2ad41f68a830b1a085c2db85d510e61ec43c384630502247c548446394fa382453643ed949a2b1c2db8c0320a20dbc53d425f801e00a43c3825f081a0fb4007825f081a0fc61418bca84bf00a4007878708ba097c1f6c3f11839097e014800f0f0e11742e6825f09561094387870b0e061c4423180b51bfe37f40c98611076e40ec3fc8d8f1a7e37b4094853107da37da231c3471951117659a8439078a21cc3d883c318aa0e6c6c3925117fd10e66828cd920322f9a12fc5cd032a00a4007878704be10346508439179a0a0c60e443987e21ecc141834714ba2f041e280b52076219c6f78fcf049214ea206c28d050e2e9a12fc0290f0e097c65f80290f0e328400783f1068e16dc05a889a87e330545cd803d18250d1e64c91c71785097e2e6819300521e1c59a800f07e2097c5ff836f1a0a16dc206905084bf1fe41db85c702a6097c21c84b90b520fec271868d00ea01ec3938d8b068e1bfc1a081671d664bf438243f180521e1c2e3800f166a0fc41b9825f08720f0441388350bae14fc2d4817488730e641cd897b1732489460343f199da2ffc1f8840d87320e6c60843f1811a30a4928425f86e6097c61685b7078a4144434839910262e646c18c0684bf0dcc1cd8d8720a2209c2db8835049f27ec2eb4217950a0a0453a403d8b6e247a014c00f0a06173415684af265a054c7fa85c90f360edc81d87f90b5e04a412781a71bf23a5c10b84250872147476488371f9208dc250845d0cce00f45d18ec31da628ec20680291b91085e00781a7055a17340d6935f042e3b4c023855c849f003c7fa85cd265a1e6c2d787f920760edc0a984af055a0fc42128237094210e422e803d049e01fc0b2840d08a207d400082a71c522bcc761908704bd11762d783930b92054c25c80470aa6161c03d8714849f239411b85af0726054c01e90b3049e113c881807b254a453c0ff424f884a11444e581f5049e000474b8ec909263b0a21cc5c9082a14ac29885871b1e1a0c373440d8a4e440c22e8d8e87e31fe4094903b0b92003c15685cd035a085c023855d265e272c192c0311b190b2e2ff88e4854f4eb4659828b1835097e57980d9122e4c72127ccb3263900ee0dd803f0076239211bc031143d085e1a081d0835b4aac0d641d1a0ae07fa0d7c20503a1003e09e878f001d047e2e391070ebe13aa00dcc210d19003e09e800f053a232c08f813d001e17342e391070ebe1b94231811f027a1e2c00d800f035e073c18393410baa219c7b18a65074e0a741e88984839f04ac10b411f839e047c0d7813d001e17342d284b9074e0a7410281bf031e1a3488a84592112030a0e7c13d001e047c2e681af0f16171c25c8383037e063c0b485a909ce1a3481788db25de15ca08fc1af027a003c08f85a502aa12e414e820507061a3422c81c18a024a4c486411f827a003c00d81af030a4e0c08f855302aa0e0c0b48205038215cc89492ef001201aa0e0c5530f160a743bc88f502521e9c8ac8cfa823f07040aa838302d2061482585730f4e131441491bd1276047c27e41c182aa0e0c0b482af0f1606141d387790dc6322c4a886bf253e068c5548a5304be2a6a0d7c13d001e0a74465801b027a1e2c289417d8eda2aaa007c13d0f1e003a032cf6b00c904967b1812514c904fe5328a8f01722b1a092ca8f08462b1a050caa7271a298a032d187119d009697789f0801f04f4012800f01920a9c1c1833d0381003e0508025001e04f42e680c9037e01a402983cb054e0e0c2e482cb259a031c6bb807104723e4c2068065045902866008025801e04f401280a1074a0cf4034875f027d0286012800f027a1734034806709da130400b83cb19aa34fc88a80fb1fde03f42e3878b0d9216c44858236804b003c2e6802501423ee40e6806b031e00cc88a40a1804a04f44478f990ae501f667c8ad6804b302c007813d0b9a0f2c15385c7004a4aac3ad8d150ae6194c035805d80aa480a012c2a7004a07fc33b8c09064900961538383035e242c2b98c0902f9003e02e80c9027a0a9c1c1800f067a0e942e680a100d2019c0df8d93004a077411c836317c648a2012c2a707060cf41d280671b26093c09281af0706) (q (ReplayFast.packedGroup 6 0x176a486c029121a2b42495c58d030a24aa49bc917156a16340c2802915a224ae532891f842e2a3a48bc58d00522b442da85450ba621a43e7890d148e34dc549490d8f1616342da85450ba621a47b587cf121a291454e89410f1e2a62486d20714a51fee10587fa92070a1c7a648ff866a0052233c5a902de119c27f48db8a8a231a46cc2b3067606ac1758de51a6923564ff83c70a39234e0a9840f139a2d72456d3ab17d121860148ad0908b06ac5b5483da47e294a3d2c08d052203623b0cd690eb3082c11dc2b306764a242978af0835f2f2c4228cbe833f06bc81686af03aa067c94741af853e08141d7838f02a635f411d8091035e0da413980c1120517860558278898b03d426245db830a2992290c73b11fd116e22d8a5114aa2644522445ba57a0b5c54e43ed8052275210bc3a3138900a641e8759042e00a43b083b307da22b43c383930b5e124c0078153158231e45ee8ceb19b20a341cc87a506de00542db881f0a7e178429090511f9e12e402385630aca159c3468c530562176c100836909ae048c1fd82bf2216116c2f9886089af135c3fc48ad842e20f41f68493001e2b046768c7917ba1e9441388351d7e33621f6c7610eb200a47dc88ad00520fb42e688cf915e1e6a466c39d131520f61f68217193d1d862e683ed03251d661f6932c8d67338408443ed8d66061410b878f19d6003c1f68cd90b6e2f748f685770ec11ace10b8b7d042e1e3c67585b90eb10fb655e83ed0d651d660078bdd27463f4a353cb1f1a6e314a280c331139110361468468842f00a42808217107a1d6420686a7119622b47dc48cb86de1634465828d08d232444b78d0091970dbc56b8ac715520a3c4b746a7881a1d640148501042e003c41e858d0d4e22b4453c8a714f522b62d7815505f21b8c11b8a068d4f003c2c68fb90d4e229e5de8bfd17ce0ccc1498843a6ca0f1241ec2170b1a1d643c5883d156a023465385b717a221a440991ad0d2e32f241ec78b10791d6620682170a02173495d440d801e085c2e681950f160f761ee8aed081a16dc5e888690f9e3dac5ff8439928219bc53c440d94ea2fa43de8be487bb10342db891f0eb22d0210bc58d00521e1c4578217001e0f741b7803d051a406421c896f192500f656d803d158d0f76007858d17ce2ffc1ee8bbc842f1e3c4538ab5011a085c42148a78f1e20f2447c333155121c61d282691b8d20f60078bca905b0ccc584480b8d960be232ec2a30dbe4a1a310c0c311c914062e681930c4214043c5865d011a085c5cb465d801e14045a6462194ca14062e681930b72163440585d510ce3d8c82e886d112a21a4409800f0cba140404686970522247c8fc86f30d960be43c58c7e8a03003c405865d0b7216342ea88671f9e20b43c585b90b1a17544338f6320ba18845df850101662eda416c2f90d9620b45f3465d8f1e16342dc85d510ce3f3c32e82f90f161b2c4168be5123e340a416c0b30a75202e2e681930b721a9c48f878b15b51fee1d6909087f30fe422847ef86662dba3d4cc6b235e2eca3cac0c302dd1dd600187988cbb219c7b1865c8eb324dc5ff471d867207622f5c6cf050a078226ac58500390d6e2a6835b01b100a626a8c250bd61354014878b0df7163c67646cd8d9a4eda333cd51163d17ae01484d5001e17ac33385cd095e1c743ac818519b21acc37d88850ec31e2c59046fb801e1bea3acc02909aa003c2f586670b9a12bc38e8185001e1d641f68bdd0dee221458e43ed87da15dc55f475999ae2af45ea8d51162d1c760648b7b16ee297c5a38291016a0f4c6fc46fb8f162f7a359c78b158517ae26a83a30d121ecc05c8abc89ab17ac35986fb09aa023462082178b1a085a26ac6fb0d66003c2f5802909aa2a4237dc6b3001e2e9a359c58d005217ac33386b30f661bec8e3871d030a2e5a38ec0290bd6199c35986fb238e347c5e78b408df71acc0078bff0b1a1ecc37d818516991c562a48bee8df72bb43de8bfc8d67003c3538adb09ab247c2dc8a65030a1352353c00f14f51a6e62091af174d057e0af8bf08d0f175c43487cf1a5a211452a46678f1e00a226aca7b15b613545294661972a46bc5a5465da0ba3242324d38d18fd092668191af17c9091e12380bb817637e41248dee8c37186c20e41b98e7a041c0dc46378d261a5c5a746218d261a5c5df461b8d0e0da2123ced91d4e091c70b45eb8f1600a22f0c54d1985177e4798bf2844b0a4411244e78b02139a173c2e7254916c61c48b8c8aef16dc9d143a5874a24e22b5c5430bbd0c4e18992e88a63003c4ea4433886639da28ec20511b1144e1d685ea83b30a740ec45018b7227e2275c67d0c41139e2bb85e0898b15143d442e185460b82259c3b316d9124e1998c7888bb0e6c1ce8b5c87db003c53943478b1e0dcc46343018b220dc4463402980523fd210bc91f235e1a6c2b5913c827b15245974029805230940148301068e04f466c85b719da163c1b9839b20a20a045ee4029827a0d1c1808029042e2e7c61790191509085e2c685b70baa219c4398fcf0f62085c1f6891f08b90fb65d48c1106de49ca014c13d068e0c041f68d050926175c2a48029158a40645f0449390d221cc7b587b1235e361c53a43ed8b1a16dc1f685d506e60dbc43388731f9e1ec453e8217050e3d345df44638712019222ece091731) (ReplayFast.packedGroup 6 0x16345fa85b50ba6219c7b18f611699051e00583b90b9a1e6c0eb858d035e151400585b50ba621cc3d880bb071e00a416a81db191200a42c6800b017606bc0eb81db071e0b542c685450b6a174c4338f631ec221cc3d8886b0f8e21a47b588131f9e0e3c6168c41151e11543b2898f0e4e234c602877b066a007c619834f0f4212d40a38f7b08cd076e2a285b50ba621cc3d881db044a324c4818ada844b361c5f541db8736007c4e68c6b1b0e2a6a0ebca15001506be01482da82230e246b440bba6fe002a032c2911795002e032800b017600a4093930b02221e1c65e8bcb011a0a4457941118b6a06ba05dc0bb030a1e2c3c7800b07b901be03786e70caa0f8a045c9550de5002e2e6802900ca022c005878701760554257932d0b5e08940888d8f0d96076c15541118016019405d808b0b9a00a43c384af265a089412081d70b5e0e441db81551f2a3f44088820502d248b47ef8721063909060038005012e0b2a088c58d00ca14c42da85450ba2219c045800b0f0e3f3c0888cbc844b075c2e685310a8a1e1c1c8858d0b6a174443587c70b9605541a086ff1dfe156412086cb044a05a40508d89175a2392112c58d044909061c8858d0a6215142da85d110d61f1c43687bb0b960edc0aa8d8f1e0a1d24120816901420c5c4728e5500fe34c2120c58d0a6215142da85d110ce20347e7903b1d3a044460c8c49192209447f541d78f0e0e442e583b702aa075c36582ab040a05a437286e3205a0ae44e880211af618cc39b88c104810aae2c68531044b15142da85d110ce3f3c0888ca5272630620ebc5310a8a1e1c2c685b50ba2219c7e78cbd24ee044660d89c3194d002e0458065017600a4487932d071e0b54298811103ae0e3c16a8c1b071e0b542c685310a8a16d42e8886b0f8e219c7e78ca718e24e4c05a811b0d96002c15481ab1b1e325c0a48675065a43f20ebc58d0a8a16d42e88867101a3f3c6538c1b27261b2c6c7874918e2312c08d830882234cb44e6932d197e0e3c16a858d0a6215142da85d110ce3f3c6538c1b272602d4365800b1b1e0e1c08881b5192d044629885b50b1a15142e888671f9e329c1c782d518364e4c3658d8f070e02d4005849b0e221c3c3658d8f0a62306c65386d30da202d417b838f0a8a16d42e888691ed62774625856b06f232b43b68bab0e5204443959183106213cc43f90d7044a1fe40eb8df0844b4b340298d7681171e2c05d8185070602ec112806500520b542c685310a8a16d42e8886b0f8e21b43dd88690f9e172c1db808b032216342a285b505561742045c08b0cde21ec6988c6b03b20cb40a442ab967a2d044348f6b23662c0a125c383063d089605d818500ca1e3c112824b15f2163429885450b6a17444338fcf0555092e29885450b6a16342e888690f9e19bc1258c40863f06ac19c9022849716342a285b50ba2022c43687bb10ce3f3c12593928557270c59e4249870606ac19c8e80844b2ca429885b50b1a15142e888690f9e19bc68240bb80ca17340c9878b01761e3c362858d00520b6c2a285b50ba221a47b585cd095e0894330863707a63b5c1488b4c844b16342a285b50ba221a47b587ff10ce3d8c4e29151069a0d0c1248225115902ee3c582ab032202ea176c727044d02ee014878f0b1a14c42a285b50ba2219c7e785cd095e0bb405d8b85172a270c5af40bb8b1a14c42a285b50ba2219c7e78765170602ec4e18b5c8177115406485b50b1a24cc5ad8d4722e6126c81883d30a1a142c05d8de31c360c7c09942ed8b1a15142da85d110ce3d8c6b889c51a7245441a18933275630ba155c2ed0f1e0aac5cb858d0a6215142da85d110d23dac5c991b316cd0aae14e8fc10f1e163429885450b6a17444338f631a721dc48a880ab19f609e403f8c9105561922176c78f0a6216342a285b50ba2219c7e78f6305da2e0c5ae89c317250bb66b88d39016630b2155c58d0a8a16d42e888691ed6204c8d993ab0d260d0c8d689c516c101960328ab4828f044c28687f90156126a032c065028e1e2c0c288610a8a16d43c7858d0ba621a47b587cf0d0e290421c8a7c828f0194430878b0b1a15142da85d310d23dac52b878f0b1a15142da85d310d23dac4e283430b261dbc56d412f87560a844c240a181da040c07e814702262472032c06501422ad4014812f030a163456885450b6a174c4338f630556064452c42ab842e2992097c12f03230cfc0ec412f8f1600a43c78fc107a6172c1d58389067e06ac09790a714521afc6bf8fd11b1d028655a806503222184155878b030a15142c6878f014216342da85450ba621a47b582ed14b646cc53342ed8a8a16d42c689c5271a0d0c9d58aaa855721842a285b5053a0e0c3c7878b0b1a174c22d8868832300a4486892b15a101962e685db0566019438e840f1116054c0c84065956a176c430878f00ca089c39381850f1616342a285b50ba621a47b5891714c645ac533422787620e24159815306d2081c91e8339253a254c4dd82ab00c240a2032c5db10c21e2c1c483390f1e16342a285b50ba621a47b582b3122e24dc6b48065044e0bb43938adb173a29843b440658672294c2c685450b6a174c434838900ca2b6a49bcb43147d245e2da858d138a085c1a18a9127562a322edc58d005224dc48b8ab504f22b4405585b50a8a174c4338f631a72)))) (q (q (ReplayFast.packedGroup 6 0xe3439d92271b161ac4345807f15c62f9c4d18bfc833b06749bf84e3001e0b6c1c58adb0b1e002c00c85931ab621a45548acd10a22362271d30f07362b6c5638a7b0b1e16dc140800b09c6413c3938ba326be496c810463797d247cc595463397fe47cc5a0419da6fe067429882870736415468289a30016330468f419d850e0e6c2e6819d010e4154143839b083224446c5807f050e341463180b50d550676143839b077205542e680290b9206742c78d8709c6209c3938835078a093c317c4b922de4acc6c5419d850e0e6c0ce841997fe3414688836f0b6e162c828419d805228bc42d85c9077205542e684b922de362c667809310ae067410792b308ae1cd439e802108321d6c901460d8d9e07822edc9890921166e2a685d68b270ccc2da839906e6163c46d458d8b3a235a29dc36704e9148689685ef1f6914362ce93868a171a2c91944b3891a40ac1fe883e89370d5c743449381be423a234cd6b0e85119e910896888b702ac29787f888730e3492c43bb89721a32197c77926c6098a18ec5ab0a260cec18e832f26d1088e1cc836f077620840a78222881b115c041422381e20ac4111432f876a1ce419743e38b961a9435b831d0c26098c3b9901287bb205c4894223901e1f3c0b0815d059e0b4c2b2821f042a088a1c8c6b70c190cbe399832f04c640a470081d301dd0e1e0bb8f63103e4e221adcd4b0b561b8c372877904c6020c25d90a10efe1ddc27f836509010cbe3bc8e01072d0c7e3e7882127110c7635286b7072d0c061b4826b065500ee1c985af236a00ea0cfc19f0845036e00180da84f316ec8e7425f86fe288212bd2f32109094e1cd832f05621e0c12f408f8b361a5c0478d2d229a46b2128c3970f09089692f84b2834f0cb44a7410182a60e3c0b440af87122112005c101035e02bc0058029024e15143c381a7193e0ccc560801519d5069e6368493034d06be3c58101801633b42e68029010e002c057810118f2163c00c88730f62382464f4101835e06140058ced00162c7c08085cd0052021c9a1801910d23dac200872708f21a2c3e785b301da22ec03f8d4f1ea5075e03f80ed0d161c9c6a74101820200a44ea800b0f161e1c13c41a798da069c55041018016040401489d5015e1bfc64f8c530a8a16d463c836d07321bec4634101820206140d7c02913aa02bc005854516fa31e437d938c820302bc005802902021e2c18e41018dfe338c2a285b518f2327c1cc8301163d02be0d785cb015e054c1d8800b0052075c129838b056635a409382250f0e241443987b1193e0944965888b0ea6082c6bd86c30c5e0bcc08080fb003d094661289cd04a1089612b80af035e094c4888cdf0052075c093801910e61ec41c58d6900161d6411242798a8a09e464f42538016075c12987870052049c12b854504f1095e0eb82568597163c40a425383ae06bc057800b0052173409382530f3509e61658cea84a7327c13c8c9f0a8a16d401e8ced18a62b045ee8253066a0a349b242798a8a4e04112cced1582361c61241d7835e061405741af9fea1e2c0058b7d0f1e002c05781af120a219c7b18907074634e405588691ed6075a097c33d025d075e6768ceb184a4edc13c8bdc815f002c01480af03ae2c7c18f895910d21f3c1ad8f51247e03b417b833b04490d6e3c58c9e863f1e2c09341d7815e002c014878b03ae2c6c57d8b0d0a8a0cd43c38b1d002a29220ebc59103ae338a057d32d2686002c01482db003221a418e8b1f05ee02ba18ed3430052002c0eb82da8613044c3a48f8c85972b0447f8c5285570f4c7fc42a7904e20d448242578016327a128c3bd17b9089663c852119b902be1c08ced015e31e20ebc01910d21f3c353419f9eca097a05dc5ff02dd00f614f83af071e0554102819e803f14bc48e40198b6a34f2005c0bb00161634014803d03ae1e1c4ea801f0032232c45341a7802a324200cc00b017600f40eb87870052275400f8393003102de15381a68033241443987b1016e0064112825105260a3c53d425187860cd412884690ec22eca128c761153508965d3840d151d006648288730f6221a440987ff10ce16d42c68bfd1a022b5c1b78455051a02341e083c320c20d6c1a6834f06a20cd411087f7096e006205bc3bd17ce2ff44d18a7a803f241443987b10a8a007c3c380b7044a094412b827f05262aa497089c71535095e1dc83c30dfe0a6c4e3425198aa005454742258f0e324461f8f4d25c209fc4e38c68816f02dc1448f4d18fa268c55440b79922240c56b401f8f0e08942a28171003e02da112c39303b7054c0b482b911a902de61f8a8f002a234c19a8c04803f0bdc48288730f6221b444a88671f9e20142da858d0736007c0ed822508aa27043678f4f016e12642048289073641441a286f304ae18440e14225939a316a0edc9cd18d1051e19d8a0c807b002c2c68029028e0b6c2da85450ba621a44398f6b0f6246bc1b79273077a324c620803d051a023423483c323ce347c19680ab05461e720a3c1470176002c1dc858d0052173499381db05b616d42e988730f620944112879a84a32ffc7048bbc844b08942c685b50ba621a47b588671f9e1ba42c6869b17fe25e45f386e1102a263c34c868f23ba02ac05f853b093608ec32087a90daa1ca43da42258b1a16d42e988730f622ffc6c38a7a83b7) (ReplayFast.packedGroup 6 0x3014023852100de06bc2e6878b073e021c0c285db0c1a163c00c88690f9e3dac57c88bb0b6611e40eb84008c1b1e2c62045db951e173404385450b6a31042c785db00321ff48f88869134a2e822edcaf70d9a2b82290c78f008d0e7e0c2800f15f22a3c5d391ef1859011e037804718350dbe2fd869e857f1c8c15f406f80de2a6c306806f008e18bc319869b0a621e2c31b88691ed61f3c63585310a8a002c2da858f0b9a2c0c62d85db117611e41b7839f00fe1a2c2904637803225642c78b048c1b01bc023860d14d62a4c3c58a9d0f1e2a642bb8a948c1b18dc037932d0f161a6c306466180fe0fcc47e460d976618343308b050bd62bf234dc637279519868f78c5a8c6f0614319c06f008e312a317c1851895183662c8b01110a2ec22f8c1ff1b724bfa2b7c91b1f36363a27fc4091c862874365856f11ce363a23ecb3d16522bb42f58b4087bb0dec5ff43a58d9e0a1423e424b8b020e92124c1b3268909066d28632833b2b943668c9082172bb43668b3c80df09043c783d107a6042c0c283810b960edc0aa800b09fe0acc71683dd04960924037923d040e363c1cb875d0e7a067493c910f235513fe00785cb076e055481d81ab253207fc3fc899524fe4aac96690a911e63f7c5c543a58b4a267427f439f85d221244c142e9816a1272133ca551482292c2f58a508217002c3c5810b07a20f4c133878f14f62b5c1428ac70c1a2b6a133c7790f1e1d242e5878b030a0e041db815504ce0acc1de83a524ea27542da85450bae219c43488550f9e0ba42d28587096a145408987f9265645c2174c5450b9a15641cf82e91dc50e7e2a2839f17fa1b3c5f3439f8b6a47b459e86cd0d9e18da133c26705d30a0c1458bfc84cf099c2e682e913aa3f447ca85b50a8a1b042eb88671f9e0e7c5fe8be7016a1a5c36789af0939148622992c2873f15142da91ed167a1b345a042e98b4a172c0aa820f08ae000c39e83fd24b63f540838d8c84cf18bc145826717ce1b3c17442678516099c36789fb0d9a175c426863685d32cc431782670e2a1a645f3426784ce27ec2a48885165d099e2eb86cd10d21f3c8f986370d36080e1cf820283c3083c3aa800308b212cc39e8f83013d042e3c58185070205546c7878f07a20f4c365806f02162b5c0f0828514f507860f08a7b111a2b6a037c06f0d0a0e92085cd8f0a421b2c81d810b13aa151413385d710da22542f8828b0dea197c0ff899515e6074403f83f3248e123422582e88be317c41418bfc8be315145a980b51a01099e2a285b50b9a1564317828b04ce3a6475a82fb0d3647c45de410ba076363c40b86cb0b960edc69f8661166218bc14589950be207fc01a81b30216007439f82ef06c61a9c35f86c30e2a1a645f446c3811222144fd8af28d7f0a2c468888d17c21c5434c46a78c5e0a2c34d87ab02f636fc03f813d15e519866c785cb076e055410788f508b2115c094801d0dce06c495581fe8c5f2ff43178d03110a2cfa317cbfd167a23444428cf28be3205c95581f50dce17c439f8a330ced0fc656c8a5116262b2a0f0ca5514a207845204267966216d42a2826702361a6c8f88661177d099e2da85450032219c42a88f704ce2c8c8f88be084cf02d459b4241808e17340ca83f104ce09043cd426784ce2ad2273c0ab0941099e2e68195194e0fc415680b70f3616bc1c585cb076e055405a84e7024e15148f3807f11ca362c07d85591da637ec2578d9d0806161c93a89cf04cd139e2e68195194e02d41f880b70b9605541de84e70bae219c4028c71179632f41cf88ee87e317340ca862f194e0fc4660800a87e32ad42a285d710da1eec3538d8b00fe0fc495b42038506080c2db80b521a6202440385630d6320d44c1462f82aa172c2e681950f0e021c27380290a6218bc6538ab50d4f0fc43c38caf0d3118be51785cb02aa362c317820f01261cf422b88f889cf00a41c5853f263a041466784e7041d125624a85408d372c2c6488b070c1a2b9234cc0b51a86260a34bc0b523cd1a3e5288a55276e2902343cda523e519865928bb88c930ffc1fe88f88bb7316c3678c6886df316c1b78c60887316d44dc43bd8676238a1b7c5b716490b2e1038dbe833b27f40104047833a30140ce8a8f033a0b2c324838d077205542e68ba706de0a3461685b723de2be42d7800b0b961e1c61f82ad008e30cc599858b09a200548278869065a31541a687ff0566238c6b483dd0872156484a8d7b0b0e227c20180fb189d011e1dc80471222049c62a854500290b2e0ce8171188230b475f886910e61f3c4288f6b0f620ef429882cb15f2164c4698c0e85973dac4c7872705961a2c3e7858f1ea24d6c076807f1a9d0ef6620898f0e4e0b2c345858f02aa2e9c34d828d23e630941e18af90b5a0cb462a838b12223f6c4719199166630cc84a82db01da059425b85da833b0ef40ce86608cdf17241c98155146a083c6a589268cc32a6c62d89a30f0e31a21dec19d1536067414383bd10e61ec48128c6a877b067462d8ebf18d5093e2c7859116090676127819d0c924dfc3308a7b27020ef2330cba3008e4082127c24f033a19269bf8241801609041c6809d222a356c07d8b57132a23ca271c0312195093e005819d26fe138c32483bd104e20d4127858b19ea268c3c38d0c8c932f9c4d1878717f9093e1e2824e89c7)) (q (ReplayFast.packedGroup 6 0x271c2ff891d131a25fc075826d096a130c6c787630e924aac0a28503262217342ac87f10351042e2e680f70f360b04037815507660e340148503063a1fe40158753021604f4380838d028b07c4179413d858201bc2e680f70f360c742e5838d0052140c1d98155028a1fe405f80c1032a17fc51789c70c1226ec48e898d12fe1cec3f887390e6604f4075826d0ab24c4448c92ab096a1d240d4c19d1922175c2da8f7710cd0676931815f82be1bb43778f4482bf3d243788f46828b05ec0148503058201bc2e680f70f360c741d9802b071a05543a9810b0e020bba085c7390e6603bc1319286820f28bc0ca40f787a603dc0af83810052140c160806f0766055419f810b01fe0f1c08381b105ea06e424482eb0e6a092413187211b1d042e07b82c100de0cfc0c281d902aa17340af80c1017e0e0401485b50a060ecc2ac93110f162cc42e988690f9e3dac0d4810b09620514034897e828b0cfc0ec81850b6a2cc42e988690f9e3dac0d4886b0f8e055443880ab07020d8c1368d8f246203b45a981450802046c0ce847284930d8c15b826304e9057e0bd80f78ff20cfc160806f054206140ec83810052140c1d981550b9a03dc6b58dad0056057c04f875304921e2c36092c30b020b646c7827710ca196480582ee85b31de4392826281ef0a8407b81c703c31de413b415f8052140c98885cd0ab20b040378113067e0a840c281d9070216d41d981551ad636b4831809f00560bbc39387f10f160a141b48b312462174c6c7886910d609ac3e78f6b0f8e06a44e584b1089a10940a4815f0b9e3b8476f8ee71d323b2c308888082bf1f3c5ce83dd23e62fc209ec3b302aa1d4c07782ee80570d8c40d402980561e3c014402b87da27542988029058201bc0c282d902be00ac09e85a5097217240aa868d08ae0cfc0bd88f501fe1d6c3aa81e1078e18ac17a4227897205542d2868d08ae192209ec2c100de06142e6813d0bae21a43e78f6b03520cfc150817b0216089c2ae410b8bae399477f8ed30276042a113c2a1067e0e0422780c1017e0ecc0aa844500d22634865897f0ea61234134928b03fd06a61f8868f14f64edc1bd8ace805700a41c082c100de173401583390b4a12e41d98f5f02aa1a3422c84a1020e089c1ff8fd512ea1cf439a82631b1d00ae014815f05b214c4160806f07663d7c0918381030a17242e683d107a604f4015855d03524aac33b86270c4621bc957848c83530ecc7af812903a245640ee89cb277a29ea015c2c100de0ecc09e81550bae21ac3e3802b035219cc03484a1041647f47ef8262835310941d98f5f058201a42509063041647f413987790a4100ae1d98f5f08be05542938d8f0056110c3398d6104c6123415b8fdf0ada065e10584a080570ecc7af85271b1e109408981550582111403481450942082c1398fdf03ba098c000860f005606a43f687e7202221fc6958f19032e3c820afc15f0b9a0b0403784b1018202fc2e490f908960f22085c401021611ce59f829115dd100643487cf0b6609021e4c43700d223ac29a433989720ecc7af8123025217240aa855308e6496c1138a250ea61cd401083c920f1057e01482d9070206142e48531058201bc1d9815507a618340af820f044e1164250415f8b9a12c422682c100de173409e85d710d23dac3e78b3109620ecc0aa8441086e01a4250820b1b7e47f41398fdf00fe11fc0ee82631aa60ce4393815f0d1e4dd42008a7c82bf175c4348f6b0f9e2cc42e791f302be2f9a2e7caed26ee0a4459f415f8b6e175c43487cf23de173c0af460d8b9a112c2584541a1ee0742290c1dd1e7600047998e3b0c7600ac30b865086733b7c7628ecb1a7639e216cc78b005104f65d1871513f647bc09e428580c615ba05cc20b1b7d00a6160806f0b9a049c01480b90329089e25c922281730ecc42d8a2f078e41bc250406f817201bc04380470a8a089c1d191e9120d089e3c78227050a0b640058d5b1f810b662c7801910d23dac5c993b716990a16113800b0b9a0a146ad818e850b1e2c5ca85450a421e2c5a782851b1601fc53386971709089e3c7800b07020b642c7801910d221447b585db0a820acc19c8b9d169a2b7488a822701da1c9c26d8b888a83140c2e685590266163c00c886710aa2e242a285b517261bf45328f8d0a820a2c1e993be8bb74edc5c942d98f162e5a05cc9d501720b62277cbff1a3e358c68240b980de021c023878f017111ce66782df24b502e600780290b9a063c0df85c707560e8c2dc8381017212e41078d8b020a115c84a847325663f7c7f1873d0a7e000c01085d70ae6194c4338b7309dd02e63c585db017117ae9c68a6c8bb7163c3d98943158d02e600783a30b7202e40bc8f6310ce13446878cf71ac62fc2290ca67169e1a1c56f42d980de021c023878f1f82003c16c8b4c85bb0f4c75942d98b8e0eac3c58153001e00a41c085210972362c082820f2566115c93a873d0e6a000c01082d905ba0f4c2b9864b0caa07fa290d323172e14843668b808a4317ac5c940b9817202c4564439f8b1e162c68742ed8b1e162c67b41d78a8a075a043c0871809075e0eb9150810f011c043806e83af3fa44c140878f1e002c7e0878b16ba30fc62085b92746163c2ea8ba710ce21a42988d5b222a3d8c4288c3301da1dc426d82ed181d01be7fa804780de) (q (ReplayFast.packedGroup 6 0x29942c7891e868f003c16d854515b6175c4338f63172e29c4620432b8f1e0df41c0832b068e15dc1b58b8286571e3c1958a648703163c56b8c3f17260e8c07f8d0086fb1e3c5cb84ef18810d1e5a6840b174d085e2c782e3042d0cfe4338f630ee2324219cc0b30eae405a197c54d0d310c7608d85450b6a174418e886a82630154098432b951e2b5c53d8d63158d0c8605993d0833f067c547431d8f8e0522183c29f1f610bd635b86a500050bce19a839b068d085e56e821715f10bbe34089b485db0e841ce8c7085d316dc17441db871e076a175c5971b510b9e988846681b717cc06d42e1a65e4722037c2c100dd0afe07482be8597025416542df84de13e216cc47709e10ade2d48bd883db0a240f642b586c61c82152c17b12950a5e12f868b00fe464214acadb23de3412136c709234909ae1eb8399258d092662d8d2719e908ee5b28b610aee2da20afc15f249507be7b18c41084634120f4c3b10655076680e84348397169427d84fd097a0ffc48e41b99cce3cec2838f2c83433c0c10d8eb282fb0a3c421417986fa06820bbccbd274632fa0afcf65142104161598af081ff02cc34440ef97062e5c5a685771725016e02d8fb681d705643fd4029854626c2013c5cb1185003601485cd03260034160819100dd0036013878f0019009e2e6802903250036005800d0b9a00a40c781051b160b040378193037e009c4ea8545058201bc00685cd0052064c0df818f1b1604141e883d3004e024c51780eb00ce12c42ad8eff1c7604ec02a8e6481d7007484f80ff0f3a04ca013c5a50972171c34692b308ae1cf439a800304c615ca006c0290b9a44bc160806f0b9a06fc014819307a20e043c5818f145e003401393230b721c545d189fb016603ac14893a30b72226c92081b881d70e7c24b8c9080bb171c29b85330d1a044c20384530f8100361da82b30f3a3f6c0e38513028e082c0069230804f00a4013813313aa17342ac818f145e16b40c9878b070206fc160806f076a017405580ef02be072c20f92150c6203aa0afc029205e17340c98381037e0b0403783b500a600740f4820b0efe09d2075c0eb134d03be5c38a650232477a075c5d710ce21a47b18f6b1a7200a411d405d8052009c09985cd031e28bc0c983d10f160e04160806f20de03ac0e4898d00b903ae2e68029031e0b04037906f004e04cc4ea8559145e064c1e8878b07020ed413b82730ef20d8c02e806700b212c4077405d803a17fc4dd80eb0e364872013c5c70b9a00a40c78a2f0b5a064c1e8878b070206fc160806f076a05f402e80ab02ee072420f826f213e3f0c1b4816f0a520b9c16f848b084a07ac013815f060e2e1c53285d3052a17ac43483a11ed632449db8aaa82bf09ac2dc85d710ce3d8c0bc8343074232440af82910d164e7c5df40279b963ad47718edf1cf23b2c77280270c8236da0bbc1ef210901762e385cd0052063c51785ad03260f443c58381058201bc1da906f03b2171c160806f076a173413b82730ef208041b1817700ce016402e4177805200742ff89bb238a49b40b787270226068c03f817682fb171c2e68029031e16b40c983d1037e0b04037855d02fa07bc0e4826f1f8640fc28d868c83df07bc3398d4883df0e041da82490ea60da400181390ae505f62e385cd0052063c517819307a21e2c1c082c100de0ed4837817d03b307240ec85ff131a48c481f417d8b9a00a40c782c100de41bc2ae8a2f0b5a064c1e8878b07020ed4139820106c6113c03381ff0bfe26ec00e81a302de1c9c8e2807f022605de0f78177060e2e1c0be8a6482ef09ac2dc85d70642219c43480b31ec63dac17681770c3a0d0c3b68c7e84d7175c4348f6b04772d342ed8291172907be5798307170e07bc532417d8ba64cd4434834307423dac0be41ef8bd6174c99a886906864bb20f4d02f003a3f0c105899283b309ac0e4896c8373162c64241b18d2646b20d4c20513da1a8c17041458aea464209ac27704e6192c1b3410b852e0bc207bc1b119b500a6014800a81df3cec030ce650a1e3c8a014c0f7058201bc15180ef01ee0b0403780290a0617343c78195145e362c03083c721b603fa077c0f7058201bc1d985cd021602fc06080ef054a098409a819481df0b04037810b017e06a411d82c100de042c1d980c1017e06a4517896d04d203dc0aa838b131a1d4c37083c702f617fc07584c3030200a428180ef0f0e1e647ca8fcd028903be517898d0bfe0e2c4dd921d0ee603bc335871302ff12940e8410b83520b0403780f705460b0403780290a0603dc030c7f920de28bc2d6838b076605540bf852f0056042c370827700c217fc00e816f01ce161c4eb871315d207a4175410ba0de28bc2d6838b0e0609dc03085ff021600720d4d3cb01ed04f63c78194826b28bc4b6410b82de039c7c741078cda19cc01040f7801617340148503058201bc1d9815501ee1e6c1c6810b026a02fc0608261020e25fa09ac5cd0f3606540fb831d0ff236b46b5838d026a1cec6a5832f16fe26ec1b19128826b1fe418e85cb076606a409a813c83531fe418e8701071a07bc175413d8b560d8c15b82b504fa115c372839104c5042e2e680f7058201bc085813d02f603fc0ca8a2f078d04f6160806f0b9a03dc01485030216030405f813d0f360c742e5838d076605540bd8195145e) (ReplayFast.packedGroup 6 0x1a9437986cb0c2502b602280ef156a1e1c65e821f17960a4498e85d710da32b444a8867100a162c0568ca7016a1b3c1d2832f04b2080c37a86910385087e022800b01de173429880dd03261c9c0e584c51959075e2d385cd256e1b3c133807f05d20fcc47284530915024e03f809308b603520e5c7870d7a027488a92c308b206be4ca80c282ef04ac7dc80ab093d026603f80990126139c06a40ff85220dd42eb886d112a21a440783b702aa04ac7dc875f05f20c048e680ab0d960abc19691e70de6087c16840fd8b160db426888c710d20d2c40792e281df0b0403781af06f222c404380ef01fa163c02285cd001e05dc01388cf01fe2b345f78c8319ea0646146896e81ff002c0bb82c106f222c407e83350b96163c0a985cd0972083c22c80ff0a7e154c4ba87f901820644393876d143222d43588c7c82ef0b041bc88b101fa054c0bb8c33159a361c41388351d7e33d20bbc3350b960de400584b9039e083c0978459077e03fc413853f262503f62e5858f001616b40a98045195a12e40e7820f194e1bfc22c8ebf044e21a44358f6b0f8e1db43938fd509ee03b429f814a81df021c2e581af11620de42c7806f00160b0402285cd024e16d42a2801910ce21a4436886b10e63f3c42a8f6b0f7622543e387b10ede1db4345872701de0cd417983c301fa009c3a48177159a00541468d0d0afe2fba0bbc5ad02a602841258587096a12f428a8113123a072c04c843d0ab503f6547828d174e4454076814a81df011400581270a8a172c2e68cad01de009c3a48ca702ee028407e81030dfe0f1c4234177808a049c2da85ad02a6173488a824b1796161c0bb84b513c614442048c9681df011460d8ab5024e15142da85cb001616b40a985cd194e03bc64b83f304ce32f44f789e302ca092a0d7c06f008a173465f836d066a06bc5cb81d70476310401388cf0e92324c682800f15b60e6497085b717fe207c413828d1f9e20d420c884120a2175c08985630a7e135a11dc045197e0db419a839b077e209c41a806f035e2e5c0eb800f15b62ffc1438d0508320f140e785650ace094c64941d7808a32fc0058d170a8a2b6c00a8d1f03ae31042bf8bff051a07be9b2890483af011465f8d1715b60a9c47d41af808a32fc19a836d0b9a16e42fe88cd12ca345c649881f119e07ba0c8c4b9044e240207fc1550b8e083c113939101fe3f8a097c39b263103fe076872707b103be05a84fe810f01147fa406fa65a011603780870f16064407f818500de0114043800f05b616d41c1829d049e175443480ef18d503fe006878b008a021c00782db0a8a175c4348f6b10ce3d8c0d7806f040a0a74635858f01fe35bc345876f0686241c5b340ff853a0e0c077c2d71605021e3c5812f001a01143c780ef030a021c07f8bb30aee354457e412f8f16011411d81d7001a1e3c0978bb2847701143c7800d18d1075e0068c6a825f0dac11d40ff801a316458091ef1761021e0068b05176a47bc62e40458f16011202ec5450bae219c42a85b50662046c2b0831c808b01740d7818500de172c0aa82c1075601141c18531040a05a417185450bae21a47b580870b1e0de4458876d0ede2cbc393868b13e6026c04a801f057e1acc959401f8572007a043c185065501160d780870f1e03fc16d812f008a2cf41c085b7165104be5a0829517fd03fe2da82e3167a03fc9d18aec81ff151412040878f16017407780870a6103be3c78a7b15b62b5c2bb8ac680bb1e2c02e853105c601bc0d78205053a0e0c07780ff0b1e0de400c88691ed61dbc3458d6f06fa075c59440ff80ba14c45cb854505c616d403781af07562d0488a809d01da1cbc5eb8217192503be298854505c6299408c8adb0b1e4e348ef8a530bc22aa202ec78f01fe0174077858f00de16e41b585d510ce3d8c097405d87220b6c19f8fc1172e16e402e8c930fba268408b87490fbe18742b987ad0ac60c84682405d835e16b40a9875f1a0a02cc1c6853f0a92017425c8d10871b16e403785d7071a219a1c8c0ff00de16d42a285d710ce3d8c1c893a3169a04be4d0812f17790e462a285d710ce3d8c5cb85b500de26840978c92867f03fc53285b915b64e8c53d40ff9f821e3c56b833f05b62e4c2e38153035e1e3c2dc83910b1e22c42ea8d011a1a219c05980ff041e3f3c1d08453093a202c64843918f1e347a19fc5450bae1e3c5c985b500de219c19f838d9ec604ba1c0d3a3008a2bb21becb9705ae2b721a3d277038e0f8210bc205070627cc1638c2680df1e2c0d7878f00de011c0c28347042e14c416d804508fa2be2022c8b1240e1f3c3eb8869116e166c1be882b008a1c544748bd286fb34344748cd0842f01bc0238217068e22c42c781af030a1e3c171801910ce21b47e787bb112a172c0aa8b3d15f22cbc59485a505160cbc13383f316290d1e0378185008e2d042c892070f9e21a41e28d0486570b8c5a0426785161b3c95b82e90de601fc229868b248e161a10bcadb00de1e3c02380870a62061456b821704ce290a10bd2070fae29ec45b93b6810f0b8c0c28a5280df085c043806f18d6163c54d87b316cd02b60568b52842f0cac00782db0b6a06bc3c785cd068e163c1bc856b06fa085c00c809d0702219c7e784e90d160e345c48b5d0af22e0c96186cf13590e362c7840b03ae30b21bec00f05b6))))) (q (q (q (ReplayFast.packedGroup 6 0xc562978a0b003909be1b1925c84d306541e981551a0e0f441e6826f1b1e09a47ab848a84d309a418a426f84de1de41934495808e21ec17a429f853e3f92245c3a70ef209d2112d1af054d05f60be92c883ab0ecc1c789ff044a0752244c34108ed11fe321916688fb2f743338cec88ef1b2408683490dba38d2239c293212d11b64478ab488cf04ac5bc445b86660cd41be435185ea0cfc1a889e506e90b161c782c485c315741708f10854303cc18040f985ea0a841a880f9067d111e1b88ecf11f511166a587311245110e58987d7116e0dfc6ac8c9e887b1aec21e42cda2ba205c1668653107e123a21ec3f521b910e60018328886b0e5c19144238fd63bf2128c3b104a1107e1aa9252808b0114010411183564cc4088441989721304087413583d604d2205c39d238110161cc83331efd041619d8104880302840c28280865f03646ee815c85a317bc91b428385160a0c168432b8f360f8400f87f90226100413f82370292211c3e487c70f76208c1e1832b05a61e9419744018ff21e6c1c98155076235941b4820b027308dc297401f8726363c2e58155076204e405f8369046e007a1f8c3af1f7234fc50b43ed85164b9a1f0c0ef066a0bcc1efc04704910f5e1eb86c51dad0d5e1ab92a887bb111c01b912a8017002c8e143d9801623821ebc00b10f10f2600588a4878b002c5d243bf80162d621d2c00b18790e860058d1c873f002c59d43918016339a1c6c00b0a9d0e060058c0c86fb002c6214379801631da1bac00b18dd0dae0058c8e86a7002c6404351801632aa1a7c00b1a110d2e0058d0a8687002c5b1433f801632ea197c00b19350cae0058cb68643002c5d7431d80163142180c00b18bd0bd60058c4685e7002c63242e98016319a171c00b17750b5e0058bfa85a7002c5e342d180162fda167c00b17d90a9e0058bf88543002c587429d80162bfa14ac00b16590a060058b3884d7002c67f4267801633c2129c00b18f5093e0058ca28493002c56942418016305a11dc00b187508c60058d18843f002c62b421d801633f210cc00b1721085e0058ccc842b4c9487842018aae13f20f4d27704020a6c20281ef038e07a4034851d042a02fc2978779093508561009277053610140f7838f070606320f4c1e9210a14720f4c51d24ee080414d840503de0d5c0e382150ef207a210ac007000a4512101c6af25b50806100851d03b64b12100d2f50a3907be10292d71f3d075e29a85e90a6d01763af805c83a71d6c93241cb999e037c95641c38c4608c20c8c355209105fe75b8eaf08523ac20bec27f0432086c10e8dbc80df0e741e0881f10423d8c7b5924b04923412032c06f00ca32f2051c075014505de0058bc712e632ea07fc77d0ebe4c1207ec6390cf103be0058cb881a30344005907281a3002c5588a7705022a2a066c00b187102b64fa8b968143002c5c7409386da09aa043c00b1919020e2ca938680df0a4c1468bfc808f002c06640458106404a011c335051e4de200cc0bf20dd00561d6838f02a608148169115013a0a744f982171856074c01183df19c2444c19e87792399003e150833d1b2d00368c19162801700340568015001e021c02380450142163c1b9800b024e14c44578a9b18b62ecc0c88c448017002c050858f015a00540078087008e1b842e5879900de2a6c5d9859300320a34622887312261d743d8819b078635b419680930c2501be0058015001e021c023804500dd028600a800f0f0e31aa049c6710546071c389909902fd01be2e6857f0329017661a8536802b003400a401b871206ac5eb8b8b253d0056077806f001e31a4022801b001624fc056800f01fa0a4c02e8b6718b616dc00a81270cde2ecc630858b09a205f443686ff0f76028200ac00f0526316c2db85cb072601145d989050a8a219c434886d10e6005442a88510f7622543d886ff01a2070c049834f06a21ddc63087270b1609e426d813b092a226a07ec00f153503be022890e815b01140078c4a814349ec7dc405d82e2021a00dc00f008e021a007c0450b9a065400580ef008a17343c3805d066a003c00d80a117fa2b5c14683c3104e20d40568b930cde241409340ad95ae22f468040a1808a03bc00785cd0016006c02e8335010e19bc0938545002a29ec14781ee8037072c0c9400f80ba0cd407787870036343456b8549001e2ff41469366801f152407a83350016003c06e84390e4e03f200dc05d066a0db400580ef0726054c2d582c1008a028404383b7015a0054149853f0a924c4438a83c3103e208441289fb1f9e203c3dd85b702fa05dc04c85650ace320c1a088e505620e6407692e3059e0d4c3938201042a35ec00d846d1ba502b65668ac714f6162c0be40a1866a002c2e6800f01ba445417384390e4e03b400a80fd1599017600580ef0f0e0e4c0a982c1008a2ad465e821f17960a4405680870b9619bc653930b024e175c433886d10d63f3c3dd88950f8e075c60d809318e21bfc050835b1b1e1d2402e4093946a211c04980bf01821882056c045156a002c0778787197a087c5e5829106ea0b042e6931d195a175c07a886910da21ac40788950f8e064c0568c1b01fe31c437f82b10a020b4c08d8727196a35ec17a86d681ff172c022800b01de1e1c65e85d710da22541488393038635ec39384c501fe32d20e1c68b0d6e) (ReplayFast.packedGroup 6 0x21f471080cb20ee13cc20882f70236140c172c7011c7d059614c845f089a39ec2208e73086e39d431e80131cf2019c0f38e6d05ca140c28381651c7e0fbc7ba42e5802639e430a80510c7a104441b883b105e3f248c1888307d219a42798863098e388417b8e7d05ca266c3c586c882cb004c73c85050a0e059473f4299802639e41818e75085639ec000870f12c6004c73c83031cea10ac73d84271ce634841ee800108d6357c18a829913a90c562e0820e8533004c73c83031cea109c739803705321212181c79f00b2004c73c864f1cf6085c89b8e728533140c009842d1cf105961888e3e8027004c22580008277059418a4013827639c400981e71cd9004e2278e7b08c6004c71f85251cea10a4253401380024ecc14c8e7321de39f400084630a06357c2a880131cfe147c26f84aa8027113c73d863f06061c5c3a888a32306004a14cc463089e39ec00084291cea0a646928e7f06064ecc2a882f9010d129e3018e7288c74344000413b889e39ec09d8e730852118c73a413b8c0638fc196844f0276015c0ff4485a0e238fa231c0590276443471f413b827604dc710444f8002178c22780010e1e12c2211c6db08463bdc2878f128847141c21141a78fb63d8c231881f034d077624281dc892b2b3c1bd8a54891735bc0c64235846a32b2242c4851cd23d2a243cf2b1e3e109c79c44858a0e1414735447f9d8e3b342138ede88eb3b142158ec0885b141c74483291ce91096212866487d310941f443eb884a0faa1c6c425071910462128410842f10b410b446f8a8e085a215c42b042d10a62148216884f109c10b42df85360b7a091d003024510d6927849486cb0ec421a405d8b8e0172015c35d005506c62cc81b0856b0d9415a4049809211fa0e1c6f90385080e154820281b7180406d44618a5a1c7a1eec62707b9074e2e381d288131e241ef42df876a0b7a015cd650055088e1998222874f0cd42304307a1ea12e468d425da182409211ac54b042d083665e820d1a3e0dcc46685bf1a0108363c4823083c7269c28385051ca107767988f2f1cc614e4284823483a339244d385091da106a61028383074e0da20cdc61b0b0d060e721821680fb1c4c03e413f8af204fa0c0c0f31959048e40c911904e5034e2048216814f15ec25e91d4800b1e3c0ca80a7042e12943c785cb0f323e5437484970ece0f7c864834103020f8416d801901a600141fb89eb1ad61604480812281a7265405382170f1e1ba424b876707c206042e583df06821e647ca90c901a600640c187f90b5a1b841d9801d01be05bc1ac81e31361060e00c82db018205ec1e3812307e612f448041238ab20f6477d8f110a0e3972069c5cb014e085c2528123090a06a406987990e0e195a069c1a9024611d424386b502aa07440cd8587097615641d9818701a6138c0c141d18bca1b7c0aa870d0f32161c32c827700620f1c25e85588353048c35686a10b921dd20c0c5cb12361e620bfc11b010d048e053918b042d034e6d68d6b013d029e3c680a70f1e0f7c1a040a7814e048c05583b302aa05fc0c486ff03521e4c0c3846d01a620b458840d3830232fc5e580891aae377406941818666318c5de828d1b4d05fe12480470253021c19882f2814f04a41518123018210940359159006e12340bf8707014d05fe80485408253129c1248047084a048c06081810e161c3c38182a30f1e1e643a4914922b204a403581d1006e00d40de817f02fa122c24f8af505a504a61d9830703ba08f2091c78f024610941d98129041a0f82094c1290f1a0922094c123084a0ecc0948341041a011a094c123084a0ecc094820d8b8a2ae40c1412982460a8c32e81550b961b843fc89b10f3209dc84c819506b208347ca886509d216b4302846f02dd048e15183b31ebe048c094842504ba16b442b89b106b2231212ec3b31ebe044c3c6825c89d310948ac80cf1d6509763748171092e0f7c0ca8401010e0bcc198825c89cf05542c380790305135e3b386e9092d0dfe28c85690a2d02ee1c580ba84bf0f2c1e6836882c716942ce837f0f9e3dac12f816308f216042854315a49a4a6a14bc33b12b908d616d8797024d085e14b82170f1a1e246688cd3157608d466187bd09ad0a5e5ba8cc70b7e085c55d80b3052e325c18a8cd326021e3466843158f12085a14bc791042d08d618a8cd11576085c66387890f22334c64b8235183e02d46c388250f764dc211acabb062a334410b8791192e0a4c3c48cd30bce05542d085e5030e2c542ce8d5125be2f4c62682051c5a31cc9d883990ae208d49b98a3d10420a5c66442a18a8603cc95c915e8017002c150829c89b71a1447644d7830e2c5218ac78d042d0b761da91a8829b0f4416e41118e4e03b408840ad89ae0f643c8872d029a02b4635837318d20c5454d414d87b2061c581810d0299135e3c683d8862b0a4c037414d98c21cb491f87d7116e1f3c41087cd1ec603cc1b88c6b18d202044a0882b0c1649cc6028c5317661a2c622829b075a14740e3917f09ae261c7b08b67017e030454d814d0629135e6c883c718b602b49258a9a89a316640d8881d264113166f9817b1c8d12d61538d810721127e17a828d0641127602382f2892f125c1d0449b80f60da2127c24f016a090224bc7870461122e1ba828d05c50c9e1da82630a75047e095811f1f71)) (q (ReplayFast.packedGroup 6 0x7c7dc82e70655052e1ef82f303a2002c118824907c203bc14983c310460be4173834f0f8e03d40a540738b96074411883df03c6002c039821b07c2274c11286cb1b1e0be412885f705ce156427a819d03ee3c343758f0a844b086c0e8823103c6002c1f08249019a08bc11282f905ce156478781f71dc508be04588990f620f0c077422583a201cc10d83df03c6274c518421b83a2002c3cd407383a2002c3cd83df03c60ebc0aa8393048a2394112836900e6086a112c1e3048a239400583e103a20f7c1568249019a0ae411782251b1e1b9c3a28d7b132a215c9dc424583c60f7c1c983af17b6086c670810f846e043a117c75f06160b9c8ca42258b5e05548828d7b0cfa19fc6c782f9237e068210dc2ef0421078e0ca800b830a0a041ef800b03c61e2c1d041e38ece0f6491541d18f1e064c3c7824907be078c3c383d90d92086c467875f07e21c1411280ef03a20d3a112c33f05d20d2c1d280f5050e38ba10dc78707420f7c179878f024e15ac1a741e38dd2125c3b383df0f1e0a7c1a083d90d920b8401e8f0683a3237417941a58a862b320cdc22f033506862e585868197078c0e840bd86ea093c08d8e0302f63952028c225050101262d0917a805f0bc42d88d34800307ac33985ef0f3e07f4142862300923c0c3128f430c5200043138f1b005e187c3f280cb1d4a19c43398f2703f6014469480bd21e60c02024c049050a19cc2f7879f0c5200040fe86270c4618940d287f30fce07ec0d08ec2834b07f4313867303f602f67598ec31d2e3b242138051066e13cc769909b1c960bdc76e85271f2901263148285000207f431386230c4a19c433985ef0c1e09fc10d879f034a1f940659133048a091c13f821b034a1f9406580491d3a34a477a404984fe086c0d287e9110e1f9444480cb05f634a478a8f2b1e520b2402486ed017a1a747058c691bae117c7cb935685f73aa47508ea7059219ec3768def18d203dc84242458bde1e7c8ae8779048a0bec74e8ea91d423aac32287170e9a1d2c17b82fd0a062ae47224247848a300412342fb9a523cb477a8f2b05f6191c8a541a5834206949cc8eee860309148ae8f40834300bc33181a10c3e3b6c10d8f4285eb0d548ab42c787ca41c214ecb6f192631c463e8e8f19210a561998c82851b014420942858ce619c481e414182822ad4547828915ad09762ca83da801b1d3c323800d1145094e8208819064508fe32d83290f0908be24d858683030604588422b9ada1112112c0f10939088e069846f06fd05864988400821b0a2412e409381e208c4043878b01de0a4c1cc89210446024c1c8862d054d03e6118800b01f2092424e808705020d3c1bb859702c21f3c41084050f1603ba07cc0f902520f4408640f981f2116c112834b052a0d4c180839914450896112837d125e0a72112c8dd06d63f9c1cf410d8d92002c08683d91c69081e14289150add080e32b8d8e8173128c2ab83f3124a114402c806910ae007482f80790171075622b88c882ef08141c48fdf003505b623f84750852085c765413d8b4a112207ec03d0955025e12983791b060b8a048d1dd01560f8412484d702ee0f0c41287bb096900f6254878f007a04f425283e104921e1c0bb83a1078620847b58225072100f63c784a907be12a437481d50406024401e84970ece0a7c102838f01fa01fc09e824905ca00a408082d5015646f415b86ab06a1024607e81d50122025c1c78203094a0b1c33a813b02da172c1db82e5040e08bc86d852f062e4bf40cd822b25e212ec146422f840603f40ea80910ff2019c063420781fa075404b838f04060aa4163813d09521e1c17283e107b21b2475e8341062208bc18641d58952065207ec4a9032a0e3c07e820305521c0c38581d5047e081c17a806701850bd61548a03021e42cc0f240fd8cea04f4254844108961c0c15486e90e1608f40f883e11c4e3adc75a8eaf01fa3aea0eac3b312c20814154838f03aa35f2172c7031b1d0a7e22d837506620bd2146c2a921fa19744be42038952064a09ec4a9027a1e3c14f8703094a12a413f83df0326082c068838f051a080c385823f04122602146c4a901a20e3c0c9829f075e1294163809702760244297822f00ce200c15c8368845f0ebc117822b00ce42a4672831a841709fc84c803d136647741ac820b21ca09241ef803d093e135c0bb83a1051a237416785a90f290a7e254824906060a1c11d84a9094a0e4425483df04920c0c22d838d0dd2125c1b988a1104a1eec4108f6b0e160b94381822507720e3c6be807f2302283c14f438d8952021a181c78f095203ba172c4a9027906e607392ac80c306e403085090a0a398214cc29905ca14242878e0c85cb22e46f042999c1e38742838de6850702740c641a7834e31a2120cca701662dc20f3ce111c2610ac705416585220a4c16941419966306c1458cbc819b0334118828b0481013e118828305220f12025c38d10ba0faa009c0010532004c73c844d086e39d40b28e710282388402585050a0e079c73f90cf1c7d012e0098e790532113473d84411ce610dc73a863d20ca0a642268e7b086e39d431e887d20ee10440278051009638fc7368de9201a071c3d341e7802639e4281850705c905962f3816503ce39b48808299086e39d4028844d1cf6110473986150c7a004c73c84250cf2) (q (ReplayFast.packedGroup 6 0xd41db80090dd2002c24b8767008e0d041f08c0105461b8401382750e9220a40de817d05a60c8457a82e280130024054800901de0024007879a80273734239400f802612740238009007e00640078231099a20943dd803b01ea002c1c98231052600e400a89d5010e0d3c08d890900561d241538d8f0f4a0d6c1c8403b801608c4266801513aa208c3e380870236050a00cc0090325004e00481930032002c027800b008e002401c8231007e133424e805100b600641a083c906da20841499115055a00ec009823b2076389c6bc8d75098a3a54161824c80b7014424e8047001200fc1188293007200544ea811b01220e6c045805b032601cc0f6800b222a0b8a045c113008e002401f819304620a4c01c80090ff2065405588e500fe1aaa02dc05b043101461c88047001200fc004879b0462133400488210f9e10d414088250f760a4c01c928111c900ae0058039002a445414d810101fa392c3d3802a807f0a7c19a800b068500e600481930072002c0434039808e0024005829f01da00544ea8231007200240774039823610fc266401980121e6a007c1950013003c0288015008e0064045827f04620a4414589d50756028411d8155001604a41538383040a06a410392570072002404980e5057a1d8c01f409382aa06a42e582a5123900260048d6b25de00fe1e88e311c3e38da01ccce1021200fc01c83568117011c0078051002a27541e983d1031e002c0948e2708d205fc723405b80160daa00cc931001f003c0ad4015802a028400c8185093a0b0402883a90462016c11d8d3f05160f4c0058129030a0f444088e2680b700640058185093a0b04094805104620f4c02d80fd029a0a441538155070605a43c583d11c6604ec8de81ef1b1d016e00c83d3001606140b0849d058203e409480510b920554118820f07a20f3422c805b054e08140e0405b85820a440a5401984621e6c1f083df0b8e06fc0c98195076e002c1c9834100b619bc04980ef03a624fc14983c3007620943dd889501322394051801901fe0da46c787a30d96022a00cc019076e098411b84a08147239422f83df1ce23acc25882d91d5e476441982650cc605f43b989cf0389024e3cd83df00160d041db85c7019a40ec049803b055a07fc0d6844d1d65024e1db8d3f0cde0f7c087911480b706541c9819300160edc0df83df01fa016c0668d3f1d660ab411b8995004a286c4798d8f11ea0da440b846680b703f400583df046203bc1498eb3053608dc1c983b70b8e016c2608d13078e065a02dc5af07260edc0d0819b13be028c472404f8502024c24e401582e2063c0c9800f802a021c007807f06720872007c015008e04a40438117001e171c1e8804f0ef2016c0588e55218a10dc29e40b187a2011c1c2818521c21e9c06784b101fa16b40b78fef2166154c500405b802a021c08b878b008e04a41c28185215e0aac10f826b00aa0ac490b8fef1f16099a027c00f002a021c08b83d3008e04a4027857300b642bc10e405b87a20f2c11883d3030a0a4402d8e5b206e1bbc0f58e5880b7011c1e9878b070a06140a9831700b606a47f782d7064205bc4f285a9059d013e1e8823104760a2c05882ab10ea37ca00ac00f07a208c417c86cb002a08ec14580b1009e23c40de8259100e1ebc06b404f874602c4118828b022624d40b940158f160be41e88231008e0f4c1c2818502a622ac12f82bb04c6005418c812d1aca436c7e18c2b009e00042f881ff09964d4410983d6809f0f4c86280fd000216b41fa85f1092100563af91cc801f0f441e58231008e0f4c3c5818505b604640078133002a04a4155828b047608140808123055e021c08c8305023a1f0c3f58148802b04cc16d81190462011c09482130555003e1e883d30f1604c400a804f001e47341378779136504c60c283e500aa01ac09882b91f4a0f441e58231008e0f4c3c5838502a6097c00a804f038e1d4c4559339020e17c467c827b08963ae4173819c809f0b6c2de804f25ce08ea00ac78b05b616f4118801507da08ea00ac01503d1089602f8fc281fb03f4257415b82b61002109c291054d082e03c80711fb1079625b854312cd078e53d850d14a5076e0008fae82cb0e741c34139a4f204da060c0010f9502461df800b070101161cd83a6801701143c780450492061414083df012208ec028823105160cf4060800b02960a9c022878b07420114124818505020f7c048823b04620a2c02880c1067a002c71387bd0c160e44345917f0e860794084400b808a0924005878b030a0a040e78091047608c4145849d00a20b6c1d087bd0c16090c1c8868b1096169410e85bb016a1b3c0c190fb0cc23d52060c3d300890246022818504d20f4c1e8879c808b06540f181db04260114370820b012101160ca81e3038e076c0058249075e08c4077816507c21e6c1e188250f76011410d80c102721fe2060c0ab018217b210dc0bf20d10116005819504921e6c10981e303b6073c4ea87790dca1b8c1958045040e12bc29f846f09ea0fe2109c2130f36078c0ca85cb00160e4c1f1822b0eed084e0f181950032002c2d486e10546477484c89b301860d8c1ac816f02f6462442b41e384760f8412480ef043a0a1c05a90968297022410984d280e70a042c6849c803f4564462400b83c601cc0ed81d1001609243cd814b0ef2) (ReplayFast.packedGroup 6 0x85e22c8068842702bc012421180a222ca105c295195906ee0dd8a6480a7014c02a8dea8397072c099403380b600ca08ac0550229029e25c80a68403016c26740eb875a03aa022c36d008900be0d5802e82ef0ed40bb413583f604d20ffc08b169103e622880f8810f021c1dd41a182aa06820f8c3b3043507be048892483db016c4f541dd8122321a0ebc087241d074602385d881cb01ec680409381260392027c04f0589071604384f6828f011c1664135800204d2075c1c70716051c19d82b301d64a2461a41c383d229ea0ddc1bb16e1070619a8c6a837f329c9128bca837b11b45668fb90542049a0d3cb29112e2be20a1cf63103e1f6c4db81a6826304c468040138026050a05fc4f7017e12f440841bb972e40645be40bb809e02ea0dccb4101e63442034c06900ce00720dacc61052e2fba0d9c31f06f5059625b854309b1046608c8164835f4ebc64841ad807611420c5c0371b1905360d4800b058e095c0a689d50352076c0c541a9804e00a407c419f89e644fc146419b92ca0e74909419780a2244a0cac09d0309064e028933c831f00940c6418b827e0a62019c03307ee00c457589eb046e44540ea848c831300147b4418787863de445f4097812e105c26a4185808e00845c5939a82ff44540c6417d991606320bac0271d6505ce5888cbf0e5a48aa0b8c601258105be23684228237024c08d416b88da29ec5328ac7033e2ad20b3c6fd12e1042e0d9810a82c30cd4581415b808e123a0acc09703ad05360fd81eb04ae09da056c3350159052e168879e827731d46534115808e3f8c08a80df0039002e325800a825317e42f78d8f04a23fba05bc0b7055a05b208ec1290239046e04b808702e9034e23780d31e4503e608d80f8825304a478584271de504a620384290251047608e8ef88263057c5fe411d9dda085c77b40a58ef215f203ac09f014a01d4066411b8236047478c41299de210ac776411d884e3c9208dc0f90856085c78a410f99b2341468087bd1651042602381591f39040e203806c81cb12e407240ff8016076c4a240fd9e7e3cdc2158f2881f33c5c79184291e650016105800481eb1f8400240498092001205cc0b9000903be0ee800481cb3e1400240d1862a0012067cfcb000903367498004818b10f400240bf8402001205ec4dd000902c67c4800480db01b400240a98bea0012051cf6f0009028686e800481333f6400240978b820012049c551000902462ab80048117155400240878b3e001203dc78d000901e60c3800480ef1e4400240738312001202dc4a3000901462ee8004809f168c00240478b42001201fc2dd000900f600285a10c960d842ec86e6804b00143c68005004a071c1c7818702a60ed40b482bf062600fc9c58047056a013c7f685e50079013e00285c31759011e00285c3175a40fa01fc005007e054c1c78169076a170c3c4802503920a6c0e3820519c246f440181ef207d00fe0028153071e05a42e18025038e0b7c88a91bd207d00f600285c10b46054c46f82250b0d0096014829b000a0e3c1028187004a3e7c962803c807701647cd4025808e0054015800f071e00945b5809d03864982012c005008e003c01f8127002a00ec0128e230ef2179c0304025800a07c402389ff001e00fc093801500760e3c102818702a6019c7cd803d04e240bc012804e808f00144ff800f007e005401d838f040a061c13b92c5271608e40f881f50bba011a027c6ff0845011e0028053018a2f6c8428fc302a613944bb812713ee1bfc37e8e54807f001400a803b030e168c0a985c1007e00cc20c85350a6e016414d87790b0e3f0c13b403f853600141c7938b030e4b14102803d876a09ca01dc005071e061c09981b9255a0a6c2e080df205e4e2c5d682768073178c0024015802a00ae3c480048053179400240278bce001200cc005013a2e2c2f384b2802b054c10283ad071e40b40f492771072098a007c18b000b0014124400b800219da004c8dd1711001e16584a0800b00143c78008800b064c004800b000e07440ca85a9000a156c6c68995026e456400f80371ad60b141ac84fd001e1fe2002c195001207442d4800b008e0d0400383b70b96055433a80151b5a05ec00287050f32363c81d86d900ce1c040538587083a0f5413d824a800b002c18b8fd11f2a0064080800480330c5c1db8155003219d401e82a9036a08b487e401982f635ac6d686750b520edc2e581bb042243f497e80670e1a05ac053901f13de107200ac009007a07440ca85a907c21ba40058497008e0d0400383b70b96049c0aa87f90156005405f807109ce01e403b823b057e417c1b480bd071e0a1c15383c31332208436587ff1026363c44e80970e92242418e4015801226542e580150f32031a00ac009032a19d401e81d10b52002c0238341000e06bc00a838f055206d40b782d50fea43f200ac009000e2654063800580163e547e8803d0dd2125c3b38d73000a1b1a003c3e1008e002c1a080090dd2125c3b381d1097217240038553076e06542d480150ff223d4273893b056e017c061401582aa12e42e485a90b0e0edc01e817b07f601d403d80cf1d661c1415b816725f9001e1928195001207442d485c90972011c005834107c236344ca8175000e040c01b82c5003e24041ac800f0ff200a44ba80d10e0a0b94759400f9b1a)))) (q (q (ReplayFast.packedGroup 6 0x8041dc846d0266108a00cc201077200a400380110032018656880291c46009c0d483ff20e2018200cc05100da43d4500900509c204a46c7817e8023001c10083b900221c6404a875b1716009c4548019012d025601580070022025419481a907fe431c6ad809b84020ee404b409580f6076a008c02700f6001c01481db0efa1de46a0801107fe0ff421c8094812f36340c64095a10a36347f6813f03cd004602880a9047e03e2003c051005208041dc805b000e0fcc0088021012a1df432b92ab20161d8c25d81c4812b001c1f9802900b608041dc809501ea071427e813d0d7612ec2758d8f228d0256008800707e600a402d802b04020ee404a8d8f012e368c052836e812f014401480950f0a0d7c1aa8d8f00b6001c1f98011012e08041dc802b01361d04052cd5b0319026e25d81dd03ea07ec8a38238812b01ec014805b000e0fcc008809704020ee40108ad10f0206b401e820504c60a6c25d812303ba217c380816e8043008404a40978bde18946d1409580a20ec41f9805b1a821e1448982510eba195c5c5862501e9008603d842107e6016c0158047002e06341038451007a103c05f81fd0c4a0d1a00bc07b013a362c09e802506de05c4373401180a2001c10083b90972333c08480110ebe073c09680c303190046028800700b6496c66784b907e600a410083b9002206348a381cb1b16123441485368023014403d82010772001c02d846d24b6333c4cd80290842083c25c810907e62b5c00881150149004625c8d8f1216075c31290be800f08041dc8007002e004417c809700421df4015846d031a34fc91684888043363c0c6401180a2005c6a0802900b608041dc8021018a09440088185012e063404a83b7040e4aac07c4097800e055c88a838f012e03840b4409580a2080401580171a8200840628251077211b456881a500221cfc02d8185000e055c35c818d1b1e2f5c9668a4d0ff23ecc23080df069212046a7401180a201ec00b8d4100420314128800702ae00a402d820107722b5c2fd84c30022368c240807d03ee11b485f401180a2001c26185fb002e350401080c504a200440ab805f0902014400b8d41004203141288ad100b600a410083b9034a11b404a81f91dfd025602882010772005c6a080c504a211b4015823d0322077c0f981ab1f62025c23b405f9fc22b44014805b04020ee442f805e804301445688017000e00440ab805b005208041dc80210bf6130c4898fe1090603e40fe805f834a11b477f402180a2080404e80171a82001c0ab83b90052016c0108483020e080c0c64021813a2b4400b8d41000e03a40108095076a0edc02f8a64812b014400b800702ae1e1411492ab0129008602d802117160fd454b409580b600a432b8daf00f9005e00380110052016c015820107721de43c08095002e02740be8ad11f36018402880111f36055c02d804701ce482c241810701f1005e028802b000e00a43bc8781012a016c10083b9018a1cfc0c282632556194c9668451013605142998ad1002e1b7407780df034a44541a48e3c802f004400b80bb01c6124c6a740e38ff2063204dc05102ae00ac014804708e212042c280e301ce03a456880ef045a447c36e409580f6205c934922d0d91001e03d802904020ee402d8007012a026c092848d018a41d42758817129a063a092c09b04020ee4141409b812a1e040038053024a026c2184125842e026204ac0510462001c02d8581152e033c35d809d0129001e1fa81250282001c04ac0951b1e0872003c125000e11c402381a1043905061008125000e11c41dc8047028206840c6414187ea0504131820500521e043bc80070056160c38d8723097e25340b48ad10dba08cc091822f222603ba0a0c07b00521de400384710d52011c37388170ca608bc80680c90a72100c0d0412580a2001c35483f502a601e488a8481204e0254092894d019208ba092c05104a200fc04bc07b04020ee403c846d15ae2a3c14483c3024a207a04ac90b237d001e02883f504020ee40038d4104a20254532839d043a027488a846d01da409c038878512162b440d2930680e306ac20f4049803a13b4038804880bf00ac02f8200812b01441fa80071a82094401582010772055403c8d8f211e11b448591bf1f9a120c6a78488800f0fdc1fa802900b6011c3bc80070c0217e43418d6d030a065404a801d012e08740d092710805017e02f82010d72050204bc20100560fd402d81950d72061404a83f7008e025c568820714ca017c0a0c13f0815017e03d8140800f01ec3c083f700b605ec32986e7000e08ac112805f213e056a115c07b02f60fdc3c086530dce081427684170536048a003c207078e001a0bdc07b00a200a43bc83f7045e08ac1e3817b102e14e42018231821201a2117c2cb00d108ae10083b9019212b4102848a82830ee40a041ff87e6016c92d81ff081a0342109c09d0425087e03d8ad7158a2b245518a750b2a0e520d9c07b15ae29a454381b31485087643b820084374f3c6a740f180f62b5c3ec84790c1601fc45b80f10f622a6c04080af151d07b603d8ad70d2a22fc45a80790faa20f2069c02701a5022e028807b0ebe04b4045804700b600ac17c915b031a1614067815b03da177c85b412d811604b4924420180ee2ad2048c0910401086603d8ad714f6299454792b1158d) (ReplayFast.packedGroup 6 0xa04bd0e9000502561878002811b406400140899aae000a043cd510005021685e800280fb0214001407781ae000a03ac089000501be059800280db02d4001406b811a000a033c07b1921018e03d8c3e80c301ec68f405f81b2000a02ec0d50005016603d8d0c80af01ec65e405580f631a2029c07b17f9014603d8b3c808f3d6400140318526000a00fc07b19d5003e001807b00162e4c072924b1ec6207c098800f167a0dc4018802b1a3d003e03d800307720834648802b002a347c6c38c3e801701dc0c6807b0016003c65e400b8332003c5b8807b000605440cc800f008e327c65385bf12be115460d802b197e1d9400585990d26009400a829d003e405c03f87db1b16204c7b587a1195a11942648c94808f011c0cc800f0006329c2df83ed0426306a023c07b00060664007806517960904653802b197e43343658046809f000c6828b291aa22f9a023c0030b7e255c65882ed0f6e0be47b1915113a901060018b11197e35445e54009800601bc5b38009172d00f6001859d05264b7c7aa807f03b231e462983990ae228f459388210d161c9c01dc7cf043500ce1cc8bbd077204bc0bb86fe8063000c03d8b3d1726492c098839d1ec6267c0a1402d80062d044d58c92803f01ec0018ca7197a2dc40d891cb202d002e00181bf00f6000c80c8be7169a3a3c5fe400780f615c40f48c90800701dc55a802b00f62b6c1b98ad700062b0499088b70f62001c939808114ca2aa4547802d0385001e03d8ad700062b0456d8693000e1f640788f52800f01e4529400584c600fa001c02b15b60014005800307e608040038a7b03da2b32002c07b0016000c1f98ad70402001c53d828f00564c3c532934710423dac0028695117e2b32002c02b15b5000e03d80050052002c015800704020ee40018415082e007c05080990d161d1c315845924b600c40c68033073200ec3af812b0af900ee03d8ad70402001c53d828f00560ee42368aab030e2a92019c07b0402001c015930f15ae29ec14783c110421f3c0f1800714f600ac24a403180f62b5c100800714f60a3c015930f00f202ec53286dd268e20847b5876b15b5007e03d800b082e2b5c100800714f60a3c014802b077200c400f858108b2017404f806908da01e40f783c314ca207c1ce821f1ec6486c55280831555007e0288421008e161c2c2852b10ae063427187f8800701ec0288029001608041dc80050842016c015800714f6011c228803500fe000c34589d70e8e188c1688fb515c6019c0fd81eb0b0a021c17c832710ae29340d9400380a22a5c0e885330002000a002c05100f6001c005802900b600ac00f8451000a0ed495580350062217c00081fb03d60c9c3a3933900ea01e40998032806b02840ea80988067002c0c48029003e016c228800510be07ec0f581e100690016005806700f600a400f800b04020ee456b800714f60a3c1568ad100b6114401e803b0efa0104002818d0066217c0f5804f10ae007422c8098809f08041dc8007141605aa002c0530ff20014063404180f6002c02d8029003e114456b8201000e29ec1478ad107720ab401e803b0c9a40cc02a8041009e402c38084fd00bd013e03d800b00b601e4089800704020ee41568ad714f60a3c015930f06223acc56d8a53012206f2020c07b15ae08040038a7b051e086201dcd8f032604cc065401f80f600a4005805b0056001c10083b9007610ec32b8da3007e0b44156807c801700a4005801f0236004201bc07b00a2030407c811b047d00be028807b076e030407c811b040d007e03d8ad70402001c53d828f0772002c00c801f076a086200fc05100f600a4005802704020ee4003802b15ae29ec147801907fa0ffc060811b15a208fc030806b210a1de402b801f0d821a0413e8218803f03f423790b880330ffc03c8096801701ec00f800b000e00a400c80590866181c0ac92470056052a00cc07b0016007c00c800704020ee4156802901fe02dc3f1803722564574013807c803301ec00f8029001603fc10083b915ae074c3cf85390ebe006423687e3006e01ac84281c90ef209dc0fb8027217d007e0058029002200dc8958d8d003e01ec56b8201000e29ec1478029002200dc7118ad100d6421401781f7039200d43bc826d1f2900d68e6806c805f00a42c487790195007e03d8201077200a40038011006e44ac3f183dd15a22b5c156915d034a0672008c05100f6388c0d480c100f60edc0a6400b80f60044803800b0c06076c0d4400b8022401c00586030351002e03d800b03262ae2008c029002201540359159006e00648ad8027019d006603d8ad70402001c53d828f00520ee40ed875f02da11b40fb811c8023410403184e105f2363c8d3400780a2007c0038019002200ac10083b9005e0be43cf805922924c943c2806b026e11b401a804f26761222017c019000e388a00fc019000e148a00cc05100f60044003802b005208041dc8019003e076c00580c1042a363c1ae835506be34d436e802f090e07ec0fa905905e900be9aa8041009e063200fc0950032004400380470fc6186404d809d222a0e3c00f802f13b1026e0038095006e026a04ac0070351006610083b90022001c014802703fa03e40fb90ff0fc608f40c58282802300640fe807b00a2001c00c80110016363c0c98029060e106c036cad10052)) (q (ReplayFast.packedGroup 6 0xedc0398013024e00441f98021132a318c04d80ab1bd60b2c05381148027131c22f8371000a01cc0aa8503039e034463184590786089c410802f01264e443e780ed1336057477f8eef00fa012a007c3b700e602440148027003200da005c0050012000c0188073004e002c043859d25be003c6308bef036a320c10583991c12279c51e937310421c9c345807f0075003e005859d0eca0dc40a7800500e6055491f893d01e61f343e7922b0c162084056868b078200cc1de812704f20794229800d87ce0332005c00500f201cc0dc8d11247e24f42cb87cd0382318c0748855077a31040938513020a16ec1844009800a00c40018079005600240058ced0b3a4b7c629800d00fe003c612839b00da03a459381110079003e018859d25be02bc629400d87121f6405a868b00da24a4612400b805600240028079017e02dc01681e918810026002807903b203f4268808f17fd000e002807900a200c40048b1f00060f0c4108f6b264202ca001c00500f2002458f805102c20ccc58484091682023400181e915d90026002807901660024055800500f201b457c8051006201cc0aa800b0d2a2bb428e817705360d0437f81748017001403c8051001202ac0368af90422044c018807300160f0c0c38821104a208c5978f6b0f761f1c83d805f00260524393807f01da14fc05180b1024e081c069400b800a01e400480ab00da2be410883b300e60cb40b083331612047c15981c704a6048428981270052034c3bc81f100d10026002807900a200c40158b4100122bb434a80bb11262be4365800500f20144018807701361ee4196816106663dac584907b056604140e38727137a04840f880f700390026002807900a200ac5a0803100120a6c57c808107361b3c007881f104a1a2c40287bb001a096c02e8389035636c2004c00500f2014401583b716820554004868b0d521aec0078af9040a495c4a3800a801f00c41cd86cf109d0026002807900a200340048af9010220943dd80a080130edc0aa82051ada495c004400d800a01e4028800b82c2039a004cd55036e251a002c00b0772063401580450016003c01883b9000a049c0068b97002e2d3404e800905f2005401480270d9604fc5ae80c91bf2043406f865f0116079a004c00d002e2d341c78045222a02740058b9706e62e0c0a9800f00622dbc3f783991c12207c41088051ed6008c0048b89117e1a2c4df80710b6204fc5ae83690d9e4a8a011c00f008a002c6ad8025027e039a00bc00f001a2e0c5cb800b07720014093804500621a5400b8b6f0fde382412e882117123dac83d872724b6046a00bc6950ebe0be436580ef02f222442b1855f0b2a3f3c24c81031711003600583b9000a049c007839d002e34140068be7149e020c089811719ea03c43af80bc801b002c0078031002e34141b983b9000a049c022838f004600340788635042604fa006c00b001e00c49a3881f100a0ee4093804505ee1d7c17c8015004e1b2c067813f185a03840648259032a066c026800d033e194c707402382a60ee419683350276316c3af82f901d63f6c06780e109b5005e005800f073a00c407f4005800a16f4005839d008a003c0188f6102323d8c40f83c1068a0dcc6828bff04260bfc6204005808a003c5c18027000a008c014803f1ab60fcc012801716ba0324042403f8a06002c5cb8373008a009c0028b83001e44540118029013a03140a9803100122e2451780fb0a8600fc71682b30676082447981cd06c900fe0b381331cc9008e01480118a06388c0694005801e002c01880450a062e5c5c18b4d01762d740148695007e3b4c76b8543018603645c4802300221d8c002403f8016140c011816702661fbc0fb8e548047003c00580310a062e5c5c18373169a02ec5ae80290d2a008c0cb803f00120acc1c5833b020a3e9490e403f807e1d740cb81c7076a003c281804500160044496836716ce09f419a80ab01cd004600083fd01720042011c00f00161b2c3bc80ef0a2622640118b66808b002c0078031008a01ac04c8c790c6a01bc66c40b380562d0204cc00b00d60e7400780c1008a00c40158c6301aa3412035c00b001e01145b78b7d0732030408440458016003c01883b9008a0acc0358b7d01322b740158b97037609545a6810108b902660078099021101ae005839d016601ac00780c100562ffc0f48c4112be3412059c00b001e00ac676810719b10116005800f0062043c0228c5306da4d1c40f8f63018e3362022c00b021e0e74071800f016603040158c6b1682009462080451a09043e0718b7d0212002c007803104aa026422e802515b9038e00580e316fa2d34046810980562e5a071c00b02122f740718cd88213002c1ce800f018201ac0158bfe80d7003c0058031271201ac41287bb00bd000e0d38002820f3a3c00140138026000a07fd26f000503f623e800280f701ec0d740f580f6043c00140f1800601ec14e40ef88f6000a074c4470005039e239800281c7057c00140e180f6457206fc07b028d036603d82d081af0cbc00140d5879e000a032c00300f60192067c07b102d032e47d8002818f492c00140c380f61d1a060c949000502fe3e2800281771bdc00140b7885e000a05acf55000502ce42c80028153281400140a5946e000a050d3710005027e92780028137425c00140998f7a) (q (ReplayFast.packedGroup 4 0x5cc915860b076e1c9c34580db0086006c69f89950091003e004800500e601e40008b1102aa003c47481ff197d003e00280730002329c02b80791622327c006c0bf001700ac65f4009800a00040398079004e046c0c08235005204e471d40078b3a1d940a780f304f2114c0068164800700440934001800a01e400080e5165200c4001804f17ce01d44d4840918b5000e000800500f22ca4072803106e2001c1e088210f9e48fc67a80030056009c0078d04800f00040728031000a01e4594815507360e646168c7d0056103c68292eb18b5000e002800100f200ac07a4001800a0024001837100e600ac03080010026208442585710196002c033806300aa001c28e927711ba02ac36580590122073c0c1812680270024001802b00c21f3c04f8b13003e0164013800f8052058a005c571052e019a000c02b00c21674002837100f201cc032805325be023403a8089012a025c05480a5008e015400f87cd0fa61a2c393832d00f60d340318855100235b41de82210a26041409381a30e920e5c0898121044600047df810a801300ac013800500e6002c01480030062002400783b706e201e40098015024e081c5ff801100ea0fcc4d480d700be03e463580ed0f7e197c01a84fd11323d3c2718735026a310200ac005000600c4004800b001e) (ReplayFast.packedGroup 3 0x500f201cc0008b11194e00240068c9f0006003c6564003800a01cc0008ca70012003464f800300161f4442987cd024e01e458880f305d6004439380dd197e182c3458006800700e402d8002802300140008073001601e458887d30f7601945e5807500bd002e0028073000201e45888011030216cc0054011800a01cc000800d193e002465380791622003e01480030122002a006c00500e601e40008b11194e003402b4009800a01cc00080791622015c0078cad0012110c0054009800a01cc000800f00f2060400480571622016c0158cbf0082)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35963 : (runProg 6 (evenMask 217) (s35963,get4 s35963 0) p35963).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [12] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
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
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  intro h12 h40 h60 h64 h68 h72 h76 h80 h84 h103 h124 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s35963 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3531,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1042,(R (R (R Z4638 u60 60) u103 103) u124 124),Z1042,Z1042⟩,⟨Z1761,Z5509,Z1761,Z1761⟩,⟨(R u113 Z2515 113),Z7114,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z249,Z3795,Z249,Z249⟩,⟨Z1203,(R Z4815 u72 72),Z1203,Z1203⟩,⟨Z1967,Z5688,Z1967,Z1967⟩,⟨(R u113 Z2714 113),(R Z7514 u40 40),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z502,Z4146,Z502,Z502⟩,⟨Z1377,Z5123,Z1377,Z1377⟩,⟨Z2188,(R (R (R Z5832 u60 60) u103 103) u124 124),Z2188,Z2188⟩,⟨Z2872,(R Z7706 u40 40),Z2872,Z2872⟩⟩,⟨⟨(R u80 Z759 80),Z4362,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1527 93),(R Z5288 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2322 109),Z6466,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u128 (R u127 Z3246 127) 128)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3615,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1116,(R (R Z4684 u60 60) u124 124),Z1116,Z1116⟩,⟨Z1815,Z5552,Z1815,Z1815⟩,⟨(R u49 Z2532 49),Z7203,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3854,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u84 Z1232 84),(R Z4840 u72 72),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2003,Z5723,Z2003,Z2003⟩,⟨Z2763,(R Z7597 u40 40),Z2763,Z2763⟩⟩,⟨⟨Z550,Z4183,Z550,Z550⟩,⟨Z1407,Z5163,Z1407,Z1407⟩,⟨Z2222,Z5935,Z2222,Z2222⟩,⟨(R u113 Z2934 113),(R Z7746 u40 40),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4426,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1565 29),Z5424,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2357 109),(R Z6570 u40 40),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3672,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1146,(R Z4753 u72 72),Z1146,Z1146⟩,⟨(R u68 Z1857 68),(R (R Z5584 u60 60) u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u49 Z2587 49),(R Z7312 u40 40),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z343,(R Z3982 u72 72),Z343,Z343⟩,⟨Z1307,(R (R (R Z4873 u60 60) u72 72) u124 124),Z1307,Z1307⟩,⟨(R u109 Z2122 109),Z5754,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2782,Z7643,Z2782,Z2782⟩⟩,⟨⟨(R u12 Z581 12),Z4234,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z5190 u60 60) u124 124),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2243,Z6118,Z2243,Z2243⟩,⟨(R Z2994 u124 124),(R Z7808 u40 40),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z4502 u60 60) u124 124),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5455,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u109 Z2409 109),Z6956,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3735,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1177,(R (R Z4776 u72 72) u103 103),Z1177,Z1177⟩,⟨Z1931,(R (R Z5635 u60 60) u124 124),Z1931,Z1931⟩,⟨(R Z2649 u60 60),(R Z7362 u40 40),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4030 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1345,Z5088,Z1345,Z1345⟩,⟨Z2166,Z5803,Z2166,Z2166⟩,⟨(R u127 Z2822 127),Z7668,(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨(R Z694 u16 16),Z4330,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1491 93),(R Z5239 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2298 45),Z6362,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3045⟩,⟨⟨(R u84 Z1020 84),(R (R Z4543 u60 60) u124 124),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5481 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z7059,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3543,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1077 93),(R Z4643 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1770,(R Z5524 u103 103),Z1770,Z1770⟩,⟨(R u113 Z2519 113),Z7133,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z261,Z3818,Z261,Z261⟩,⟨Z1210,(R Z4820 u72 72),Z1210,Z1210⟩,⟨Z1971,(R (R Z5695 u60 60) u124 124),Z1971,Z1971⟩,⟨(R Z2731 u125 125),(R Z7539 u40 40),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R Z506 u76 76),Z4155,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1383,(R (R Z5135 u60 60) u124 124),Z1383,Z1383⟩,⟨Z2199,(R (R Z5844 u60 60) u124 124),Z2199,Z2199⟩,⟨Z2878,(R Z7710 u40 40),Z2878,Z2878⟩⟩,⟨⟨(R u80 Z813 80),Z4388,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1531 93),(R (R Z5295 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2329,Z6482,Z2329,Z2329⟩,(R u128 (R u127 Z3293 127) 128)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3619,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1124,(R (R Z4700 u60 60) u124 124),Z1124,Z1124⟩,⟨Z1821,(R Z5561 u103 103),Z1821,Z1821⟩,⟨(R u113 Z2552 113),(R Z7230 u40 40),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3868,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u84 Z1240 84),(R (R (R Z4846 u60 60) u72 72) u124 124),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2073,(R Z5730 u103 103),Z2073,Z2073⟩,⟨Z2770,(R Z7609 u40 40),Z2770,Z2770⟩⟩,⟨⟨Z556,Z4196,Z556,Z556⟩,⟨Z1411,(R (R (R Z5169 u60 60) u103 103) u124 124),Z1411,Z1411⟩,⟨Z2229,Z6050,Z2229,Z2229⟩,⟨Z2953,(R Z7772 u40 40),Z2953,Z2953⟩⟩,⟨⟨(R Z907 u20 20),Z4446,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1582 93),Z5429,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2362 109),(R Z6610 u40 40),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3331⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3680,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1155,(R Z4759 u72 72),Z1155,Z1155⟩,⟨Z1861,Z5604,Z1861,Z1861⟩,⟨(R u49 Z2591 49),Z7334,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z3992 u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1322,(R (R Z4881 u72 72) u103 103),Z1322,Z1322⟩,⟨Z2144,(R (R Z5771 u60 60) u124 124),Z2144,Z2144⟩,⟨Z2786,(R Z7652 u40 40),Z2786,Z2786⟩⟩,⟨⟨(R (R u12 (R Z590 u4 4) 12) u16 16),(R (R Z4242 u60 60) u124 124),(R (R u12 (R Z590 u4 4) 12) u16 16),(R (R u12 (R Z590 u4 4) 12) u16 16)⟩,⟨(R u29 Z1472 29),Z5216,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u12 Z2255 12),(R Z6138 u40 40),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2999,Z7823,Z2999,Z2999⟩⟩,⟨⟨(R u84 Z968 84),Z4520,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u80 Z1640 80),Z5460,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u109 Z2421 109),(R Z6974 u40 40),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3436⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),Z3759,(R u84 (R u68 Z183 68) 84),(R u84 (R u68 Z183 68) 84)⟩,⟨Z1186,(R Z4799 u72 72),Z1186,Z1186⟩,⟨(R Z1948 u40 40),(R (R Z5647 u60 60) u124 124),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2653 u20 20) u60 60),Z7380,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4038 u60 60) u72 72) u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1353,Z5096,Z1353,Z1353⟩,⟨Z2176,Z5809,Z2176,Z2176⟩,⟨Z2840,Z7679,Z2840,Z2840⟩⟩,⟨⟨(R u80 Z710 80),(R Z4338 u103 103),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5245,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2302 45),Z6382,(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u84 Z1024 84),(R (R Z4579 u60 60) u124 124),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1733,(R Z5486 u103 103),Z1733,Z1733⟩,⟨(R u49 Z2492 49),Z7083,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3566,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1091,(R (R Z4662 u60 60) u124 124),Z1091,Z1091⟩,⟨Z1789,Z5530,Z1789,Z1789⟩,⟨(R u49 Z2523 49),(R Z7145 u40 40),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z281,Z3826,Z281,Z281⟩,⟨Z1217,(R Z4824 u72 72),Z1217,Z1217⟩,⟨Z1975,(R (R Z5702 u60 60) u124 124),Z1975,Z1975⟩,⟨Z2747,(R Z7543 u40 40),Z2747,Z2747⟩⟩,⟨⟨(R Z511 u76 76),Z4162,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1396,(R (R Z5145 u60 60) u124 124),Z1396,Z1396⟩,⟨Z2210,(R (R Z5850 u60 60) u124 124),Z2210,Z2210⟩,⟨(R u128 Z2886 128),Z7715,(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4400,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1535 93),Z5305,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2333 45),Z6534,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u128 (R u127 Z3300 127) 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3639,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1135,(R (R Z4710 u60 60) u124 124),Z1135,Z1135⟩,⟨Z1847,Z5566,Z1847,Z1847⟩,⟨(R u113 Z2556 113),Z7239,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z308,Z3876,Z308,Z308⟩,⟨(R u29 Z1255 29),(R Z4854 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2081 u72 72) u103 103),Z5738,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2774,Z7634,Z2774,Z2774⟩⟩,⟨⟨(R Z560 u76 76),Z4207,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u12 Z1416 12),Z5176,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2235,(R Z6070 u40 40),Z2235,Z2235⟩,⟨Z2978,Z7794,Z2978,Z2978⟩⟩,⟨⟨(R u84 Z923 84),(R (R Z4460 u60 60) u124 124),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5439,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨Z2381,Z6674,Z2381,Z2381⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3708,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1166,(R Z4764 u72 72),Z1166,Z1166⟩,⟨Z1865,Z5620,Z1865,Z1865⟩,⟨(R u113 Z2612 113),Z7341,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z374 u4 4) u16 16),(R Z4006 u72 72),(R (R Z374 u4 4) u16 16),(R (R Z374 u4 4) u16 16)⟩,⟨Z1329,(R (R (R Z4891 u60 60) u72 72) u124 124),Z1329,Z1329⟩,⟨Z2152,(R (R Z5783 u60 60) u124 124),Z2152,Z2152⟩,⟨Z2803,Z7658,Z2803,Z2803⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4247,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1476 29),Z5222,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2269,Z6198,Z2269,Z2269⟩,(R Z3023 u60 60)⟩,⟨⟨Z979,Z4531,Z979,Z979⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5466,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6980,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3763,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1194,(R Z4803 u72 72),Z1194,Z1194⟩,⟨Z1956,(R (R Z5660 u60 60) u124 124),Z1956,Z1956⟩,⟨(R u84 Z2667 84),Z7501,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u12 Z471 12),(R Z4043 u72 72),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1357,Z5108,Z1357,Z1357⟩,⟨Z2180,(R Z5818 u103 103),Z2180,Z2180⟩,⟨Z2853,Z7690,Z2853,Z2853⟩⟩,⟨⟨Z724,Z4350,Z724,Z724⟩,⟨(R u29 Z1503 29),(R (R Z5265 u60 60) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2312 45),Z6430,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3183⟩,⟨⟨(R u84 (R u68 Z1029 68) 84),Z4607,(R u84 (R u68 Z1029 68) 84),(R u84 (R u68 Z1029 68) 84)⟩,⟨Z1737,Z5492,Z1737,Z1737⟩,⟨(R u113 Z2507 113),Z7101,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3589,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1107,Z4668,Z1107,Z1107⟩,⟨Z1811,Z5538,Z1811,Z1811⟩,⟨(R u49 Z2528 49),(R Z7149 u40 40),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z291,Z3832,Z291,Z291⟩,⟨(R Z1227 u20 20),(R Z4834 u72 72),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R Z1998 u40 40),(R Z5717 u103 103),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2751,Z7571,Z2751,Z2751⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4178 u60 60) u124 124),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1403,Z5158,Z1403,Z1403⟩,⟨Z2214,(R (R Z5863 u60 60) u124 124),Z2214,Z2214⟩,⟨(R u113 Z2921 113),(R Z7742 u40 40),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4411 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1554 29),Z5419,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2337 45),Z6543,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u128 Z3310 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3649,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1142,(R (R Z4722 u60 60) u124 124),Z1142,Z1142⟩,⟨(R u68 Z1853 68),Z5577,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u49 Z2576 49),Z7254,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z320,Z3881,Z320,Z320⟩,⟨(R u93 Z1292 93),(R Z4862 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2110 109),(R (R Z5744 u60 60) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2778,Z7638,Z2778,Z2778⟩⟩,⟨⟨Z564,Z4220,Z564,Z564⟩,⟨Z1440,(R (R Z5184 u60 60) u124 124),Z1440,Z1440⟩,⟨Z2239,Z6086,Z2239,Z2239⟩,⟨Z2990,(R Z7800 u40 40),Z2990,Z2990⟩⟩,⟨⟨Z929,Z4487,Z929,Z929⟩,⟨Z1606,Z5447,Z1606,Z1606⟩,⟨(R u45 Z2386 45),Z6920,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3393⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3719,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1171,(R Z4770 u72 72),Z1171,Z1171⟩,⟨(R u109 Z1906 109),(R Z5628 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2616 113),Z7347,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R (R Z379 u4 4) u16 16) u40 40),(R Z4016 u72 72),(R (R (R Z379 u4 4) u16 16) u40 40),(R (R (R Z379 u4 4) u16 16) u40 40)⟩,⟨Z1337,(R Z4899 u72 72),Z1337,Z1337⟩,⟨Z2158,(R (R (R Z5793 u60 60) u103 103) u124 124),Z2158,Z2158⟩,⟨(R u127 Z2815 127),(R Z7663 u40 40),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4318,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1486 93),Z5230,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6218,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,Z3041⟩,⟨⟨(R u84 Z1016 84),Z4538,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5475,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R Z7009 u40 40),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3769,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1198,(R Z4809 u72 72),Z1198,Z1198⟩,⟨Z1962,(R (R Z5677 u60 60) u124 124),Z1962,Z1962⟩,⟨Z2681,Z7505,Z2681,Z2681⟩⟩,⟨⟨Z478,Z4132,Z478,Z478⟩,⟨Z1368,(R (R Z5112 u60 60) u124 124),Z1368,Z1368⟩,⟨Z2184,(R Z5824 u103 103),Z2184,Z2184⟩,⟨Z2867,Z7699,Z2867,Z2867⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4357 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1507 29),Z5279,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2317 109),Z6451,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u128 (R u127 Z3242 127) 128)⟩,⟨⟨(R u84 Z1033 84),(R (R Z4612 u60 60) u124 124),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1752,(R (R Z5500 u60 60) u124 124),Z1752,Z1752⟩,⟨(R u113 Z2511 113),(R Z7110 u40 40),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3534,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u29 Z1044 29),(R (R (R Z4639 u60 60) u103 103) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1762,Z5515,Z1762,Z1762⟩,⟨(R u113 Z2516 113),(R Z7120 u40 40),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z255,Z3799,Z255,Z255⟩,⟨Z1204,(R Z4817 u72 72),Z1204,Z1204⟩,⟨Z1968,(R (R Z5690 u60 60) u124 124),Z1968,Z1968⟩,⟨(R u113 Z2719 113),Z7517,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z503,Z4148,Z503,Z503⟩,⟨Z1380,(R (R Z5124 u60 60) u124 124),Z1380,Z1380⟩,⟨Z2189,(R Z5833 u103 103),Z2189,Z2189⟩,⟨(R u128 Z2874 128),(R Z7707 u40 40),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨Z776,Z4364,Z776,Z776⟩,⟨(R u93 Z1528 93),(R (R (R Z5289 u60 60) u103 103) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2324 109),Z6470,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u127 Z3254 127)⟩⟩,⟨⟨⟨Z35,Z3616,Z35,Z35⟩,⟨Z1117,Z4688,Z1117,Z1117⟩,⟨(R Z1817 u103 103),Z5553,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2549 113),(R Z7207 u40 40),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3857,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u84 Z1234 84),(R (R Z4841 u72 72) u103 103),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2067,(R Z5727 u103 103),Z2067,Z2067⟩,⟨Z2764,(R Z7605 u40 40),Z2764,Z2764⟩⟩,⟨⟨Z551,Z4184,Z551,Z551⟩,⟨Z1408,(R Z5165 u103 103),Z1408,Z1408⟩,⟨Z2223,Z6030,Z2223,Z2223⟩,⟨(R u113 Z2939 113),(R Z7769 u40 40),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z883,Z4442,Z883,Z883⟩,⟨(R u29 Z1567 29),Z5425,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2359 109),Z6582,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3675,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1147,(R Z4754 u72 72),Z1147,Z1147⟩,⟨Z1858,Z5593,Z1858,Z1858⟩,⟨(R u49 Z2588 49),Z7320,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z347 u72 72),(R Z3983 u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1315,(R Z4874 u72 72),Z1315,Z1315⟩,⟨(R u109 Z2128 109),(R (R Z5758 u60 60) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2783,(R Z7644 u40 40),Z2783,Z2783⟩⟩,⟨⟨(R (R u12 (R Z586 u4 4) 12) u16 16),Z4236,(R (R u12 (R Z586 u4 4) 12) u16 16),(R (R u12 (R Z586 u4 4) 12) u16 16)⟩,⟨(R u29 Z1468 29),Z5208,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u12 Z2246 12),Z6122,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z2995 u124 124),(R Z7809 u40 40),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z4503 u60 60) u124 124),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z5456 u103 103),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6959,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3737,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1178,(R Z4780 u72 72),Z1178,Z1178⟩,⟨Z1943,(R (R Z5640 u60 60) u124 124),Z1943,Z1943⟩,⟨(R (R Z2650 u20 20) u60 60),Z7367,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4031 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1346,Z5089,Z1346,Z1346⟩,⟨Z2170,(R (R Z5804 u60 60) u124 124),Z2170,Z2170⟩,⟨(R u127 Z2828 127),Z7669,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R Z695 u16 16),Z4332,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1493 93),Z5242,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2299 45),(R Z6369 u40 40),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3049 u124 124)⟩,⟨⟨(R u84 (R u68 Z1021 68) 84),(R (R Z4544 u60 60) u124 124),(R u84 (R u68 Z1021 68) 84),(R u84 (R u68 Z1021 68) 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5482 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u80 Z2479 80),(R Z7060 u40 40),(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3545,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1082 93),(R Z4644 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1784,Z5525,Z1784,Z1784⟩,⟨(R u113 Z2520 113),(R Z7137 u40 40),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z262,Z3821,Z262,Z262⟩,⟨Z1211,(R Z4821 u72 72),Z1211,Z1211⟩,⟨Z1972,Z5698,Z1972,Z1972⟩,⟨Z2734,(R Z7540 u40 40),Z2734,Z2734⟩⟩,⟨⟨(R Z507 u76 76),Z4156,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1390,Z5136,Z1390,Z1390⟩,⟨Z2203,Z5845,Z2203,Z2203⟩,⟨(R u128 Z2880 128),Z7712,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R u80 Z819 80),(R Z4390 u103 103),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1532 93),Z5299,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2330 45),Z6486,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u128 (R u127 Z3294 127) 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3620,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1127,Z4702,Z1127,Z1127⟩,⟨Z1826,(R Z5562 u103 103),Z1826,Z1826⟩,⟨(R u113 Z2553 113),Z7231,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z300,Z3873,Z300,Z300⟩,⟨(R u84 Z1245 84),(R Z4847 u72 72),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R (R Z2078 u72 72) u103 103),Z5733,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2771,(R Z7610 u40 40),Z2771,Z2771⟩⟩,⟨⟨Z557,Z4198,Z557,Z557⟩,⟨Z1412,(R Z5170 u103 103),Z1412,Z1412⟩,⟨Z2230,Z6054,Z2230,Z2230⟩,⟨Z2964,(R Z7773 u40 40),Z2964,Z2964⟩⟩,⟨⟨(R u84 Z920 84),Z4451,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5434,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u109 Z2363 109),(R Z6614 u40 40),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3682,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1158,(R (R Z4760 u72 72) u103 103),Z1158,Z1158⟩,⟨(R u68 Z1862 68),(R (R Z5605 u60 60) u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u113 Z2602 113),(R Z7335 u40 40),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z3994 u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1323,(R Z4885 u72 72),Z1323,Z1323⟩,⟨Z2145,(R (R Z5776 u60 60) u124 124),Z2145,Z2145⟩,⟨Z2787,Z7653,Z2787,Z2787⟩⟩,⟨⟨(R (R u12 (R Z591 u4 4) 12) u16 16),(R (R Z4243 u60 60) u124 124),(R (R u12 (R Z591 u4 4) 12) u16 16),(R (R u12 (R Z591 u4 4) 12) u16 16)⟩,⟨(R u29 Z1473 29),Z5218,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u12 Z2257 12),Z6150,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R (R Z3020 u60 60) u63 63),Z7830,(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩,⟨⟨(R u84 Z969 84),(R Z4522 u103 103),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u128 (R u80 Z1642 80) 128),(R (R Z5461 u60 60) u124 124),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6975,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,Z3439⟩⟩,⟨⟨⟨(R (R (R u68 Z189 68) u72 72) u76 76),Z3760,(R (R (R u68 Z189 68) u72 72) u76 76),(R (R (R u68 Z189 68) u72 72) u76 76)⟩,⟨Z1187,(R Z4800 u72 72),Z1187,Z1187⟩,⟨Z1951,(R (R Z5650 u60 60) u124 124),Z1951,Z1951⟩,⟨(R u84 Z2661 84),Z7395,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z455,(R (R (R Z4039 u60 60) u72 72) u124 124),Z455,Z455⟩,⟨Z1354,Z5097,Z1354,Z1354⟩,⟨Z2177,(R (R Z5811 u60 60) u124 124),Z2177,Z2177⟩,⟨Z2841,Z7685,Z2841,Z2841⟩⟩,⟨⟨(R u80 Z711 80),(R Z4340 u103 103),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1500,Z5252,Z1500,Z1500⟩,⟨(R u45 Z2303 45),Z6386,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u84 (R u68 Z1025 68) 84),(R (R Z4580 u60 60) u124 124),(R u84 (R u68 Z1025 68) 84),(R u84 (R u68 Z1025 68) 84)⟩,⟨Z1734,Z5488,Z1734,Z1734⟩,⟨(R u49 Z2496 49),(R Z7087 u40 40),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3572,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1095,(R (R Z4663 u60 60) u124 124),Z1095,Z1095⟩,⟨Z1791,Z5533,Z1791,Z1791⟩,⟨(R u49 Z2524 49),(R Z7146 u40 40),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z282,Z3827,Z282,Z282⟩,⟨Z1221,(R Z4827 u72 72),Z1221,Z1221⟩,⟨Z1976,(R (R Z5705 u60 60) u124 124),Z1976,Z1976⟩,⟨Z2748,(R Z7544 u40 40),Z2748,Z2748⟩⟩,⟨⟨Z512,Z4171,Z512,Z512⟩,⟨Z1400,Z5150,Z1400,Z1400⟩,⟨Z2211,(R (R Z5854 u60 60) u124 124),Z2211,Z2211⟩,⟨Z2889,Z7716,Z2889,Z2889⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4402,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1536 93),(R (R Z5307 u60 60) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2334 45),(R Z6538 u40 40),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u128 Z3304 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3641,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1136,(R (R Z4711 u60 60) u124 124),Z1136,Z1136⟩,⟨(R u68 Z1848 68),(R (R Z5569 u60 60) u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u113 Z2557 113),(R Z7240 u40 40),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z309,Z3877,Z309,Z309⟩,⟨(R u93 Z1281 93),(R Z4855 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2082 u72 72),Z5739,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2775,(R Z7635 u40 40),Z2775,Z2775⟩⟩,⟨⟨(R Z561 u76 76),Z4210,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u12 Z1419 12),Z5179,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2236,Z6074,Z2236,Z2236⟩,⟨Z2979,(R Z7797 u40 40),Z2979,Z2979⟩⟩,⟨⟨(R u84 Z924 84),Z4470,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1593 93),(R (R Z5440 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2382,Z6678,Z2382,Z2382⟩,Z3341⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3710,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1167,(R (R (R Z4765 u60 60) u72 72) u124 124),Z1167,Z1167⟩,⟨Z1871,(R (R Z5622 u60 60) u124 124),Z1871,Z1871⟩,⟨(R u113 Z2613 113),Z7344,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R (R Z375 u4 4) u16 16) u40 40),(R Z4010 u72 72),(R (R (R Z375 u4 4) u16 16) u40 40),(R (R (R Z375 u4 4) u16 16) u40 40)⟩,⟨Z1330,(R (R (R Z4895 u60 60) u72 72) u124 124),Z1330,Z1330⟩,⟨Z2154,(R (R Z5786 u60 60) u124 124),Z2154,Z2154⟩,⟨Z2806,(R Z7660 u40 40),Z2806,Z2806⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4248,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1483 29),Z5224,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2270,(R Z6202 u40 40),Z2270,Z2270⟩,(R (R Z3024 u60 60) u63 63)⟩,⟨⟨Z980,Z4534,Z980,Z980⟩,⟨(R u128 (R u80 Z1652 80) 128),(R (R Z5470 u60 60) u124 124),(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6984 u40 40),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3764,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1195,(R Z4804 u72 72),Z1195,Z1195⟩,⟨Z1957,(R (R Z5669 u60 60) u124 124),Z1957,Z1957⟩,⟨(R u84 Z2670 84),Z7502,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u12 Z472 12),(R Z4044 u72 72),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1358,Z5109,Z1358,Z1358⟩,⟨Z2181,(R Z5819 u103 103),Z2181,Z2181⟩,⟨(R (R Z2864 u40 40) u64 64),Z7691,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R Z745 u16 16),Z4352,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1504 29),Z5271,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2313 109),Z6434,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u128 Z3195 128)⟩,⟨⟨(R u84 Z1030 84),Z4608,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1749,Z5495,Z1749,Z1749⟩,⟨(R u113 Z2508 113),Z7107,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3591,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1108,Z4678,Z1108,Z1108⟩,⟨(R Z1812 u103 103),(R (R Z5539 u60 60) u124 124),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2529 49),(R Z7150 u40 40),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z292,Z3847,Z292,Z292⟩,⟨(R u84 Z1228 84),(R (R (R Z4835 u60 60) u72 72) u124 124),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R Z1999 u40 40),Z5720,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2754,Z7576,Z2754,Z2754⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4179 u60 60) u124 124),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1404,Z5159,Z1404,Z1404⟩,⟨Z2218,Z5864,Z2218,Z2218⟩,⟨(R u113 Z2927 113),(R Z7743 u40 40),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4412 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1555 29),Z5420,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2338 45),Z6546,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u128 (R Z3316 u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3651,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1143,(R (R Z4723 u60 60) u124 124),Z1143,Z1143⟩,⟨(R u68 Z1854 68),(R (R Z5578 u60 60) u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u49 Z2577 49),(R Z7265 u40 40),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z321,Z3935,Z321,Z321⟩,⟨(R u93 Z1293 93),(R (R (R Z4865 u60 60) u72 72) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2115 109),Z5745,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2779,Z7639,Z2779,Z2779⟩⟩,⟨⟨(R u12 Z568 12),(R Z4222 u103 103),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u84 Z1441 84),Z5185,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2240,Z6090,Z2240,Z2240⟩,⟨Z2991,(R Z7801 u40 40),Z2991,Z2991⟩⟩,⟨⟨Z934,Z4494,Z934,Z934⟩,⟨(R Z1627 u16 16),Z5449,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u45 Z2393 45),(R Z6924 u40 40),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3724,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1172,(R Z4771 u72 72),Z1172,Z1172⟩,⟨(R u109 Z1917 109),(R (R (R Z5629 u60 60) u103 103) u124 124),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2617 113),Z7349,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z406,(R (R Z4018 u72 72) u103 103),Z406,Z406⟩,⟨Z1341,(R (R (R Z4901 u60 60) u72 72) u124 124),Z1341,Z1341⟩,⟨Z2159,Z5797,Z2159,Z2159⟩,⟨Z2817,(R Z7664 u40 40),Z2817,Z2817⟩⟩,⟨⟨Z671,Z4322,Z671,Z671⟩,⟨(R u93 Z1487 93),Z5231,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6246,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,(R u127 Z3042 127)⟩,⟨⟨(R u84 Z1017 84),Z4540,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5476,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u80 Z2468 80),(R Z7011 u40 40),(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3774,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1199,(R (R (R Z4810 u60 60) u72 72) u124 124),Z1199,Z1199⟩,⟨Z1964,(R Z5682 u103 103),Z1964,Z1964⟩,⟨(R u49 Z2682 49),Z7506,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z491,Z4134,Z491,Z491⟩,⟨Z1369,Z5118,Z1369,Z1369⟩,⟨Z2185,(R (R (R Z5825 u60 60) u103 103) u124 124),Z2185,Z2185⟩,⟨(R u128 Z2868 128),Z7702,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4358 u60 60) u124 124),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1508 29),Z5281,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2318 109),Z6454,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u128 (R u127 Z3243 127) 128)⟩,⟨⟨(R u84 (R u68 Z1034 68) 84),Z4616,(R u84 (R u68 Z1034 68) 84),(R u84 (R u68 Z1034 68) 84)⟩,⟨Z1753,Z5501,Z1753,Z1753⟩,⟨(R u113 Z2512 113),Z7111,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3536,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1070 93),(R (R (R Z4640 u60 60) u103 103) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1763,(R (R Z5518 u60 60) u124 124),Z1763,Z1763⟩,⟨(R u113 Z2517 113),Z7121,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z258,Z3800,Z258,Z258⟩,⟨Z1205,(R (R Z4818 u72 72) u103 103),Z1205,Z1205⟩,⟨Z1969,Z5691,Z1969,Z1969⟩,⟨(R u113 Z2720 113),(R Z7523 u40 40),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z504,Z4150,Z504,Z504⟩,⟨Z1381,Z5125,Z1381,Z1381⟩,⟨Z2197,(R (R (R Z5835 u60 60) u103 103) u124 124),Z2197,Z2197⟩,⟨(R u128 Z2875 128),(R Z7708 u40 40),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R u80 Z806 80),Z4376,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1529 93),(R Z5290 u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2326 109),Z6474,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3617,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1119,(R (R Z4698 u60 60) u124 124),Z1119,Z1119⟩,⟨Z1818,(R (R Z5556 u60 60) u124 124),Z1818,Z1818⟩,⟨(R u113 Z2550 113),Z7212,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3861,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1236,(R Z4842 u72 72),Z1236,Z1236⟩,⟨Z2068,(R Z5728 u103 103),Z2068,Z2068⟩,⟨Z2768,(R Z7607 u40 40),Z2768,Z2768⟩⟩,⟨⟨Z554,Z4194,Z554,Z554⟩,⟨Z1409,(R Z5166 u103 103),Z1409,Z1409⟩,⟨Z2224,Z6034,Z2224,Z2224⟩,⟨(R Z2942 u125 125),(R Z7770 u40 40),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R Z905 u20 20),Z4443,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1580 93),Z5426,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2360 109),(R Z6602 u40 40),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3327⟩⟩,⟨⟨⟨Z88,Z3677,Z88,Z88⟩,⟨Z1148,(R Z4755 u72 72),Z1148,Z1148⟩,⟨(R u68 Z1859 68),(R (R Z5595 u60 60) u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u49 Z2589 49),(R Z7324 u40 40),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z3984 u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1316,(R (R Z4876 u72 72) u103 103),Z1316,Z1316⟩,⟨Z2133,(R Z5762 u103 103),Z2133,Z2133⟩,⟨Z2784,Z7645,Z2784,Z2784⟩⟩,⟨⟨(R (R u12 (R Z587 u4 4) 12) u16 16),Z4238,(R (R u12 (R Z587 u4 4) 12) u16 16),(R (R u12 (R Z587 u4 4) 12) u16 16)⟩,⟨(R u29 Z1470 29),Z5211,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u12 Z2249 12),Z6130,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z2996 u124 124),Z7818,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z962,(R (R Z4504 u60 60) u124 124),Z962,Z962⟩,⟨(R (R Z1632 u16 16) u64 64),Z5458,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u109 Z2412 109),Z6971,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3756,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1179,(R (R (R Z4781 u60 60) u72 72) u124 124),Z1179,Z1179⟩,⟨(R Z1945 u40 40),(R (R Z5644 u60 60) u124 124),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2651 u20 20),(R Z7370 u40 40),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4034 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1349,Z5090,Z1349,Z1349⟩,⟨Z2171,Z5807,Z2171,Z2171⟩,⟨(R u127 Z2831 127),Z7670,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R u80 Z708 80),Z4334,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1494 93),Z5243,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2300 45),(R Z6370 u40 40),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u84 Z1022 84),Z4546,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5484 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z7061,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3547,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1083 93),Z4656,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1787,Z5527,Z1787,Z1787⟩,⟨(R u113 Z2521 113),Z7138,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z263,Z3823,Z263,Z263⟩,⟨Z1215,(R Z4822 u72 72),Z1215,Z1215⟩,⟨Z1973,(R (R Z5699 u60 60) u124 124),Z1973,Z1973⟩,⟨Z2736,(R Z7541 u40 40),Z2736,Z2736⟩⟩,⟨⟨(R Z508 u76 76),(R Z4159 u103 103),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1393,Z5139,Z1393,Z1393⟩,⟨Z2204,(R (R Z5847 u60 60) u124 124),Z2204,Z2204⟩,⟨(R u128 Z2881 128),Z7713,(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R Z4392 u103 103),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1533 93),(R (R Z5300 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2331 45),(R Z6502 u40 40),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u128 (R u127 Z3298 127) 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3632,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1128,Z4703,Z1128,Z1128⟩,⟨Z1832,(R (R (R Z5563 u60 60) u103 103) u124 124),Z1832,Z1832⟩,⟨(R u113 Z2554 113),Z7233,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z306,Z3874,Z306,Z306⟩,⟨(R Z1251 u72 72),(R Z4850 u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R Z5735 u60 60) u124 124),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2772,Z7614,Z2772,Z2772⟩⟩,⟨⟨Z558,Z4200,Z558,Z558⟩,⟨Z1413,Z5173,Z1413,Z1413⟩,⟨Z2231,Z6062,Z2231,Z2231⟩,⟨Z2965,(R Z7774 u40 40),Z2965,Z2965⟩⟩,⟨⟨(R u84 Z921 84),(R (R Z4458 u60 60) u124 124),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1590 93),Z5436,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2364 109),Z6634,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3684,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1160,(R Z4761 u72 72),Z1160,Z1160⟩,⟨(R u68 Z1863 68),(R (R Z5614 u60 60) u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u113 Z2603 113),Z7336,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z352 u103 103),(R Z3996 u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1327,(R (R (R Z4886 u60 60) u72 72) u124 124),Z1327,Z1327⟩,⟨Z2150,(R (R Z5780 u60 60) u124 124),Z2150,Z2150⟩,⟨Z2793,Z7654,Z2793,Z2793⟩⟩,⟨⟨Z618,(R (R Z4244 u60 60) u124 124),Z618,Z618⟩,⟨(R u29 Z1474 29),(R (R Z5219 u60 60) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u12 Z2260 12),Z6154,(R u12 Z2260 12),(R u12 Z2260 12)⟩,(R (R Z3021 u60 60) u63 63)⟩,⟨⟨(R u84 Z970 84),(R Z4523 u103 103),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5462,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨Z2435,Z6977,Z2435,Z2435⟩,Z3451⟩⟩,⟨⟨⟨Z194,Z3761,Z194,Z194⟩,⟨Z1190,(R Z4801 u72 72),Z1190,Z1190⟩,⟨Z1953,Z5654,Z1953,Z1953⟩,⟨(R u84 Z2664 84),Z7489,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z459,(R (R (R Z4040 u60 60) u72 72) u124 124),Z459,Z459⟩,⟨Z1355,(R (R Z5099 u60 60) u124 124),Z1355,Z1355⟩,⟨Z2178,(R (R Z5814 u60 60) u124 124),Z2178,Z2178⟩,⟨Z2844,Z7688,Z2844,Z2844⟩⟩,⟨⟨(R u80 Z712 80),Z4344,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1501 29),Z5253,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2304 45),Z6402,(R u45 Z2304 45),(R u45 Z2304 45)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u84 Z1026 84),Z4596,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1735,Z5489,Z1735,Z1735⟩,⟨(R u49 Z2505 49),Z7095,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3575,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1101,(R (R Z4664 u60 60) u124 124),Z1101,Z1101⟩,⟨Z1799,(R Z5534 u103 103),Z1799,Z1799⟩,⟨(R u49 Z2525 49),(R Z7147 u40 40),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z283,Z3829,Z283,Z283⟩,⟨(R Z1223 u20 20),(R (R Z4830 u72 72) u103 103),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z1990,Z5712,Z1990,Z1990⟩,⟨Z2749,Z7567,Z2749,Z2749⟩⟩,⟨⟨(R u12 Z513 12),Z4175,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1401,(R (R Z5154 u60 60) u124 124),Z1401,Z1401⟩,⟨Z2212,(R (R Z5857 u60 60) u124 124),Z2212,Z2212⟩,⟨Z2893,(R Z7733 u40 40),Z2893,Z2893⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4404,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨Z1552,Z5308,Z1552,Z1552⟩,⟨(R u45 Z2335 45),Z6541,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u128 Z3305 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3642,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1139,(R (R Z4712 u60 60) u124 124),Z1139,Z1139⟩,⟨Z1850,Z5573,Z1850,Z1850⟩,⟨(R u113 Z2558 113),Z7245,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z310,Z3878,Z310,Z310⟩,⟨(R u93 Z1286 93),(R (R (R Z4856 u60 60) u72 72) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2083,(R (R Z5740 u60 60) u124 124),Z2083,Z2083⟩,⟨Z2776,Z7636,Z2776,Z2776⟩⟩,⟨⟨(R Z562 u76 76),Z4214,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u12 Z1425 12),(R (R Z5180 u60 60) u124 124),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2237,Z6078,Z2237,Z2237⟩,⟨Z2982,(R Z7798 u40 40),Z2982,Z2982⟩⟩,⟨⟨Z926,Z4471,Z926,Z926⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5441,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u45 Z2383 45),(R Z6893 u40 40),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3385⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3716,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1169,(R Z4766 u72 72),Z1169,Z1169⟩,⟨(R u45 Z1873 45),(R Z5626 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2614 113),(R Z7345 u40 40),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R Z4012 u72 72),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1335,(R Z4896 u72 72),Z1335,Z1335⟩,⟨Z2156,(R Z5790 u103 103),Z2156,Z2156⟩,⟨(R Z2809 u63 63),(R Z7661 u40 40),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4314,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1484 93),Z5228,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2273,Z6206,Z2273,Z2273⟩,(R u127 Z3037 127)⟩,⟨⟨Z981,Z4535,Z981,Z981⟩,⟨Z1659,(R Z5473 u103 103),Z1659,Z1659⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6987,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3765,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1196,(R (R Z4805 u72 72) u103 103),Z1196,Z1196⟩,⟨Z1960,Z5674,Z1960,Z1960⟩,⟨(R u84 Z2673 84),Z7503,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u12 Z475 12),Z4123,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1359,Z5110,Z1359,Z1359⟩,⟨Z2182,(R (R (R Z5820 u60 60) u103 103) u124 124),Z2182,Z2182⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z7697 u40 40),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4354,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1505 29),(R (R Z5274 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2314 109),Z6449,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u128 Z3198 128)⟩,⟨⟨(R u84 (R u68 Z1031 68) 84),(R (R Z4610 u60 60) u124 124),(R u84 (R u68 Z1031 68) 84),(R u84 (R u68 Z1031 68) 84)⟩,⟨Z1750,(R (R Z5496 u60 60) u124 124),Z1750,Z1750⟩,⟨(R u113 Z2509 113),Z7108,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3613,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1111,(R (R Z4682 u60 60) u124 124),Z1111,Z1111⟩,⟨(R Z1813 u103 103),Z5540,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2530 49),Z7156,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z293,Z3848,Z293,Z293⟩,⟨Z1229,(R Z4836 u72 72),Z1229,Z1229⟩,⟨(R Z2001 u40 40),Z5721,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2757,(R Z7580 u40 40),Z2757,Z2757⟩⟩,⟨⟨Z531,(R (R Z4180 u60 60) u124 124),Z531,Z531⟩,⟨Z1405,Z5161,Z1405,Z1405⟩,⟨Z2219,(R (R Z5866 u60 60) u124 124),Z2219,Z2219⟩,⟨(R u113 Z2928 113),(R Z7744 u40 40),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4414,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1556 29),Z5422,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2339 45),Z6550,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3652,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1144,(R (R Z4724 u60 60) u124 124),Z1144,Z1144⟩,⟨Z1855,Z5579,Z1855,Z1855⟩,⟨(R u49 Z2578 49),Z7275,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z323,Z3946,Z323,Z323⟩,⟨(R u93 Z1299 93),(R (R Z4868 u72 72) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2116 109),(R (R Z5747 u60 60) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2780,Z7640,Z2780,Z2780⟩⟩,⟨⟨(R u12 Z569 12),(R Z4224 u103 103),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u84 Z1444 84),(R (R Z5187 u60 60) u124 124),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2241,Z6102,Z2241,Z2241⟩,⟨Z2992,(R Z7803 u40 40),Z2992,Z2992⟩⟩,⟨⟨Z936,Z4496,Z936,Z936⟩,⟨(R Z1628 u64 64),(R (R Z5451 u60 60) u124 124),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u45 Z2395 45),Z6948,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3726,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1173,(R Z4773 u72 72),Z1173,Z1173⟩,⟨(R Z1920 u103 103),(R Z5630 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2626,Z7350,Z2626,Z2626⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4019 u72 72) u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1342,(R (R Z5070 u60 60) u124 124),Z1342,Z1342⟩,⟨Z2161,(R (R Z5799 u60 60) u124 124),Z2161,Z2161⟩,⟨(R u127 Z2818 127),(R Z7665 u40 40),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R Z692 u16 16),Z4326,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1489 93),(R (R Z5232 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6274,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,(R u127 Z3043 127)⟩,⟨⟨(R u84 (R u68 Z1018 68) 84),(R (R Z4541 u60 60) u124 124),(R u84 (R u68 Z1018 68) 84),(R u84 (R u68 Z1018 68) 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5478 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z7012 u40 40),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,Z3463⟩⟩,⟨⟨⟨Z244,Z3793,Z244,Z244⟩,⟨Z1200,(R Z4811 u72 72),Z1200,Z1200⟩,⟨Z1965,(R (R (R Z5684 u60 60) u103 103) u124 124),Z1965,Z1965⟩,⟨(R u113 Z2708 113),Z7509,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z492,Z4136,Z492,Z492⟩,⟨Z1370,(R Z5119 u103 103),Z1370,Z1370⟩,⟨Z2186,(R (R (R Z5829 u60 60) u103 103) u124 124),Z2186,Z2186⟩,⟨Z2870,Z7703,Z2870,Z2870⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4359 u60 60) u124 124),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1509 29),(R (R Z5282 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2319 109),Z6458,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u128 (R u127 Z3244 127) 128)⟩,⟨⟨(R u84 (R u68 Z1035 68) 84),(R Z4624 u103 103),(R u84 (R u68 Z1035 68) 84),(R u84 (R u68 Z1035 68) 84)⟩,⟨Z1755,(R (R Z5503 u60 60) u124 124),Z1755,Z1755⟩,⟨(R u113 Z2513 113),Z7112,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3542,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1076 93),(R Z4642 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1765,Z5523,Z1765,Z1765⟩,⟨(R u113 Z2518 113),(R Z7129 u40 40),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z259,Z3813,Z259,Z259⟩,⟨Z1209,(R Z4819 u72 72),Z1209,Z1209⟩,⟨Z1970,Z5693,Z1970,Z1970⟩,⟨(R u113 Z2726 113),(R Z7531 u40 40),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z505,Z4152,Z505,Z505⟩,⟨Z1382,(R Z5130 u103 103),Z1382,Z1382⟩,⟨Z2198,(R (R Z5840 u60 60) u124 124),Z2198,Z2198⟩,⟨(R u128 Z2877 128),(R Z7709 u40 40),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u80 Z807 80),Z4378,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1530 93),Z5292,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6478,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,(R u128 (R u127 Z3292 127) 128)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3618,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1122,(R (R Z4699 u60 60) u124 124),Z1122,Z1122⟩,⟨Z1820,(R Z5560 u103 103),Z1820,Z1820⟩,⟨(R u113 Z2551 113),Z7227,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z298,Z3866,Z298,Z298⟩,⟨(R u84 Z1238 84),(R Z4845 u72 72),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2070,(R (R (R Z5729 u60 60) u103 103) u124 124),Z2070,Z2070⟩,⟨Z2769,(R Z7608 u40 40),Z2769,Z2769⟩⟩,⟨⟨Z555,Z4195,Z555,Z555⟩,⟨Z1410,(R Z5167 u103 103),Z1410,Z1410⟩,⟨Z2225,Z6046,Z2225,Z2225⟩,⟨Z2946,(R Z7771 u40 40),Z2946,Z2946⟩⟩,⟨⟨(R Z906 u20 20),Z4444,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1581 93),(R (R Z5428 u60 60) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2361 109),(R Z6606 u40 40),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3679,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1154,(R Z4757 u72 72),Z1154,Z1154⟩,⟨(R u68 Z1860 68),Z5603,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u49 Z2590 49),Z7332,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z3990 u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1321,(R (R (R (R Z4880 u60 60) u72 72) u103 103) u124 124),Z1321,Z1321⟩,⟨Z2136,(R (R (R Z5765 u60 60) u103 103) u124 124),Z2136,Z2136⟩,⟨Z2785,Z7646,Z2785,Z2785⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4240,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1471 29),Z5213,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u12 Z2251 12),(R Z6137 u40 40),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z2998 u124 124),Z7819,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u84 Z967 84),Z4506,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u80 Z1638 80),Z5459,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6973,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3434⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),Z3758,(R u84 (R u68 Z177 68) 84),(R u84 (R u68 Z177 68) 84)⟩,⟨Z1184,(R Z4782 u72 72),Z1184,Z1184⟩,⟨(R Z1946 u40 40),Z5645,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z7375 u40 40),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4035 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1350,Z5093,Z1350,Z1350⟩,⟨Z2175,(R (R Z5808 u60 60) u124 124),Z2175,Z2175⟩,⟨(R Z2836 u103 103),Z7671,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u80 Z709 80),Z4336,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1496 93),(R (R Z5244 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2301 45),(R Z6371 u40 40),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3158⟩,⟨⟨(R u84 (R u68 Z1023 68) 84),(R (R Z4578 u60 60) u124 124),(R u84 (R u68 Z1023 68) 84),(R u84 (R u68 Z1023 68) 84)⟩,⟨Z1712,(R (R (R Z5485 u60 60) u103 103) u124 124),Z1712,Z1712⟩,⟨(R u128 (R u80 Z2481 80) 128),Z7066,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3564,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1088 93),Z4660,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1788,(R (R Z5529 u60 60) u124 124),Z1788,Z1788⟩,⟨Z2522,Z7143,Z2522,Z2522⟩⟩,⟨⟨Z267,Z3825,Z267,Z267⟩,⟨Z1216,(R (R (R Z4823 u60 60) u72 72) u124 124),Z1216,Z1216⟩,⟨Z1974,Z5700,Z1974,Z1974⟩,⟨Z2742,(R Z7542 u40 40),Z2742,Z2742⟩⟩,⟨⟨(R Z509 u76 76),(R Z4160 u103 103),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1394,Z5143,Z1394,Z1394⟩,⟨Z2209,Z5848,Z2209,Z2209⟩,⟨(R u128 Z2883 128),Z7714,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4394,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1534 93),(R (R Z5304 u60 60) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2332 45),Z6514,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u128 (R u127 Z3299 127) 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3633,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1131,Z4704,Z1131,Z1131⟩,⟨(R (R Z1840 u4 4) u40 40),(R Z5564 u103 103),(R (R Z1840 u4 4) u40 40),(R (R Z1840 u4 4) u40 40)⟩,⟨(R u113 Z2555 113),Z7235,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z307,Z3875,Z307,Z307⟩,⟨Z1254,(R (R Z4851 u72 72) u103 103),Z1254,Z1254⟩,⟨(R (R Z2080 u72 72) u103 103),Z5736,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2773,Z7633,Z2773,Z2773⟩⟩,⟨⟨(R Z559 u76 76),Z4206,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1414,(R (R Z5175 u60 60) u124 124),Z1414,Z1414⟩,⟨Z2233,Z6066,Z2233,Z2233⟩,⟨(R Z2970 u60 60),Z7779,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u84 Z922 84),(R (R Z4459 u60 60) u124 124),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1591 93),Z5438,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2365 109),Z6654,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3688,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1161,(R Z4763 u72 72),Z1161,Z1161⟩,⟨(R u68 Z1864 68),Z5619,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u113 Z2604 113),Z7338,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z356,(R Z3998 u72 72),Z356,Z356⟩,⟨Z1328,(R Z4887 u72 72),Z1328,Z1328⟩,⟨Z2151,Z5781,Z2151,Z2151⟩,⟨Z2797,Z7655,Z2797,Z2797⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4246,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1475 29),Z5220,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2263 u60 60),Z6186,(R Z2263 u60 60),(R Z2263 u60 60)⟩,(R (R Z3022 u60 60) u63 63)⟩,⟨⟨(R u84 Z971 84),Z4527,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u80 Z1649 80),Z5464,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R (R Z2456 u40 40) u64 64),Z6979,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3762,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1193,(R Z4802 u72 72),Z1193,Z1193⟩,⟨Z1954,Z5658,Z1954,Z1954⟩,⟨Z2666,(R Z7493 u40 40),Z2666,Z2666⟩⟩,⟨⟨Z465,(R Z4042 u72 72),Z465,Z465⟩,⟨Z1356,Z5100,Z1356,Z1356⟩,⟨Z2179,(R Z5817 u103 103),Z2179,Z2179⟩,⟨Z2847,(R Z7689 u40 40),Z2847,Z2847⟩⟩,⟨⟨Z722,Z4346,Z722,Z722⟩,⟨(R u29 Z1502 29),(R (R Z5255 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2306 45),(R Z6418 u40 40),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u84 (R u68 Z1027 68) 84),Z4604,(R u84 (R u68 Z1027 68) 84),(R u84 (R u68 Z1027 68) 84)⟩,⟨Z1736,(R (R Z5491 u60 60) u124 124),Z1736,Z1736⟩,⟨(R u113 Z2506 113),(R Z7099 u40 40),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3581,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1102,Z4666,Z1102,Z1102⟩,⟨Z1800,Z5537,Z1800,Z1800⟩,⟨(R u49 Z2526 49),(R Z7148 u40 40),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z290,Z3830,Z290,Z290⟩,⟨(R Z1224 u20 20),(R Z4831 u72 72),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z1996,(R (R Z5714 u60 60) u124 124),Z1996,Z1996⟩,⟨Z2750,(R Z7570 u40 40),Z2750,Z2750⟩⟩,⟨⟨(R u12 Z518 12),Z4176,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1402,(R Z5157 u103 103),Z1402,Z1402⟩,⟨Z2213,(R (R Z5860 u60 60) u124 124),Z2213,Z2213⟩,⟨(R u49 Z2895 49),(R Z7741 u40 40),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4410 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1553,(R (R Z5310 u60 60) u124 124),Z1553,Z1553⟩,⟨(R u45 Z2336 45),Z6542,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u128 Z3306 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3644,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1140,Z4716,Z1140,Z1140⟩,⟨(R u68 Z1851 68),(R (R Z5574 u60 60) u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2574,Z7246,Z2574,Z2574⟩⟩,⟨⟨Z319,Z3879,Z319,Z319⟩,⟨(R u93 Z1287 93),(R Z4857 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2084 45),Z5743,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2777,Z7637,Z2777,Z2777⟩⟩,⟨⟨(R Z563 u76 76),Z4219,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R (R Z1435 u20 20) u60 60),Z5183,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨Z2238,Z6082,Z2238,Z2238⟩,⟨Z2989,(R Z7799 u40 40),Z2989,Z2989⟩⟩,⟨⟨Z927,(R Z4482 u103 103),Z927,Z927⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z5446 u103 103),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u45 Z2384 45),Z6905,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3392⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3718,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1170,(R Z4769 u72 72),Z1170,Z1170⟩,⟨(R u109 Z1905 109),(R Z5627 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2615 113),Z7346,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R (R Z378 u4 4) u16 16) u40 40),(R Z4015 u72 72),(R (R (R Z378 u4 4) u16 16) u40 40),(R (R (R Z378 u4 4) u16 16) u40 40)⟩,⟨Z1336,(R (R (R Z4898 u60 60) u72 72) u124 124),Z1336,Z1336⟩,⟨Z2157,(R Z5792 u103 103),Z2157,Z2157⟩,⟨Z2810,(R Z7662 u40 40),Z2810,Z2810⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4316,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1485 93),Z5229,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2279,Z6214,Z2279,Z2279⟩,(R u127 Z3038 127)⟩,⟨⟨Z988,Z4536,Z988,Z988⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5474,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z7001 u40 40),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3767,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1197,(R Z4808 u72 72),Z1197,Z1197⟩,⟨Z1961,Z5675,Z1961,Z1961⟩,⟨(R Z2675 u124 124),(R Z7504 u40 40),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z476,Z4130,Z476,Z476⟩,⟨Z1360,Z5111,Z1360,Z1360⟩,⟨Z2183,(R Z5821 u103 103),Z2183,Z2183⟩,⟨(R (R Z2866 u40 40) u64 64),Z7698,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4356,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1506 29),(R Z5277 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2315 109),Z6450,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3209 u125 125)⟩,⟨⟨(R u84 (R u68 Z1032 68) 84),(R (R Z4611 u60 60) u124 124),(R u84 (R u68 Z1032 68) 84),(R u84 (R u68 Z1032 68) 84)⟩,⟨Z1751,Z5499,Z1751,Z1751⟩,⟨(R u113 Z2510 113),Z7109,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3614,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1114,(R (R Z4683 u60 60) u124 124),Z1114,Z1114⟩,⟨(R Z1814 u103 103),(R (R Z5548 u60 60) u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2531 49),Z7177,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3850,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1231,(R Z4838 u72 72),Z1231,Z1231⟩,⟨(R Z2002 u40 40),(R (R Z5722 u60 60) u124 124),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2762,(R Z7589 u40 40),Z2762,Z2762⟩⟩,⟨⟨Z538,Z4182,Z538,Z538⟩,⟨Z1406,(R (R Z5162 u60 60) u124 124),Z1406,Z1406⟩,⟨Z2221,(R (R Z5869 u60 60) u124 124),Z2221,Z2221⟩,⟨(R u113 Z2933 113),(R Z7745 u40 40),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4422,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1564 29),(R Z5423 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2356 109),Z6554,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3660,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1145,(R Z4751 u72 72),Z1145,Z1145⟩,⟨Z1856,(R (R Z5581 u60 60) u124 124),Z1856,Z1856⟩,⟨(R u49 Z2579 49),Z7308,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z340,(R Z3978 u72 72),Z340,Z340⟩,⟨Z1304,(R Z4872 u72 72),Z1304,Z1304⟩,⟨(R u109 Z2121 109),(R (R Z5750 u60 60) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2781,Z7641,Z2781,Z2781⟩⟩,⟨⟨(R u12 Z575 12),Z4227,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u84 Z1450 84),Z5188,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2242,Z6114,Z2242,Z2242⟩,⟨(R Z2993 u124 124),(R Z7804 u40 40),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z958 u20 20),Z4498,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5452,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2397 45),(R Z6951 u40 40),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3733,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1175,(R Z4775 u72 72),Z1175,Z1175⟩,⟨Z1924,Z5633,Z1924,Z1924⟩,⟨Z2628,Z7351,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z434 65),(R Z4024 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1343,Z5071,Z1343,Z1343⟩,⟨Z2164,Z5800,Z2164,Z2164⟩,⟨Z2820,Z7667,Z2820,Z2820⟩⟩,⟨⟨(R Z693 u16 16),Z4328,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1490 93),Z5233,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2297 45),Z6354,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u127 Z3044 127)⟩,⟨⟨(R u84 Z1019 84),(R (R Z4542 u60 60) u124 124),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5479,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u128 Z2473 128),(R Z7045 u40 40),(R u128 Z2473 128),(R u128 Z2473 128)⟩,Z3464⟩⟩,⟨⟨⟨Z247,Z3794,Z247,Z247⟩,⟨Z1201,(R Z4814 u72 72),Z1201,Z1201⟩,⟨Z1966,(R Z5685 u103 103),Z1966,Z1966⟩,⟨(R u113 Z2713 113),Z7510,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z495,Z4138,Z495,Z495⟩,⟨Z1374,Z5122,Z1374,Z1374⟩,⟨Z2187,(R Z5830 u103 103),Z2187,Z2187⟩,⟨(R u128 Z2871 128),(R Z7705 u40 40),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4360 u60 60) u124 124),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1510 29),(R Z5287 u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2321 109),(R Z6462 u40 40),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u128 (R u127 Z3245 127) 128)⟩,⟨⟨(R u84 Z1037 84),(R Z4630 u103 103),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1756,(R (R Z5506 u60 60) u124 124),Z1756,Z1756⟩,⟨(R u113 Z2514 113),Z7113,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3528⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35963 ok35963)
