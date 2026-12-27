import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s9997 : Store4 := (node (node (node (node (node (lf 57349) (lf 7449976939) (lf 138001997414448) (lf 57349)) (node (lf 14429642887) (lf 17114783983) (lf 14429642887) (lf 14429642887)) (node (lf 16443023509) (lf 138550008840236) (lf 16443023509) (lf 16443023509)) (node (lf 64327135043605) (lf 137997836648456) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 4764803079) (lf 132507192058031) (lf 138004547862596) (lf 4764803079)) (node (lf 125355869642884) (lf 3359007) (lf 125355869642884) (lf 125355869642884)) (node (lf 1024061) (lf 7822338331533634011208) (lf 1024061) (lf 1024061)) (node (lf 1810587) (lf 137998105083916) (lf 1810587) (lf 1810587))) (node (node (lf 109960357789828) (lf 16175194349) (lf 1130534364192292972) (lf 109960357789828)) (node (lf 401417) (lf 3408225) (lf 401417) (lf 401417)) (node (lf 40136939708425) (lf 138552693194836) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892581) (lf 1130494775867523092) (lf 1892581) (lf 1892581))) (node (node (lf 95667109314694) (lf 17114783959) (lf 95667109314694) (lf 95667109314694)) (node (lf 130303739076749) (lf 3359103) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679437) (lf 9372081013107238862932) (lf 1679437) (lf 1679437)) (node (lf 7047274535) (lf 891803996086911014) (lf 7047274535) (lf 7047274535)))) (node (node (node (lf 1106053) (lf 68727060930637) (lf 138003205521456) (lf 1106053)) (node (lf 172041) (lf 2072817) (lf 172041) (lf 172041)) (node (lf 16375906452) (lf 112161863598126) (lf 16375906452) (lf 16375906452)) (node (lf 1098999269653364884) (lf 1044920334828765192) (lf 1098999269653364884) (lf 1098999269653364884))) (node (node (lf 10134560903) (lf 1080995317913796782) (lf 1130531063107223622) (lf 10134560903)) (node (lf 3288653861) (lf 3457325) (lf 3288653861) (lf 3288653861)) (node (lf 11953940565911115726917) (lf 139651399532616) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 1728667) (lf 1130531059214909452) (lf 1728667) (lf 1728667))) (node (node (lf 5167751181) (lf 16577880275) (lf 5167751181) (lf 5167751181)) (node (lf 3154485291) (lf 3195245) (lf 3154485291) (lf 3154485291)) (node (lf 44535120437257) (lf 138552827412566) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315726437) (lf 747682760361295894) (lf 7315726437) (lf 7315726437))) (node (node (lf 1155209) (lf 1040507) (lf 1155209) (lf 1155209)) (node (lf 129753983254668) (lf 7527172396562072010796) (lf 129753983254668) (lf 129753983254668)) (node (lf 59928551661581) (lf 138552827412566) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577798375) (lf 972868789379727398) (lf 16577798375) (lf 16577798375)))) (node (node (node (lf 1409392645) (lf 130307900154029) (lf 138004547862576) (lf 1409392645)) (node (lf 19059408908) (lf 3178765) (lf 19059408908) (lf 19059408908)) (node (lf 16510140566) (lf 1425454) (lf 16510140566) (lf 16510140566)) (node (lf 9076798002144061571270) (lf 1071941932593037320) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 11208351879) (lf 62129856946281) (lf 129752774836304) (lf 11208351879)) (node (lf 319497) (lf 3293509) (lf 319497) (lf 319497)) (node (lf 1468220762355195910) (lf 116561923440716) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 14832804045) (lf 747682759824424974) (lf 14832804045) (lf 14832804045))) (node (node (lf 11610988677) (lf 16980549845) (lf 11610988677) (lf 11610988677)) (node (lf 11745452171) (lf 3482023) (lf 11745452171) (lf 11745452171)) (node (lf 119310502125705) (lf 139654083887216) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906709733) (lf 137999715532836) (lf 15906709733) (lf 15906709733))) (node (node (lf 945840594210685075) (lf 2056427) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 61026184060943) (lf 117659287601196) (lf 61026184060943) (lf 61026184060943)) (node (lf 1062970472097464460) (lf 698134917183275016) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040911015) (lf 1062940781927301158) (lf 16040911015) (lf 16040911015)))) (node (node (node (lf 11074084997) (lf 1957999) (lf 10402529348) (lf 11074084997)) (node (lf 1351717) (lf 3244303) (lf 1351717) (lf 1351717)) (node (lf 2056347) (lf 138550143057966) (lf 2056347) (lf 2056347)) (node (lf 729161) (lf 1130494775330652172) (lf 729161) (lf 729161))) (node (node (lf 7305658333200028598407) (lf 62129856716849) (lf 1062977065811017832) (lf 7305658333200028598407)) (node (lf 3288637449) (lf 3178833) (lf 3288637449) (lf 3288637449)) (node (lf 1035945575462789254) (lf 138552156323916) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 2883672) (lf 1130522263255973902) (lf 2883672) (lf 2883672))) (node (node (lf 1171471) (lf 17114783987) (lf 1171471) (lf 1171471)) (node (lf 59926672416805) (lf 3391869) (lf 59926672416805) (lf 59926672416805)) (node (lf 127556839325832) (lf 8855401042256591503444) (lf 127556839325832) (lf 127556839325832)) (node (lf 16443547813) (lf 91269867372582) (lf 16443547813) (lf 16443547813))) (node (node (lf 14295408773) (lf 16980549869) (lf 14295408773) (lf 14295408773)) (node (lf 130853629149326) (lf 9371900847131911159852) (lf 130853629149326) (lf 130853629149326)) (node (lf 14295916691) (lf 1130494775062216712) (lf 14295916691) (lf 14295916691)) (node (lf 132506789404873) (lf 1130537658029604902) (lf 132506789404873) (lf 132506789404873))))) (node (node (node (node (lf 90117) (lf 16040943819) (lf 10402529328) (lf 90117)) (node (lf 117657878806662) (lf 1148555360443678942) (lf 117657878806662) (lf 117657878806662)) (node (lf 1343636) (lf 139649520484396) (lf 1343636) (lf 1343636)) (node (lf 1098999269854716114) (lf 1130512367248523272) (lf 1098999269854716114) (lf 1098999269854716114))) (node (node (lf 1543626759) (lf 140203773485231) (lf 138004682096708) (lf 1543626759)) (node (lf 11745419399) (lf 3408159) (lf 11745419399) (lf 11745419399)) (node (lf 516143) (lf 8855355999663247949896) (lf 516143) (lf 516143)) (node (lf 2056415) (lf 85221547048972) (lf 2056415) (lf 2056415))) (node (node (lf 1006739467) (lf 16175194345) (lf 1130537662727225452) (lf 1006739467)) (node (lf 860209) (lf 3539297) (lf 860209) (lf 860209)) (node (lf 44535120453641) (lf 139652204838996) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925349) (lf 85222083657748) (lf 1925349) (lf 1925349))) (node (node (lf 9597722761) (lf 16577781975) (lf 9597722761) (lf 9597722761)) (node (lf 95119165653132) (lf 3383707) (lf 95119165653132) (lf 95119165653132)) (node (lf 59928820162629) (lf 131955757547606) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449927751) (lf 1130512369261789222) (lf 7449927751) (lf 7449927751)))) (node (node (node (lf 1204357) (lf 68727060930605) (lf 127553751547952) (lf 1204357)) (node (lf 1269907) (lf 17047716080) (lf 1269907) (lf 1269907)) (node (lf 1360022) (lf 8855355985369596788782) (lf 1360022) (lf 1360022)) (node (lf 1761367) (lf 1130531058946473992) (lf 1761367) (lf 1761367))) (node (node (lf 11208302727) (lf 1144046262788374702) (lf 1062958374113345606) (lf 11208302727)) (node (lf 401447) (lf 3547567) (lf 401447) (lf 401447)) (node (lf 11953940561512800755716) (lf 131955086458956) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 2056395) (lf 1062934733606715404) (lf 2056395) (lf 2056395))) (node (node (lf 9887797121270128132100) (lf 2007157) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11745468587) (lf 3244397) (lf 11745468587) (lf 11745468587)) (node (lf 57729259970569) (lf 139652339056726) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258181) (lf 85222217875478) (lf 7047258181) (lf 7047258181))) (node (node (lf 9530605704) (lf 2072827) (lf 9530605704) (lf 9530605704)) (node (lf 1433647) (lf 112161729380396) (lf 1433647) (lf 1433647)) (node (lf 129757137707210) (lf 139652339056726) (lf 129757137707210) (lf 129757137707210)) (node (lf 15638257863) (lf 1130522264866586662) (lf 15638257863) (lf 15638257863)))) (node (node (node (lf 4630618117) (lf 139104127393965) (lf 138004682096688) (lf 4630618117)) (node (lf 19193315342) (lf 3195149) (lf 19193315342) (lf 19193315342)) (node (lf 516157) (lf 138550143057966) (lf 516157) (lf 516157)) (node (lf 1777753) (lf 1130481581190922252) (lf 1777753) (lf 1777753))) (node (node (lf 11208417415) (lf 62129856946257) (lf 1130531064315183192) (lf 11208417415)) (node (lf 860199) (lf 3162439) (lf 860199) (lf 860199)) (node (lf 1468229558448218118) (lf 8855401037858544992332) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 16980353237) (lf 1130494775464869902) (lf 16980353237) (lf 16980353237))) (node (node (lf 13758472325) (lf 16443547861) (lf 13758472325) (lf 13758472325)) (node (lf 15772016811) (lf 3252619) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147913) (lf 2064508) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443580645) (lf 1044925283906158628) (lf 16443580645) (lf 16443580645))) (node (node (lf 1220629) (lf 2072701) (lf 1220629) (lf 1220629)) (node (lf 131403384938639) (lf 1409068) (lf 131403384938639) (lf 131403384938639)) (node (lf 7583965261) (lf 698136016694919176) (lf 7583965261) (lf 7583965261)) (node (lf 16577781959) (lf 1130533259983028262) (lf 16577781959) (lf 16577781959)))) (node (node (node (lf 10000375941) (lf 69826572574767) (lf 16844980292) (lf 10000375941)) (node (lf 1315106069726666756) (lf 3391773) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 16778608794) (lf 139649654702126) (lf 16778608794) (lf 16778608794)) (node (lf 119311441764553) (lf 85221546786828) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 1122313) (lf 62129722695761) (lf 1130533264412213352) (lf 1122313)) (node (lf 7046832165) (lf 3211601) (lf 7046832165) (lf 7046832165)) (node (lf 126458200121478) (lf 139651667968076) (lf 126458200121478) (lf 126458200121478)) (node (lf 2883664) (lf 1130531059349127182) (lf 2883664) (lf 2883664))) (node (node (lf 3154239499) (lf 16577880279) (lf 3154239499) (lf 3154239499)) (node (lf 59926672416781) (lf 3416479) (lf 59926672416781) (lf 59926672416781)) (node (lf 127557845983368) (lf 117661971955796) (lf 127557845983368) (lf 127557845983368)) (node (lf 1892455) (lf 137999849750566) (lf 1892455) (lf 1892455))) (node (node (lf 1237015) (lf 1139548161054703836) (lf 1237015) (lf 1237015)) (node (lf 130853629116558) (lf 9371909854331165917228) (lf 130853629116558) (lf 130853629116558)) (node (lf 14430134419) (lf 85221278351368) (lf 14430134419) (lf 14430134419)) (node (lf 1080992019110461640) (lf 10402431024) (lf 1080992019110461640) (lf 1080992019110461640))))) (node (node (node (node (lf 90119) (lf 9224444023324234301610) (lf 16844980272) (lf 90119)) (node (lf 188425) (lf 2089213) (lf 188425) (lf 188425)) (node (lf 1999012) (lf 9372080991117006307372) (lf 1999012) (lf 1999012)) (node (lf 990910679573217428) (lf 85221278613512) (lf 990910679573217428) (lf 990910679573217428))) (node (node (lf 4764852231) (lf 140203773452463) (lf 138005219033156) (lf 4764852231)) (node (lf 15503581351) (lf 3309861) (lf 15503581351) (lf 15503581351)) (node (lf 8523341871) (lf 1638472) (lf 8523341871) (lf 8523341871)) (node (lf 1728715) (lf 972862741059141644) (lf 1728715) (lf 1728715))) (node (node (lf 7453250302387237781643) (lf 16175177961) (lf 1130537662861443182) (lf 7453250302387237781643)) (node (lf 7046832137) (lf 3211625) (lf 7046832137) (lf 7046832137)) (node (lf 48933703852101) (lf 131955757547606) (lf 48933703852101) (lf 48933703852101)) (node (lf 1925351) (lf 1044920335634071572) (lf 1925351) (lf 1925351))) (node (node (lf 1171597) (lf 1144050111280365782) (lf 1171597) (lf 1171597)) (node (lf 129753983303844) (lf 3408255) (lf 129753983303844) (lf 129753983303844)) (node (lf 44535388872717) (lf 9298239994716249522262) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986798663) (lf 91269867634726) (lf 7986798663) (lf 7986798663)))) (node (node (node (lf 80273610948740) (lf 68726792233005) (lf 138004279394352) (lf 80273610948740)) (node (lf 1269899) (lf 3162371) (lf 1269899) (lf 1269899)) (node (lf 2015398) (lf 117659421818926) (lf 2015398) (lf 2015398)) (node (lf 135804250415303) (lf 1062934733338279944) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 13355786375) (lf 1144046262788341934) (lf 1130533262130511942) (lf 13355786375)) (node (lf 3288653833) (lf 3195205) (lf 3288653833) (lf 3288653833)) (node (lf 11953940565911115702276) (lf 1671244) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1663131) (lf 1130533258238197772) (lf 1663131) (lf 1663131))) (node (node (lf 11610988683) (lf 16443662549) (lf 11610988683) (lf 11610988683)) (node (lf 11611234443) (lf 3244399) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874249) (lf 1966192) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852630117) (lf 1062934734277804054) (lf 7852630117) (lf 7852630117))) (node (node (lf 1543675923) (lf 2089211) (lf 1543675923) (lf 1543675923)) (node (lf 26941189316623) (lf 8855355984270085161004) (lf 26941189316623) (lf 26941189316623)) (node (lf 120960038027404) (lf 138554572243056) (lf 120960038027404) (lf 120960038027404)) (node (lf 15638257831) (lf 1044926383417786406) (lf 15638257831) (lf 15638257831)))) (node (node (node (lf 9463472261) (lf 9298240007368016167116) (lf 138005084799024) (lf 9463472261)) (node (lf 19193643030) (lf 3244301) (lf 19193643030) (lf 19193643030)) (node (lf 1400987) (lf 9371900848231422787630) (lf 1400987) (lf 1400987)) (node (lf 729175) (lf 738675560435449868) (lf 729175) (lf 729175))) (node (node (lf 13355901063) (lf 62129856946225) (lf 1130533263338471512) (lf 13355901063)) (node (lf 7046750217) (lf 3227975) (lf 7046750217) (lf 7046750217)) (node (lf 118210990497927) (lf 117661435084876) (lf 118210990497927) (lf 118210990497927)) (node (lf 16980353229) (lf 137998239137806) (lf 16980353229) (lf 16980353229))) (node (node (lf 13758734477) (lf 2023543) (lf 13758734477) (lf 13758734477)) (node (lf 1417261) (lf 3187075) (lf 1417261) (lf 1417261)) (node (lf 128107668906121) (lf 2080894) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638241445) (lf 1130531060825522212) (lf 15638241445) (lf 15638241445))) (node (node (lf 696341) (lf 1711436586065756220) (lf 696341) (lf 696341)) (node (lf 96218677297294) (lf 139649520484396) (lf 96218677297294) (lf 96218677297294)) (node (lf 1513271052884082760) (lf 738675560167014408) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 15503777959) (lf 1071947981182058534) (lf 15503777959) (lf 15503777959)))) (node (node (node (lf 11074117765) (lf 13503521126143666995246) (lf 138004279394372) (lf 11074117765)) (node (lf 11611185285) (lf 3490077) (lf 11611185285) (lf 11611185285)) (node (lf 499757) (lf 9372080992216517935150) (lf 499757) (lf 499757)) (node (lf 1810635) (lf 137998104920076) (lf 1810635) (lf 1810635))) (node (node (lf 13490004103) (lf 62129722499121) (lf 1130534363923857512) (lf 13490004103)) (node (lf 303113) (lf 3318163) (lf 303113) (lf 303113)) (node (lf 1646665) (lf 131955623329876) (lf 1646665) (lf 1646665)) (node (lf 843877) (lf 1062934733740933134) (lf 843877) (lf 843877))) (node (node (lf 1215997189164187654) (lf 140204310323415) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 59926403915789) (lf 3473789) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772262603) (lf 138552693194836) (lf 15772262603) (lf 15772262603)) (node (lf 7449944167) (lf 91269867536422) (lf 7449944167) (lf 7449944167))) (node (node (lf 712727) (lf 1720444884832141374) (lf 712727) (lf 712727)) (node (lf 3288719405) (lf 131952938975276) (lf 3288719405) (lf 3288719405)) (node (lf 64327403610181) (lf 137997836484616) (lf 64327403610181) (lf 64327403610181)) (node (lf 131957033582820) (lf 16844881968) (lf 131957033582820) (lf 131957033582820))))) (node (node (node (node (lf 1161938600137375748) (lf 1941613) (lf 118757658394672) (lf 1161938600137375748)) (node (lf 729111) (lf 2089201) (lf 729111) (lf 729111)) (node (lf 1998996) (lf 109962840309806) (lf 1998996) (lf 1998996)) (node (lf 9003002018649834406036) (lf 137997836746760) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 9597689991) (lf 1144046262788374758) (lf 138001997496390) (lf 9597689991)) (node (lf 126455515504774) (lf 3391789) (lf 126455515504774) (lf 126455515504774)) (node (lf 1040447) (lf 138551887888456) (lf 1040447) (lf 1040447)) (node (lf 2056403) (lf 1130522263121756172) (lf 2056403) (lf 2056403))) (node (node (lf 1155085) (lf 132507124990184) (lf 1155085) (lf 1155085)) (node (lf 860169) (lf 3228009) (lf 860169) (lf 860169)) (node (lf 57729796874309) (lf 1753174) (lf 57729796874309) (lf 57729796874309)) (node (lf 133056612319460) (lf 1062934734143586324) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 1171593) (lf 1024123) (lf 1171593) (lf 1171593)) (node (lf 129753983303820) (lf 95669054717996) (lf 129753983303820) (lf 129753983303820)) (node (lf 59928820162573) (lf 9372026971011221946454) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040927463) (lf 137999850012710) (lf 16040927463) (lf 16040927463)))) (node (node (node (lf 1089541) (lf 110016382146554406048989228) (lf 129752774836272) (lf 1089541)) (node (lf 19059408916) (lf 3514795) (lf 19059408916) (lf 19059408916)) (node (lf 2015382) (lf 131953073193006) (lf 2015382) (lf 2015382)) (node (lf 119311441649815) (lf 1130533257969762312) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 10134610055) (lf 1974385) (lf 138004279394384) (lf 10134610055)) (node (lf 7046832167) (lf 3227973) (lf 7046832167) (lf 7046832167)) (node (lf 1630279) (lf 8855392030659290234956) (lf 1630279) (lf 1630279)) (node (lf 9224371956932425629850) (lf 1130537656284774412) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 13758472331) (lf 16980549861) (lf 13758472331) (lf 13758472331)) (node (lf 15772000427) (lf 3309935) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906183) (lf 138554572243056) (lf 128107668906183) (lf 128107668906183)) (node (lf 7315693637) (lf 90170355744804) (lf 7315693637) (lf 7315693637))) (node (node (lf 10134659219) (lf 2056435) (lf 10134659219) (lf 10134659219)) (node (lf 61026184060967) (lf 112161729380396) (lf 61026184060967) (lf 61026184060967)) (node (lf 1062970472097464460) (lf 139654083887216) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040911047) (lf 1130531060959739942) (lf 16040911047) (lf 16040911047)))) (node (node (node (lf 10000343173) (lf 9298226494919463764140) (lf 138001997414468) (lf 10000343173)) (node (lf 19193643022) (lf 3162383) (lf 19193643022) (lf 19193643022)) (node (lf 2056363) (lf 9372026949020989390894) (lf 2056363) (lf 2056363)) (node (lf 729173) (lf 747682759690207244) (lf 729173) (lf 729173))) (node (node (lf 13356032135) (lf 62129856913489) (lf 1130534362850115672) (lf 13356032135)) (node (lf 401445) (lf 3293511) (lf 401445) (lf 401445)) (node (lf 126457260597382) (lf 131955086458956) (lf 126457260597382) (lf 126457260597382)) (node (lf 17114587351) (lf 137998239301646) (lf 17114587351) (lf 17114587351))) (node (node (lf 918828891447050372) (lf 140204310421719) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 26941055082509) (lf 3219847) (lf 26941055082509) (lf 26941055082509)) (node (lf 118760746303624) (lf 139654889193596) (lf 118760746303624) (lf 118760746303624)) (node (lf 15906676901) (lf 1062939682415673380) (lf 15906676901) (lf 15906676901))) (node (node (lf 14295408787) (lf 1711436586065690684) (lf 14295408787) (lf 14295408787)) (node (lf 130853629149350) (lf 116559775957036) (lf 130853629149350) (lf 130853629149350)) (node (lf 14430150867) (lf 747682759421771784) (lf 14430150867) (lf 14430150867)) (node (lf 13282160193960349040712) (lf 1130534359494672422) (lf 13282160193960349040712) (lf 13282160193960349040712)))) (node (node (node (lf 11074183301) (lf 132507192090799) (lf 129752774836292) (lf 11074183301)) (node (lf 15369281669) (lf 3522845) (lf 15369281669) (lf 15369281669)) (node (lf 8389107757) (lf 112163608428616) (lf 8389107757) (lf 8389107757)) (node (lf 2056413) (lf 85221546950668) (lf 2056413) (lf 2056413))) (node (node (lf 13490004101) (lf 132507192107241) (lf 1130537662458789992) (lf 13490004101)) (node (lf 860197) (lf 3375457) (lf 860197) (lf 860197)) (node (lf 44535120453701) (lf 1736788) (lf 44535120453701) (lf 44535120453701)) (node (lf 876647) (lf 1130537656418992142) (lf 876647) (lf 876647))) (node (node (lf 11745222795) (lf 17114783975) (lf 11745222795) (lf 11745222795)) (node (lf 90673421238059478307651620) (lf 3506557) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758980235) (lf 139652204838996) (lf 13758980235) (lf 13758980235)) (node (lf 7047274567) (lf 137999849914406) (lf 7047274567) (lf 7047274567))) (node (node (lf 14429642899) (lf 1720444884832075838) (lf 14429642899) (lf 14429642899)) (node (lf 62125695688749) (lf 9372026947921477763116) (lf 62125695688749) (lf 62125695688749)) (node (lf 48933972254741) (lf 85221278515208) (lf 48933972254741) (lf 48933972254741)) (node (lf 128108541542600) (lf 108862053597232) (lf 128108541542600) (lf 128108541542600))))))
set_option maxRecDepth 524288 in
private def p9997 : Prog := (q (q (ReplayFast.packedGroup 6 0x2f609f844a811309a422e402783ba009a043c11d08dd0216090809080d708d40f180f104020872032c17303750186093827c80af048414d82d9011e095413a404b80ea0126090808e80870e9c1d281ae807301f404a4027839211aa007c2af04ed00260078027002a00240358039018202141e540398012009c00a806b002e00cc05880c107b1005600e8014804f0024013837b016e0dd2013c0bd01820f3a00ac1d701c20282004c0090052012a004c0150012015c0aa8041004e00ac016806100d200e402480ab07ca0f7409f804280af01a400b802b00ae021c1e480ab0795015e20380ab07d101261f080ab07fd00560248015081602ac1f64049802a030c05983d8802b00ac02540098012005400b4039835a06840b68017005a100c1cd83fb01c60ffa007c431007206840d6816b001e0eac02b80490719015e08a808d002a039402b4049807202f41eb4039801e0eac045808d003a003401c83cd01ba103a01cc08900ca035c1f8807b00920ef401c840e81bb035c1f88029015a0e3201cc11500b203b401c80f5007a0c1a044c035005a0222032c06501ba0e32032c065005a107c09f842a81bb052420f40d780ca00ac0198089879a02141c64065801e0eac00e83948093003c03283aa801f035c1c68049077a011c007802f0111035e02483bd008e035a024c0dd07e201640d681a1008e05bc08a80e7081e03d4076830900920b9a071c165027e00f418f40dd81ba0e34023802b001d037602c80470529035e013800e817707dc22982bc8173048413b40a9806e0702044c085079901ae00b806b06e600c41bb80ab06f501ae02c806a802f005c025c08b011a0e7c006400582ca04fc009817508960aec002828d009501860e8823f03f5005e00b806101520e24046808b001a02e41e9801f01120f12054c00f08ca02a40d681a102da003c00b8371070a0e441bf823902ca091419b40a98182005a021c39707ea0f8402183b08137079c113404380860a62030c0c3002f005c2058395018e0dec00c80bf079d005e045808d001a003c00b81d1048a07f200bc01700d6045404681e703da03dc0304017801e026c203815507f6006400b83c3022a038c1cd840308c6059405d83ff027e01d405440bb82720b8c08740a983a206840d48321031209440ff81c5042d026e1fd801707860e6c0d081a9032605fc0c2840308c605940a2803f0641003e05483fb01520e6c2078395001e037404d83ce801f02a41ca800f0137006400f837b01120f0a007c0a90736103c0b481cf072a003c1bd80bd079d003e1e7800f002e0f0c04d82a5056201d409640a9872a045407381ad03420bac1d58171083e0bbc1c6801901ae02a401f842b0862059409f82e881530bac1ca82ef071a02a401f82d281530bac1ca82ef071a00641eb8115015202ec1f8843903da029c0a9826701f10bbe175839501720f5c00f8089078d0bae08a80e7072a030417781ad03420e7c0b7838501b6059c175439f802e006408142ef835a06841b8801902e2035c1cf82ee852b00ec035418d82d20a5206cc18d021d035e06b80d90755035e06b80db07ad0e7e20c839f02c60e8a20cc16902ce10621cac08b011a003206cc0d9072911c603e809288df0124048420384e2080c0d742a1812e05ee15081b880e305ec038446d843609fe093827e84ab01cc12a445980b21162233c0a302150136028804d00190a4614e827e84ab092c083420580f6095408740f3806203ca0aec15d040907060fa80a6800f001c148804a826f070409b42b780320102079c0f3056d112e0098165037b05d415d82b9055a0acc0de4299804a112c078829881a7034c0e34295839e010c00980db00960a540954363832a0d8a232c1e703a208fc0fe4461839208ec0fb444988ca05d215ec013057906060c0832085af06140d2816c837b04ac0de813285ab077c09942bd82ca118215bc1f1014d099e0138136829f08d40a7420d84ce083213ec26904f90aae133844884ef099c13b427f84d209fa14fc2ab053d0a4e15e82b6851b0b5c149400785aa0a34003444b804a119a038c08b00e10816138820484f709ac13d4275824209d20dac1b5089511ae11881f685a707bc09b4139806a04e20c3c1b1030d0b2616b82c8852f0b5414b42cd85a60b320a7c0db039e05a40a74469802e0102233c1e302650a6602e82990569053e100820e827307ac0a7813885c707a40a782e288af03bc10e42d1806e115a0ffc1d303fd0a6616982988273063c09c40838012020a154c2d1055101be0378082819b0334006446585660ae2124c1c704de09240d742b385aa0aca231c1a1035a05b20fdc1e703f511860e581470255117e0d8816c841b047c106827688bb06ec13f845b853a0afa171c18d02710a0e136828285630af41584045811a0112150c2e30541116610c80f888af07d409b42e385c60afa22ac1b103090abe22a81ba852b0abc169829485970b4c16542ad85ae0ab216dc12b05960b4c15742a785b60a9a22ac2d90581114e15682d70589114606580f6838707040e18226889f0a3c16f444d808e081c2264449823a1122226c0cb01cd112e135821304f509d6133827485370b6c14d4449841609da116c0cb023508ae11581c504590b6616d82d885c30b8c150429d85c60b82147c28f0539111e1a681730659) (ReplayFast.packedGroup 6 0x864103802b005200940e4809b048e02840b1814f064605440358063004e0e9c0ec8005075d01ae10c811701f202a418580f100d502861198219022e028403180f9015202bc1ef40a1840e045c07383a102ce036c1764005800a04a204dc00304660864103802b07fa091c0b1832a804f006405080d50392000c014809b0742059c013817f0231026e00c80a101aa07740e480030052058c08c82c900bb0b142304025800608cc103841d02c6103420e8219005600a40cf81a7048e0c8c0a88433004a076421f8183006b05f41974025805200ac191821903a603741f7845101de0c2a010c1e903da0432002c2ad058a009a001c001084e073400240018002000c002c42f01861012001c1d5000209c413781c703da0f9c0558404800309c413780050002075409e4001804200040b18165000610ec00a83a880070014010800102c605940018241004200040b1809a800700ac009843b0266000a000c005004200ac09780290002004c012843b0006103411e832302b2018c05d83a8804b00ac0008013000a04bc014811704da000c099804701ce009400c81c2804b00d40ac823b0645000e138811704da089c11581f101e900060028029045e02cc0008015075202f40998392800302cc1178005004200a409b843b081a0ea400083bb01e60fbc0568063071500060e7802502ea06f415d82b900060b2415682b3052e000402e81bf01fa083a09bc005016608bc0148133017a030c1da413381e604ac09983db018a018c1bc4133816a02bc031837c82570e740578398817b11240a140b3800a0084095822f017a10341da80f301660f6a095c021045e001401480bb817a02ec1dd80f301ef02ac1f740bb83be072c05d40bd804a02f2035c3bb076a02bc1d94005800a01ac07b844108260914061843c81ef00840b1820700d600ac123822f005209c413781d5026101ae00280210056004c2208163082608f419b40058056008403580050266004c21d802b0026026e0618410802709c41358220800b00ac010806b045e026c0108015005609c413581d7042e0354002801302ca04da009c021002a00ac138826b03ae085c06a8005039600a418f801302560ab407b4005800a0ea2009c0150026050409bc0c3073903de01482bb02e9026e0158021048e01ae138826f03aa071c0ea827104d607b403582150266045c07b809a8267058c119832a81370fcc09b841080d707b40ea802904e2045c137822f03f204c40b1824507e6104407b80ef060d0086015827104d6051c20e81d50042108412282148043051c20e841b04e209b4010822f0466026c21140218296108c0f1806b028e10740ea841b005600a4138826f026204fc0b382cf07420a4c09980210291052e0a3841d03aa09c4137813c8293018c1c0413f828e10740ea83fd034a076c0f381ed08460f7c100845682630cac09f831e80d7051c20e8029076e04c415a806b07f904c6012826f04da04cc09881db03ca062c132842480d709c413682cd00d6108c0f38243044d051e06183fc8287009416a414184e209bc135801503ae0ea40e381f9042904fe0fc81c6827b079c0e3411180d20eb201ac38f018a1042014c029006a04440a18141083504461c3813f070100d60148035070607ac20b402b805600540d5819f02d500ae0d5819f02d900a608880290056042a09bc23901de0c3a088c13d056d00d609e803504aa044201ac035039a107401a814d083504661008231041d04461c0803584e206ac08c81a3033e04dc0e981f3028e00d408841478292052c09e8147056e0e1a09bc13d026e00d401b810a829307340a4838b027a095601682b6839b07540e64149829210ba0e9c27104de074a0f5c149084d0736138826f03d50696138826f038d05a6135826d051504a60e6817d02c604a2007c1730412003a000c13f02c6073c09980010255022610d8088829f05a400982db029d06760dd845b00c104560d2819d0305002608a8009040e039a0dec13f0379031e06381b884930474048404b8536012a106c44f0419074e0fa81c68343066419440c785220afa060c0c1018d05ee005807703a1030606081a0820b074c0ea810480a7014c006409382f6024a11fc29b010d00c60bd8094805f00bc018810a846b06540cb835a83e707cc124422183ae08520f5c1eb038d087e05180f4812f032c00e82e50546025a00ec12105360b6400e4097824e025a00ec085089a09da00dc01d0036040a076c0ed04f5007e083801f020908760938094841709440d9827a83ff01e422a4109833605dc22a409f813e04220fec0a308ce00bc07d41fb836e0a0a0e8c103035202820e1c1c3014107160bb819b038306c40c141af824e0b840d6c29d02a906a608181d9020d03b608281d701d906160d3819f030905fe16582c680eb01d40474099813205fa0b8c04702e1054e09081528343031c061838a818f0df4063840c82ff01cc0814171851e02120b7c16704ed0576130828281bf081c13c80df013204120aac061040a025204bc27f08b2025a0a9c277089e0212067c271019e046a0a2c20b0192037a09cc08b045904b6090808f089e09d2053c033014d03b60828107003e0282071c1b101c6060a069c0d30235027604e80e881cb033c0ae40e3834a05aa070c20904ed0376050801902b5035e10f8221038d)) (q (ReplayFast.packedGroup 6 0x760dc82c1013e0afa004c311001e008c004803d007e065c19e834300ae0b942364009801e00740048353004301340414009803a00b400780550012048c13581b5042601741278021006201ec0388080803b00a41a98193001e007404182e502ee094414d818700e6023c08e82f2805300a4016c34f01420d5a014c029041606e416082a7057e00b40d78350805b028417a80c9023a03fc06f402983720afc160829d053600a423682f300560cf2014c34300560bd200ec00f010600740d0846d0699008e007802300aa002400781b7024600a40bb81b100a600b40c98034805b05dc0db808b007600b40fd40298246020c01a40238052003c1428023024600d401fc199000b00141924035815200c2014c28506a5008e0118035012a06e401482c0806b020c0dc82c105b20aac1a6402381060d040dc82c3053e00d2003c12300620a840dc802300b60b0416c82ab000d00f603081b88073064c001403580560c02019c02b060900b611481ef032100a602582f6804f00fc01e800c8043014404e401d84a20712009c01d050a004a00ec00f00220cd401c82c10022015c19c4015836609440764013812e0044016833a8023004400982850111004e00d809700220a140ca81b90582006402b83188017043c086800b006601bc0e84011802600440078027032a06e4160829b010e0b6401a80eb00d6019c00e80150052044c03a808f00ca0be200ac19503720afc1708015004101ae00d82fe806b009c0ca81b905820b6401a80670536021c00c801d0052044c03a808f062a01960398251020d00d600c8316804f0d9c01382fb003600d2008c013001e01940088363037101960b98065057e0b84035819c803b0c7400d83048027004c04b8039005a0a24160829b010e007402b8304803b00741ab4097801e0d1a009c289002500b601c82bf05c200b2030c0570581004e0078013006b0c6c1b58019824600a2009c1270052018402b8368801f0cb400c800f006a004c04b82850606009c1b740978602009c1b640138036004a01ac01100ca0d3200cc00f05120d4a007c013006a003c22381bb003a0b02007c0190242003c17e4035850e09cc0098089012e0d52009c32d0622026c01a80a306a6004c14383548027049400982e50546055204ac19705ed00d601a80a7014606ec16082d9061e019c1894035814e00d40dd82bf05c2048c04a80a980f601a2053c0a701520a1c18d40a9802206ea053c28706aa06ec15f82e1024606b204fc1af00ae0d5a04dc09f01460a2c140809b021e07c4053409f81460244145407984a601e404f40a381460a240b9834c81470a141448035869a0c4401a835481130bcc00c83528103046c06780cd0102022408740a18436009204dc261021902460db815c811b01dc22a408b84a60702002c1c5000a042203fc08100fe0032044c26304b6071a029c20300a502160cb835e8107065c19f406d826a055a024c19706b100460d782be800f0a6c16c812100920244070806d0022001a03ec05700c1009e013806480c30a8c172806100d7081410e406984c2043a026c2510369000e026824b01c60454103800308bd019e10480b880c709340e3404d836204b413a807305be05c416b4021819603d4051826b00420134045811a804309ac065802080bb084c0da810101d1010e07f804280a708440724043823e0512020c19703710086004811a8037008400d403b84ba095c0e34039832a06e2010c021017e000406183d0804300e4138826f020a00840e3403980020f5405b840c805f0d2c186821b0689006e065822d02720234004801b001a00bc10f4037809e014a005c00b010500d60928088805b049c01c402b823a01d2014c19500fa00c2013c23f0581009609280c680330834043401580b211c2009c12105360b640b78084800b092c039812c8007011c0a940018002001401b81f5039a000c01d82d10276056c0c780d8800b000c00081cd000a02d406283da800b103405683ee8003000400a800100060754138826f038e07b405883e28007000c0158001005209c4137800503aa073420b8019002610b40b18130802700ac12280128033000400281cd0802000c015822f047a004c2164005800a000400ac4290002030c2004005800a009c00a838f03ae074c1be80af06f1005600a8035022200540168019006a10d41378271088207bc0e381d9088605f4012800300560594198403584e209bc0eb81d3038e07bc020402d84e209bc210842303ae07bc0e34015802a10840eb81d30069005601481dd000608dc0e581f7058a0ab415e8111002a075c0e9812a804b067c0d381850202060a00cc02d00320092013c0050876075c0e980f70819001601480050182009c20e8067077601a4206818d0751009e0138146806b0f7c05783fc804f0064013805d03a607640148035082a111407983bf031a01a41d7403580ba074c0ec81a7033e060c00181630476081c0158043048e00d421b4043805206ac0d1819f034e03cc198817d08120ee40c68069008501760018163003200ac014827104de067c0d3804103de071c0ec805d07f2018c1f5818302fa0cc2031c3f9005a067c0d3815108d20f040c4818080bb00b40f080af082a0174012840880bb04a4156805c80830fdc0578412804f00b4012c1510081001606080030466) (q (ReplayFast.packedGroup 4 0x14143803900fa0212002c03d0003001c14380070512000c00e8009000206540028368800306e415f82c1035e0a6c1828011049201cc0238107020606a4126800101ae07f400b80d3014a042c07d807b00b2024a004c00900820d72004c2bf058206bc14d8008800b064c006800b000a009c036400d83320c9a003c0070025002e0bc808c800f001c0b48003001e005400e817b00160a0412c825f03fa00dc00b800d00f2034a00ac015000d003e00e8015012201a400c8223001e01fa00ec0d100be057c0278044802b005414540078106001a00cc22504ba07ea008c11d011d001e00381b8801f007c03c8062800b066c084800500ee0032003c2c105360cfc01582f2800b05dc0ff4003800600641884003800a000c1438289002600a400e400386220014001800f0022001c1998365005200f2003c011002600a400383488023004c1428021005e004401283668023004c142802101420d2a007c1610021000e18880050026003c1788023032600b4024800306c900b61a4811d05560b7416f82a9051e010c04c808e8047008c1a24029832608d40018368804706e416082d905560d22007c2f1068a0a1407f811d01920dac23680a105ca08d415380df041500260198360800b003c00482870512008c00e8199000a0d4a011c2890106) (ReplayFast.packedGroup 0 0x6006c0098001000e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9997 : (runProg 5 (evenMask 217) (s9997,get4 s9997 0) p9997).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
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
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  intro h12 h20 h28 h39 h60 h64 h72 h76 h80 h88 h98 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u92 := (R u28 Z1413 28)
  have u27 := (R u28 (R u20 (R u12 Z1421 12) 20) 28)
  have u26 := (R u28 (R u20 (R u12 Z1427 12) 20) 28)
  have u32 := (R u28 (R u20 (R u12 Z1430 12) 20) 28)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4637 u39 39) u60 60) u103 103) u124 124)
  have u81 := (R (R (R (R Z4638 u39 39) u60 60) u103 103) u124 124)
  have u33 := (R (R (R (R Z4639 u39 39) u60 60) u103 103) u124 124)
  have u97 := (R (R (R (R Z4640 u39 39) u60 60) u103 103) u124 124)
  have u90 := (R (R (R (R (R Z5629 u26 26) u39 39) u60 60) u103 103) u124 124)
  have u91 := (R (R (R (R (R Z5684 u27 27) u39 39) u60 60) u103 103) u124 124)
  have u96 := (R (R (R (R (R Z5729 u32 32) u39 39) u60 60) u103 103) u124 124)
  have u79 := (R u96 (R u80 (R u72 Z811 72) 80) 96)
  have u78 := (R u96 (R u80 (R u72 Z817 72) 80) 96)
  have u112 := (R u96 (R u80 (R u72 Z823 72) 80) 96)
  have u89 := (R u93 (R u91 (R u90 Z1281 90) 91) 93)
  have u94 := (R u96 (R u93 (R u90 Z1527 90) 93) 96)
  have u95 := (R u96 (R u93 (R u91 Z1580 91) 93) 96)
  have u128 := (R u96 (R (R (R (R Z1654 u88 88) u92 92) u94 94) u95 95) 96)
  have u14 := (R (R (R (R (R Z5169 u39 39) u60 60) u78 78) u103 103) u124 124)
  have u15 := (R (R (R (R (R Z5289 u39 39) u60 60) u79 79) u103 103) u124 124)
  have u48 := (R (R (R (R (R Z5829 u39 39) u60 60) u103 103) u112 112) u124 124)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u46 := (R u48 (R u45 (R u14 Z2333 14) 45) 48)
  have u47 := (R u48 (R u45 (R u15 Z2386 15) 45) 48)
  have good : Claims4 f s9997 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u49 Z2682 49),(R Z6460 u88 88),(R u1 Z3 1)⟩,⟨(R u91 Z558 91),(R u128 Z3242 128),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u90 Z1353 90),(R (R Z5506 u60 60) u124 124),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2156,(R Z5992 u98 98),Z2156,Z2156⟩⟩,⟨⟨(R u1 Z92 1),Z2820,(R Z6552 u98 98),(R u1 Z92 1)⟩,⟨(R (R Z932 u81 81) u84 84),Z3460,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5754,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2317 109),(R Z6064 u98 98),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R u128 Z2868 128),Z6676,(R (R Z191 u76 76) u84 84)⟩,⟨(R u28 (R u20 Z1006 20) 28),Z3759,(R u28 (R u20 Z1006 20) 28),(R u28 (R u20 Z1006 20) 28)⟩,⟨Z1822,(R (R Z5821 u39 39) u103 103),Z1822,Z1822⟩,⟨(R u113 Z2506 113),Z6184,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R u91 Z3044 91),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1140,Z3880,Z1140,Z1140⟩,⟨Z1924,Z5852,Z1924,Z1924⟩,⟨(R u49 Z2579 49),Z6414,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z2748,(R Z6468 u88 88),(R u65 Z19 65)⟩,⟨(R u28 (R u12 Z579 12) 28),(R u128 (R u96 Z3305 96) 128),(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R Z5551 u39 39) u103 103),(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨(R Z2187 u98 98),Z6006,(R Z2187 u98 98),(R Z2187 u98 98)⟩⟩,⟨⟨(R u65 Z116 65),(R Z2836 u103 103),Z6580,(R u65 Z116 65)⟩,⟨(R u20 Z990 20),Z3531,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1733 u33 33),(R (R Z5787 u60 60) u124 124),(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u109 Z2324 109),Z6080,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u14 Z267 14),(R u113 Z2933 113),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u29 Z1044 29),Z3811,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1831,(R (R Z5826 u39 39) u103 103),Z1831,Z1831⟩,⟨(R u49 Z2523 49),Z6242,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R u45 (R u29 Z3121 29) 45),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R (R Z1147 u88 88) u94 94),Z5464,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z1943,(R (R Z5860 u60 60) u124 124),Z1943,Z1943⟩,⟨(R u113 Z2603 113),Z6422,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z2770,(R Z6476 u88 88),(R u1 Z40 1)⟩,⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),Z3372,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨(R (R u91 (R Z1412 u89 89) 91) u95 95),(R (R (R (R Z5563 u39 39) u60 60) u103 103) u124 124),(R (R u91 (R Z1412 u89 89) 91) u95 95),(R (R u91 (R Z1412 u89 89) 91) u95 95)⟩,⟨Z2236,Z6014,Z2236,Z2236⟩⟩,⟨⟨(R u65 Z126 65),Z2841,(R Z6610 u104 104),(R u65 Z126 65)⟩,⟨(R u28 (R u20 Z997 20) 28),Z3639,(R u28 (R u20 Z997 20) 28),(R u28 (R u20 Z997 20) 28)⟩,⟨(R (R Z1787 u33 33) u39 39),(R (R Z5799 u60 60) u124 124),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u109 Z2360 109),Z6118,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u72 Z285 72),(R u90 Z2991 90),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u93 Z1082 93),Z3830,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1853,(R (R Z5834 u39 39) u103 103),Z1853,Z1853⟩,⟨(R u113 Z2549 113),(R Z6356 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z455 u89 89),(R u109 (R u93 Z3151 93) 109),(R Z455 u89 89),(R Z455 u89 89)⟩,⟨Z1158,(R (R Z5482 u39 39) u103 103),Z1158,Z1158⟩,⟨(R Z1975 u98 98),Z5954,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u113 Z2614 113),Z6430,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2787,(R (R Z6538 u98 98) u104 104),(R u65 Z64 65)⟩,⟨Z883,Z3385,Z883,Z883⟩,⟨(R u93 Z1498 93),(R (R Z5584 u60 60) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u48 (R u12 Z2260 12) 48),Z6052,(R u48 (R u12 Z2260 12) 48),(R u48 (R u12 Z2260 12) 48)⟩⟩,⟨⟨Z139,Z2850,Z6654,Z139⟩,⟨(R u20 Z1001 20),Z3689,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1815 u97 97),(R (R Z5814 u60 60) u124 124),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R (R u48 (R (R (R Z2458 u16 16) u46 46) u47 47) 48) u64 64),Z6144,(R (R u48 (R (R (R Z2458 u16 16) u46 46) u47 47) 48) u64 64),(R (R u48 (R (R (R Z2458 u16 16) u46 46) u47 47) 48) u64 64)⟩⟩,⟨⟨Z300,(R u91 Z3038 91),Z300,Z300⟩,⟨Z1108,Z3874,Z1108,Z1108⟩,⟨(R (R Z1867 u98 98) u104 104),Z5839,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u113 Z2557 113),(R Z6402 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u90 Z505 90),(R u128 Z3195 128),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R (R Z1198 u88 88) u95 95),Z5493,(R (R Z1198 u88 88) u95 95),(R (R Z1198 u88 88) u95 95)⟩,⟨(R u109 Z2116 109),Z5980,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2660,Z6440,Z2660,Z2660⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z4 1),(R u113 Z2719 113),(R (R Z6462 u88 88) u104 104),(R u1 Z4 1)⟩,⟨(R (R Z560 u76 76) u79 79),(R Z3263 u95 95),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R (R (R u90 (R Z1354 u89 89) 90) u92 92) u94 94),(R (R Z5507 u60 60) u124 124),(R (R (R u90 (R Z1354 u89 89) 90) u92 92) u94 94),(R (R (R u90 (R Z1354 u89 89) 90) u92 92) u94 94)⟩,⟨(R Z2183 u98 98),Z5996,(R Z2183 u98 98),(R Z2183 u98 98)⟩⟩,⟨⟨(R u1 Z99 1),Z2828,(R Z6556 u98 98),(R u1 Z99 1)⟩,⟨(R u91 Z979 91),Z3462,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5757,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u109 Z2320 109),(R Z6070 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u1 Z195 1),(R u128 Z2871 128),Z6680,(R u1 Z195 1)⟩,⟨(R u28 (R u20 Z1007 20) 28),Z3764,(R u28 (R u20 Z1007 20) 28),(R u28 (R u20 Z1007 20) 28)⟩,⟨Z1825,(R (R Z5822 u39 39) u103 103),Z1825,Z1825⟩,⟨(R u113 Z2507 113),(R Z6186 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u72 Z380 72),(R u91 Z3045 91),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R (R Z1142 u88 88) u94 94),Z3881,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z1936,(R (R Z5857 u60 60) u124 124),Z1936,Z1936⟩,⟨(R u49 Z2587 49),Z6416,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z2749,(R Z6470 u88 88),(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R u128 (R (R Z3311 u112 112) u124 124) 128),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R u91 (R Z1407 u89 89) 91) u92 92) u95 95),Z5555,(R (R (R u91 (R Z1407 u89 89) 91) u92 92) u95 95),(R (R (R u91 (R Z1407 u89 89) 91) u92 92) u95 95)⟩,⟨Z2189,Z6008,Z2189,Z2189⟩⟩,⟨⟨(R u65 Z117 65),(R Z2837 u103 103),Z6582,(R u65 Z117 65)⟩,⟨(R u28 (R u20 Z994 20) 28),Z3620,(R u28 (R u20 Z994 20) 28),(R u28 (R u20 Z994 20) 28)⟩,⟨(R Z1735 u33 33),(R (R Z5792 u39 39) u103 103),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u109 Z2325 109),Z6082,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R Z270 u8 8),Z2946,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1070 93),Z3813,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1834,(R (R Z5827 u39 39) u103 103),Z1834,Z1834⟩,⟨(R u49 Z2525 49),(R Z6246 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R u109 (R u93 Z3141 93) 109),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1148,(R (R Z5473 u39 39) u103 103),Z1148,Z1148⟩,⟨(R (R Z1971 u98 98) u104 104),(R (R Z5861 u60 60) u124 124),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨(R u113 Z2604 113),Z6424,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z2780,(R Z6480 u88 88),(R u1 Z42 1)⟩,⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),Z3373,(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨(R u29 Z1468 29),(R (R Z5564 u39 39) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2242,Z6032,Z2242,Z2242⟩⟩,⟨⟨(R u65 Z128 65),Z2843,Z6632,(R u65 Z128 65)⟩,⟨(R u28 (R u20 Z998 20) 28),Z3642,(R u28 (R u20 Z998 20) 28),(R u28 (R u20 Z998 20) 28)⟩,⟨(R (R Z1788 u33 33) u39 39),Z5803,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u109 Z2361 109),Z6120,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u72 Z286 72),(R u90 Z2992 90),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1083 93),Z3854,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1854,(R (R (R (R Z5835 u39 39) u60 60) u103 103) u124 124),Z1854,Z1854⟩,⟨(R u113 Z2550 113),Z6378,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z459,Z3158,Z459,Z459⟩,⟨Z1193,(R (R (R (R Z5485 u39 39) u60 60) u103 103) u124 124),Z1193,Z1193⟩,⟨(R u48 Z2044 48),Z5958,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2615 113),Z6432,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2796,(R (R Z6540 u98 98) u104 104),(R u65 Z66 65)⟩,⟨(R (R Z908 u17 17) u26 26),Z3452,(R (R Z908 u17 17) u26 26),(R (R Z908 u17 17) u26 26)⟩,⟨(R (R (R u93 (R Z1499 u89 89) 93) u94 94) u95 95),(R (R Z5585 u60 60) u124 124),(R (R (R u93 (R Z1499 u89 89) 93) u94 94) u95 95),(R (R (R u93 (R Z1499 u89 89) 93) u94 94) u95 95)⟩,⟨Z2270,(R Z6054 u88 88),Z2270,Z2270⟩⟩,⟨⟨Z141,Z2852,Z6656,Z141⟩,⟨(R u20 Z1002 20),Z3690,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z5815 u60 60) u124 124),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R (R u48 (R (R (R Z2459 u16 16) u46 46) u47 47) 48) u64 64),Z6148,(R (R u48 (R (R (R Z2459 u16 16) u46 46) u47 47) 48) u64 64),(R (R u48 (R (R (R Z2459 u16 16) u46 46) u47 47) 48) u64 64)⟩⟩,⟨⟨(R u15 Z314 15),(R u91 Z3041 91),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1111,Z3875,Z1111,Z1111⟩,⟨(R (R Z1870 u98 98) u104 104),(R (R Z5840 u60 60) u124 124),(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨Z2575,(R Z6404 u88 88),Z2575,Z2575⟩⟩,⟨⟨Z512,(R Z3209 u94 94),Z512,Z512⟩,⟨(R (R Z1199 u88 88) u95 95),Z5498,(R (R Z1199 u88 88) u95 95),(R (R Z1199 u88 88) u95 95)⟩,⟨(R u109 Z2122 109),(R Z5982 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2675 u124 124),(R (R Z6454 u88 88) u98 98),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z2731,(R (R Z6464 u88 88) u104 104),(R u1 Z8 1)⟩,⟨(R u28 (R u12 Z573 12) 28),(R u128 (R u96 Z3294 96) 128),(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨(R (R (R u90 (R Z1355 u89 89) 90) u92 92) u94 94),Z5508,(R (R (R u90 (R Z1355 u89 89) 90) u92 92) u94 94),(R (R (R u90 (R Z1355 u89 89) 90) u92 92) u94 94)⟩,⟨(R Z2184 u98 98),(R Z5998 u104 104),(R Z2184 u98 98),(R Z2184 u98 98)⟩⟩,⟨⟨(R u1 Z101 1),Z2831,(R Z6564 u98 98),(R u1 Z101 1)⟩,⟨(R u91 Z980 91),Z3495,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u29 Z1568 29),(R (R (R (R Z5765 u39 39) u60 60) u103 103) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2322 109),Z6074,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z244,(R u128 Z2877 128),Z6692,Z244⟩,⟨(R u20 Z1008 20),Z3794,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1829,(R (R Z5824 u39 39) u103 103),Z1829,Z1829⟩,⟨(R u113 Z2511 113),Z6210,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z3046 u124 124),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R (R Z1143 u88 88) u94 94),Z3882,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z1937,Z5858,Z1937,Z1937⟩,⟨(R u49 Z2589 49),(R Z6418 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z2754,(R Z6472 u88 88),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u109 (R u93 Z664 93) 109),Z3317,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R u91 (R Z1408 u89 89) 91) u92 92) u95 95),(R (R Z5560 u39 39) u103 103),(R (R (R u91 (R Z1408 u89 89) 91) u92 92) u95 95),(R (R (R u91 (R Z1408 u89 89) 91) u92 92) u95 95)⟩,⟨Z2223,Z6010,Z2223,Z2223⟩⟩,⟨⟨(R u65 Z118 65),(R Z2838 u103 103),Z6584,(R u65 Z118 65)⟩,⟨(R u20 Z995 20),Z3633,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1737 u33 33),(R (R (R (R Z5793 u39 39) u60 60) u103 103) u124 124),(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u109 Z2326 109),Z6084,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u72 Z276 72),(R u90 Z2982 90),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u93 Z1076 93),Z3821,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1837,(R (R (R (R Z5832 u39 39) u60 60) u103 103) u124 124),Z1837,Z1837⟩,⟨(R u49 Z2527 49),Z6274,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z408 1),(R u109 (R u93 Z3147 93) 109),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1154,Z5477,Z1154,Z1154⟩,⟨(R (R Z1972 u98 98) u104 104),(R (R Z5869 u60 60) u124 124),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R u113 Z2605 113),Z6426,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2781,(R Z6484 u88 88),(R u65 Z62 65)⟩,⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),Z3375,(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1496 93),Z5571,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u48 (R u12 Z2249 12) 48),Z6046,(R u48 (R u12 Z2249 12) 48),(R u48 (R u12 Z2249 12) 48)⟩⟩,⟨⟨(R u65 Z129 65),Z2844,Z6636,(R u65 Z129 65)⟩,⟨(R u20 Z999 20),Z3645,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1800,(R (R Z5804 u60 60) u124 124),Z1800,Z1800⟩,⟨(R u109 Z2363 109),(R Z6124 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u72 Z289 72),Z2999,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1095,Z3866,Z1095,Z1095⟩,⟨Z1864,(R (R (R (R Z5836 u39 39) u60 60) u103 103) u124 124),Z1864,Z1864⟩,⟨(R u113 Z2552 113),Z6380,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R (R Z3181 u46 46) u64 64),(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨(R (R Z1195 u88 88) u95 95),(R (R Z5487 u39 39) u103 103),(R (R Z1195 u88 88) u95 95),(R (R Z1195 u88 88) u95 95)⟩,⟨(R (R Z2053 u8 8) u39 39),Z5974,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R u113 Z2617 113),Z6434,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z2810 u39 39),(R Z6548 u98 98),(R u65 Z67 65)⟩,⟨(R u90 Z926 90),Z3456,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5586,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2315 109),(R Z6056 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u72 Z174 72),Z2856,Z6660,(R u72 Z174 72)⟩,⟨(R u28 (R u20 Z1003 20) 28),Z3756,(R u28 (R u20 Z1003 20) 28),(R u28 (R u20 Z1003 20) 28)⟩,⟨Z1818,(R (R Z5819 u39 39) u103 103),Z1818,Z1818⟩,⟨(R u49 Z2490 49),Z6150,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3042,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1114,Z3877,Z1114,Z1114⟩,⟨(R u109 Z1905 109),(R (R Z5850 u60 60) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2576 49),(R Z6410 u98 98),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z3234 u47 47) u64 64),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u20 Z1202 20),(R (R Z5503 u60 60) u124 124),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2150,(R Z5984 u88 88),Z2150,Z2150⟩,⟨(R (R Z2676 u84 84) u124 124),(R (R Z6456 u88 88) u98 98),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z2734,(R Z6466 u88 88),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u28 (R u12 Z575 12) 28),(R u128 (R u96 Z3299 96) 128),(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨(R (R (R u90 (R Z1356 u89 89) 90) u92 92) u94 94),(R (R Z5543 u39 39) u103 103),(R (R (R u90 (R Z1356 u89 89) 90) u92 92) u94 94),(R (R (R u90 (R Z1356 u89 89) 90) u92 92) u94 94)⟩,⟨Z2185,(R Z6000 u104 104),Z2185,Z2185⟩⟩,⟨⟨(R u65 Z115 65),(R Z2834 u103 103),(R Z6572 u104 104),(R u65 Z115 65)⟩,⟨(R (R Z985 u81 81) u84 84),Z3528,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R (R Z5786 u60 60) u124 124),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u109 Z2323 109),Z6076,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z247,(R (R Z2889 u88 88) u104 104),Z247,Z247⟩,⟨(R u28 (R u20 Z1009 20) 28),Z3795,(R u28 (R u20 Z1009 20) 28),(R u28 (R u20 Z1009 20) 28)⟩,⟨Z1830,(R (R (R (R Z5825 u39 39) u60 60) u103 103) u124 124),Z1830,Z1830⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6214,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R u45 (R u29 Z3115 29) 45),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R (R Z1145 u88 88) u94 94),(R (R Z5423 u39 39) u103 103),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z1940,Z5859,Z1940,Z1940⟩,⟨(R u113 Z2602 113),(R Z6420 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩⟩,⟨⟨⟨Z35,Z2757,(R Z6474 u88 88),Z35⟩,⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),Z3337,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨(R (R (R u91 (R Z1409 u89 89) 91) u92 92) u95 95),(R (R Z5562 u39 39) u103 103),(R (R (R u91 (R Z1409 u89 89) 91) u92 92) u95 95),(R (R (R u91 (R Z1409 u89 89) 91) u92 92) u95 95)⟩,⟨Z2224,Z6012,Z2224,Z2224⟩⟩,⟨⟨(R u65 Z125 65),Z2840,(R Z6608 u104 104),(R u65 Z125 65)⟩,⟨(R u20 Z996 20),Z3635,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1765,Z5798,Z1765,Z1765⟩,⟨(R u109 Z2328 109),Z6092,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u72 Z277 72),(R u90 Z2990 90),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u93 Z1077 93),Z3824,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1852,(R (R Z5833 u39 39) u103 103),Z1852,Z1852⟩,⟨(R u49 Z2528 49),(R Z6354 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z434 65),(R u109 (R u93 Z3150 93) 109),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1155,(R (R Z5478 u60 60) u124 124),Z1155,Z1155⟩,⟨(R Z1974 u104 104),(R (R Z5870 u60 60) u124 124),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2613 113),Z6428,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2785,(R Z6536 u98 98),(R u65 Z63 65)⟩,⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),Z3382,(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1497 93),Z5583,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u48 (R u12 Z2255 12) 48),Z6050,(R u48 (R u12 Z2255 12) 48),(R u48 (R u12 Z2255 12) 48)⟩⟩,⟨⟨(R u65 Z130 65),Z2846,Z6640,(R u65 Z130 65)⟩,⟨(R u28 (R u20 Z1000 20) 28),Z3649,(R u28 (R u20 Z1000 20) 28),(R u28 (R u20 Z1000 20) 28)⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z5811 u60 60) u124 124),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u109 Z2420 109),(R Z6132 u98 98),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R Z298 u78 78),Z3037,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1107,Z3868,Z1107,Z1107⟩,⟨(R (R Z1866 u98 98) u104 104),(R (R Z5837 u39 39) u103 103),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R u113 Z2555 113),Z6382,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u90 Z495 90),(R (R Z3182 u46 46) u64 64),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R (R Z1196 u88 88) u95 95),(R (R Z5491 u60 60) u124 124),(R (R Z1196 u88 88) u95 95),(R (R Z1196 u88 88) u95 95)⟩,⟨(R u109 Z2110 109),Z5978,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2649 u60 60),Z6436,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2817,(R Z6550 u98 98),(R u65 Z69 65)⟩,⟨(R u90 Z929 90),Z3458,(R u90 Z929 90),(R u90 Z929 90)⟩,⟨(R u29 Z1509 29),(R (R Z5753 u39 39) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2316 109),(R Z6062 u98 98),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u72 Z180 72),Z2867,Z6664,(R u72 Z180 72)⟩,⟨(R u28 (R u20 Z1004 20) 28),Z3758,(R u28 (R u20 Z1004 20) 28),(R u28 (R u20 Z1004 20) 28)⟩,⟨Z1819,(R (R (R (R Z5820 u39 39) u60 60) u103 103) u124 124),Z1819,Z1819⟩,⟨(R u49 Z2495 49),Z6160,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u72 Z329 72),(R u91 Z3043 91),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1117,Z3878,Z1117,Z1117⟩,⟨(R u109 Z1906 109),(R (R Z5851 u60 60) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2578 49),(R Z6412 u98 98),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z3235 u47 47) u64 64),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1205,Z5505,Z1205,Z1205⟩,⟨Z2151,(R Z5990 u98 98),Z2151,Z2151⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z6458 u88 88),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9997 ok9997)
